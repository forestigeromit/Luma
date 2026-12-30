#include "axis66.h"
#include <gint/display.h>
#include <stdlib.h>

void plot_glyph(int x,int y,char c,int color) {
    static const uint8_t font[][3]={
        {31,17,31},{18,31,16},{29,21,23},{17,21,31},{7,4,31},
        {23,21,29},{31,21,29},{1,1,31},{31,21,31},{23,21,31},
        {0,16,0},{4,4,4},{4,14,4},{31,21,21},{27,4,27},{3,28,3},
        {25,21,19},{1,21,3}
    };
    const char *chars="0123456789.-+eXYZ?";
    const char *p=strchr(chars,c);
    if(!p) return;
    for(int i=0;i<3;i++) for(int j=0;j<5;j++)
        if((font[p-chars][i]>>j)&1) dpixel(x+i,y+j,color);
}

/* The annotation layer is applied after the curve and depth buffers
   have been captured. Its digits can never become trace candidates. */
typedef struct { unsigned char x,y,w; } Box;
typedef struct { Box box[24]; int count; } Labels;
static int ink(const Labels *l,int x,int y,int w,int *paper) {
    if(x<0 || y<0 || x+w>GW || y+5>GH) return 10000;
    for(int i=0;i<l->count;i++) {
        Box b=l->box[i];
        if(abs(b.y-y)<7 && b.x<x+w+2 && x<b.x+b.w+2) return 10000;
    }
    int n=0,total=0;
    for(int j=y-1;j<=y+5;j++) for(int k=x-1;k<=x+w;k++)
        if((unsigned)k<GW && (unsigned)j<GH) {
            int weight=(j>=y && j<y+5 && k>=x && k<x+w)?3:1;
            total+=weight;
            if(dgetpixel(k,j)==C_BLACK) n+=weight;
        }
    *paper=n>total-n?C_BLACK:C_WHITE;
    return n>total-n?total-n:n;
}
static void stamp(Labels *l,int x,int y,int u,int v,const char *s) {
    if(l->count>=24) return;
    int w=4*strlen(s)-1;
    int paper=C_WHITE,other=C_WHITE;
    int a=ink(l,x,y,w,&paper),b=ink(l,u,v,w,&other);
    if(b<a) { x=u; y=v; a=b; paper=other; }
    if(a==10000) return;
    l->box[l->count++]=(Box){x,y,w};
    if(a) drect(x?x-1:x,y?y-1:y,x+w<GW?x+w:x+w-1,y+5<GH?y+5:y+4,paper);
    for(;*s;s++,x+=4) plot_glyph(x,y,*s,paper==C_WHITE?C_BLACK:C_WHITE);
}
static int to_int(double x) {
    /* Snap tiny rounding errors at a pixel boundary before truncation. */
    return (int)fmax(-1024,fmin(1024,x+1e-8));
}
/* Draw after capturing the trace masks. Fixed black ink makes overlaps
   idempotent, including curves on an axis and ticks at the origin. */
static void spine(int fixed,double zero,double step,bool vertical) {
    int length=vertical?GH:GW,breadth=vertical?GW:GH;
    for(int i=0;i<length;i+=2)
        dpixel(vertical?fixed:i,vertical?i:fixed,C_BLACK);
    for(double d=fmod(zero,step);d<length;d+=step) if(d>=0)
        for(int j=fixed-1;j<=fixed+1;j++) if((unsigned)j<(unsigned)breadth)
            dpixel(vertical?j:(int)d,vertical?(int)d:j,C_BLACK);
}
void axis_lines(const View *v) {
    if(!v->axes) return;
    double px=GW*.5-v->cx*v->scale,py=GH*.5+v->cy*v->scale;
    double step=graph_spacing(v->scale)*v->scale;
    if(step<2 || !isfinite(step)) step=6;
    if(py>=0 && py<GH) spine((int)py,px,step,false);
    if(px>=0 && px<GW) spine((int)px,py,step,true);
}
static void planar(Labels *l,const View *v) {
    double s=v->scale,px=GW*.5-v->cx*s,py=GH*.5+v->cy*s;
    int ox=to_int(px),oy=to_int(py);
    bool xaxis=py>=0 && py<GH,yaxis=px>=0 && px<GW;
    int row=xaxis?oy:py<0?0:GH-1,col=yaxis?ox:px<0?0:GW-1;
    if(xaxis && yaxis)
        stamp(l,col-6,row+3,col+3,row-7,"0");
    for(int axis=0;axis<2;axis++) {
        double step=graph_spacing(s),c=axis?v->cy:v->cx;
        int width=axis?GH:GW;
        /* Show a readable subset of the tick marks. Select a wider
           interval for labels with a sign or several decimal digits. */
        double far=fabs(c)+width*.5/s;
        int digits=1+(far>=10)+(far>=100)+(far>=1000);
        if(step<1) digits+=2+(step<.1)+(step<.01);
        int need=axis?9:4*(digits+1)+2;
        if(step*s<need) {
            int m=(int)ceil(need/(step*s));
            step*=m<=2?2:m<=4?4:m<=5?5:10;
        }
        int span=(int)ceil(width*.5/(s*step))+1;
        double first=floor(c/step);
        for(int i=-span;i<=span;i++) {
            double value=(first+i)*step;
            int p=to_int(axis?py-value*s:px+value*s);
            if(p<0 || p>=width || (first+i==0 && xaxis && yaxis)) continue;
            char text[24]; cas_decimal(text,value);
            int w=4*strlen(text)-1;
            if(axis) {
                if(!yaxis) dpixel(col,p,C_BLACK);
                stamp(l,col+3,p-2,col-3-w,p-2,text);
            } else {
                if(!xaxis) dpixel(p,row,C_BLACK);
                stamp(l,p-w/2,row+3,p-w/2,row-7,text);
            }
        }
    }
}

/* Orthogonal projection with the same fitted center, unit length and
   two rotations as surface.c. Each scale passes through the plot center,
   so translated objects still have meaningful coordinate readings. */
static void spatial(Labels *l,const View *v) {
    double x=GW*.5-v->cx*v->scale,y=GH*.5+v->cy*v->scale;
    double unit=v->scale*v->fit[4]/v->fit[3];
    if(!(unit>0) || !isfinite(unit)) return;
    double a=cos(v->yaw),b=sin(v->yaw),p=sin(v->pitch),q=cos(v->pitch);
    double dx[]={a,-b,0},dy[]={-b*p,-a*p,-q};
    int pos[3][2]={{0}}; double values[3]={0};
    for(int i=0;i<3;i++) {
        double n=sqrt(dx[i]*dx[i]+dy[i]*dy[i]);
        if(n<.12) continue;
        dx[i]/=n; dy[i]/=n;
        for(int j=-64;j<=64;j+=2) {
            int u=to_int(x+j*dx[i]+.5),w=to_int(y+j*dy[i]+.5);
            if((unsigned)u<GW && (unsigned)w<GH) dpixel(u,w,C_BLACK);
        }
        double scale=unit*n,step=graph_spacing(scale);
        if(!isfinite(scale) || !isfinite(step) || scale*step<.1 || scale*step>1000) continue;
        double h=v->fit[i];
        double tx=fabs(dx[i])<.001?GW:(dx[i]>0?GW-7-x:x-6)/fabs(dx[i]);
        double ty=fabs(dy[i])<.001?GH:(dy[i]>0?GH-4-y:y-3)/fabs(dy[i]);
        double reach=fmin(48,fmin(tx,ty));
        if(reach<6) continue;
        double t=floor((h+reach/scale)/step)*step;
        if(!isfinite(t)) continue;
        int j=to_int((t-h)*scale+.5);
        if(j<4) continue;
        values[i]=t;
        pos[i][0]=to_int(x+j*dx[i]+.5);
        pos[i][1]=to_int(y+j*dy[i]+.5);
        if((unsigned)pos[i][0]>=GW || (unsigned)pos[i][1]>=GH) continue;
        dpixel(pos[i][0],pos[i][1],C_BLACK);
    }
    for(int i=0;i<3;i++) {
        int u=pos[i][0],w=pos[i][1];
        if((!u && !w) || (unsigned)u>=GW || (unsigned)w>=GH) continue;
        char text[26];text[0]="XYZ"[i];cas_decimal(text+1,values[i]);
        int len=4*strlen(text);
        if(dx[i]<0) stamp(l,u-len-2,w-2,u+3,w-2,text);
        else stamp(l,u+3,w-2,u-len-2,w-2,text);
    }
}
void axis_numbers(const View *v,bool space) {
    if(!v->numbers || (!space && !v->axes)) return;
    Labels labels={0};
    if(space) spatial(&labels,v); else planar(&labels,v);
}
