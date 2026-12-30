#ifndef LUMA_TRACE716_H
#define LUMA_TRACE716_H
#include "cas.h"

/* The graph still binds its original expressions while Trace is active.
   Only a register snapshot sees confirmed coordinate destinations. */
void cas_trace_overlay(const CasStores *active);

#endif
