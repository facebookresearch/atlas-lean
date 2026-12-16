# Is Work Conserving Trace

The local workload laws of a work-conserving single server at unit rate. Arrival times
are nonnegative, nondecreasing and tend to infinity. Initial work and all demands are
nonnegative. The initial backlog is measured at time zero before any arrivals at zero.
`postwork n` includes the demand at index `n` but not any later indexed demands, even those
at the same time. The real-time observation `workload` is specified only at nonnegative times.
At a time with tied arrivals, it observes the workload after the entire batch: earlier ties
have empty half-open gaps.

## Sources

- I. Adan and J. Resing, *Queueing Systems*, §9.4, for the workload laws. The indexed ties and initial-backlog conventions are specified here.
