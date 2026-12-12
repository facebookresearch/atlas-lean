# Work Conserving Schedule

A unit-capacity service schedule with nondecreasing, nonnegative arrival times tending to
infinity and nonnegative demands. Initially present customers use `Sum.inl` labels, and arrival
`n` uses `Sum.inr n`. At each arrival the schedule carries forward each customer's end-of-gap
residual, adding only the new customer's demand. Ties are processed in index order, with no
service between them. Within each gap, cumulative service to each customer is capped by that
customer's starting requirement, and the server idles only after all those requirements are
exhausted. Jobs may be served in any order, with or without preemption and resumption.

## Sources

- I. Adan and J. Resing, *Queueing Systems*, §§9.2 and 9.4, for work-conserving schedules and remaining work. The labels, gap data, and tied-arrival conventions are defined here.
