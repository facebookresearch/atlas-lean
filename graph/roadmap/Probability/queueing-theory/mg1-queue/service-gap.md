# Service Gap

Customer-level service accounting on a closed gap `[0, duration]` with no new arrivals.
`served s j` records cumulative service to customer `j` by elapsed time `s`, capped by that
customer's starting requirement. Service and unused capacity start at zero and are nondecreasing.
Together they use exactly `s` units of time; unused capacity is positive only if every customer
has been exhausted.
The model permits both nonpreemptive and preemptive-resume service, as well as sharing the unit
capacity among customers; it does not prescribe how that capacity is allocated.

## Sources

- Adan and Resing, *Queueing Systems*, §9.2 for the priority comparison and §9.4 for the workload balance. The per-customer allocation model here also allows simultaneous sharing.
