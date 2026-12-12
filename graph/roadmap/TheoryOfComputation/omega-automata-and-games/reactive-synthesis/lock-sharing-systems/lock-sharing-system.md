# Lock-sharing systems

A lock-sharing system is a family of processes whose states and
actions are distinguished by the process index (process `p` has states `S p` and actions
`Act p`; two processes may have the same underlying types, and it is the occurrences tagged by
the index that are disjoint), a partition of all actions into controllable actions (`control`)
and uncontrollable ones (its complement), and a shared pool `T` of locks, which processes may
share: every lock is used by some process, so `T` is the union of the processes' lock sets.
