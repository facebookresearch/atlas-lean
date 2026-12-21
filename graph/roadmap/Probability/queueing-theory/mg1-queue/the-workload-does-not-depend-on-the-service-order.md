# The workload does not depend on the service order

Consider a single-server queue with given arrival times and given service requirements, served by a work-conserving discipline: the server works at rate $1$ whenever work is present, and no work is created or lost. Use real times $t\ge0$, a countable customer set, finite real service requirements, and finitely many customers whose arrival time is at most each nonnegative time, including a finite set of initial customers. Compare disciplines with the same workload at time zero, measured after arrivals at zero. Remaining service requirements are nonnegative, bounded by the original requirements (which are therefore nonnegative), zero before arrival, and nonincreasing after arrival. Workload paths are measurable. For $0\le s\le t$, work conservation means $V(t)=V(s)+\sum_{i:s<a_i\le t}b_i-\int_s^t\mathbf{1}_{\{V(u)>0\}}\,du$, where $a_i$ and $b_i$ are the arrival time and service requirement of customer $i$. Arrival data and disciplines may depend on a sample point of a probability space; the pathwise assertions hold for every sample, and deterministic queues are represented on a one-point probability space.

Let $V(t)$ be the amount of work in the system at time $t$, the sum of the remaining service requirements. Then $V$ is the same function of time for every such discipline, preemptive or not: at positive times it jumps by the service requirement of each arriving customer and decreases at rate $1$ while positive, both determined by the arrival data and common initial workload alone. Simultaneous arrivals give one combined jump equal to the sum of their requirements. On an interval $(s,t]$ containing no arrivals, $V(t)=\max(0,V(s)-(t-s))$.

In particular the busy periods, and the mean amount of work in a stationary queue, do not depend on the order of service. Busy periods are the connected components of the set of nonnegative times with positive workload. For the mean conclusion, it suffices that the first discipline’s workload has the same marginal law at every nonnegative time as at time zero. The mean is the extended nonnegative expectation, possibly infinite; every discipline has this same mean at every nonnegative time.

## Remarks

The source's claims beyond the statement above. Adan and Resing, *Queueing Systems* (26 March 2015), §9.4, p. 93: the order in which customers start service does not depend on their service times, and a service, once started, is never interrupted.

## Sources

- I. Adan and J. Resing, *Queueing Systems*, lecture notes, Eindhoven University of Technology, <https://www.win.tue.nl/~iadan/queueing.pdf>, Section 9.4 (the observation that the amount of work in the system does not depend on the order in which customers are served).
