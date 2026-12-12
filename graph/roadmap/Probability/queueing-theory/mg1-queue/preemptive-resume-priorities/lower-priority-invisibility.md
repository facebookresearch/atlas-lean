# Why lower-priority customers are invisible

Consider a single-server M/G/1 queue with independent Poisson arrival streams indexed by $1,\ldots,r$. All random inputs and both queue trajectories are defined on one probability space. Arrival sequences are nondecreasing and locally finite almost surely. Arrival times are nonnegative extended real numbers, with $+\infty$ representing an absent arrival index. The counting process counts new arrivals by time $t$ and excludes initial customers.

Service requirements are independent of the arrivals and of each other, with a common distribution within each class. Requirements are finite and nonnegative. Initial customers form a finite ordered list in each class, with their remaining requirements specified; they precede new arrivals in that class.

The server works at unit rate on the highest-priority class present (class $1$ is highest), in arrival order within each class. A preempted service resumes where it stopped, with no work lost and no switching time. Tied arrivals within a class use their sequence order. At a shared event time, completed customers have departed and new arrivals are available, with higher-priority classes taking precedence.

More precisely, a customer is ready at time $t$ when it has been released, every released higher-priority customer has departed, and every predecessor in its class has departed. Its accumulated service by time $t$ is the Lebesgue measure of the times in $[0,t]$ when it is ready and has not yet departed. Its entry time is the infimum of its finite ready times. For a positive requirement, its departure time is the infimum of the finite times when accumulated service reaches that requirement. A zero requirement has departure time equal to entry time. An empty set of eligible times has infimum $+\infty$, representing an event that never occurs.

Fix a class $i$. Delete all arrivals of classes $i+1,\ldots,r$, keeping the arrivals and service requirements of classes $1,\ldots,i$ unchanged. Start both queues with the same ordered customers and remaining requirements in those retained classes. Initial lists in the other classes may differ. Both trajectories satisfy the scheduling conditions almost surely.

A tagged class-$i$ arrival enters service in one queue if and only if it enters service in the other, at the same time when it does. Likewise, it departs in one queue if and only if it departs in the other, at the same time when it does. These equalities hold almost surely, simultaneously for every arrival index, including absent indices, with event times compared as extended real numbers. No stability or eventual-entry or eventual-departure assumption is imposed.

## Expansion

Statement prerequisites:

- [Poisson process](../../../point-processes/poisson-processes/is-poisson-process.md)

## Sources

- I. Adan and J. Resing, [*Queueing Systems*](https://iadan.win.tue.nl/queueing.pdf), March 26, 2015, chapter 9, p. 89 (priority rules), and §9.2, p. 92 (removal of the lower-priority streams).
