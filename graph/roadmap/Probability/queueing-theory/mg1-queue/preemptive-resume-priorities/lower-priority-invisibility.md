# Why lower-priority customers are invisible

Consider a single-server M/G/1 queue with independent Poisson arrival streams indexed by $1,\ldots,r$. Service requirements are independent of the arrivals and of each other, with a common distribution within each class. The server works at unit rate on the highest-priority class present (class $1$ is highest), in arrival order within each class. A preempted service resumes where it stopped, with no work lost and no switching time.

Fix a class $i$. Delete all arrivals of classes $i+1,\ldots,r$, keeping the arrivals and service requirements of classes $1,\ldots,i$ unchanged. Start both queues with the same ordered customers and remaining requirements in those retained classes. A tagged class-$i$ arrival enters service in one queue if and only if it enters service in the other, at the same time when it does. Likewise, it departs in one queue if and only if it departs in the other, at the same time when it does.

*Formalization note.* The Lean statement makes the model precise: all inputs and both trajectories live on one probability space, and the conclusion holds almost surely, simultaneously for every arrival index. Arrival times are extended nonnegative reals with $\infty$ for an absent arrival; arrival sequences are nondecreasing and locally finite, the counting process excludes initial customers, and service requirements are finite and nonnegative. Initial customers form finite ordered lists that precede new arrivals, and initial lists in the deleted classes may differ. Entry and departure are infima of the ready times and of the times when accumulated service reaches the requirement, with infimum $\infty$ if there are none, and both are compared as extended reals. No stability or eventual-completion assumption is made.

## Expansion

Statement prerequisites:

- [Poisson process](../../../point-processes/poisson-processes/is-poisson-process.md)

## Sources

- I. Adan and J. Resing, [*Queueing Systems*](https://iadan.win.tue.nl/queueing.pdf), March 26, 2015, chapter 9, p. 89 (priority rules), and §9.2, p. 92 (removal of the lower-priority streams).
