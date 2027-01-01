# The M/M/c queue-length process

Let $c\ge 1$ be an integer and let $\lambda,\mu>0$. The state $n\in\{0,1,2,\ldots\}$ counts all customers in the system, including those in service. The queue has unlimited waiting space and $c$ servers. Arrivals are Poisson of rate $\lambda$, and service times are independent exponentials of rate $\mu$, independent of arrivals. Whenever $n$ customers are present, $\min(n,c)$ servers are busy. Thus the upward jump rate is $\lambda$, and the downward jump rate is $d_n=\mu\min(n,c)$, with $d_0=0$. The latter rate is the rate of the minimum of the independent exponential residual service times of the busy servers.

The following construction specifies the law for any initial distribution on the nonnegative integers. Set $r=\lambda+c\mu$, and take a Poisson clock of rate $r$ on nonnegative times. Independently of the clock and the initial state $X(0)$, assign independent uniform marks on $[0,1)$ to successive clock epochs. At an epoch with mark $U$ and state $n$ just before the epoch, set the state to $n+1$ if $U<\lambda/r$, to $n-1$ if $\lambda/r\le U<(\lambda+d_n)/r$, and to $n$ otherwise. The downward case is empty at $n=0$. Between epochs, keep the state constant, and at an epoch use the updated value. This defines a right-continuous process $X=(X(t))_{t\ge 0}$ with the stated jump rates. There are almost surely only finitely many clock epochs in each bounded interval. No stability assumption is needed for this construction.

## Depends on

- [Poisson process](../../point-processes/poisson-processes/is-poisson-process.md)

## Sources

- O. J. Boxma, *Stochastic Performance Modelling*, Eindhoven University of Technology lecture notes, 2017, <https://iadan.win.tue.nl/2WB60/lecturenotes.pdf>, §1.2, p. 4 (arrival and service assumptions); §2.2.3, p. 10 (exponential residual times and the minimum of independent exponentials); §2.4, pp. 14 and 16 (Poisson processes and splitting); §4.4 (M/M/$c$ queue, with the all-servers-busy completion rate on p. 33).
