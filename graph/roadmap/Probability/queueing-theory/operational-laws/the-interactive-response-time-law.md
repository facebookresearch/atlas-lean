# The interactive response time law

Consider an interactive system with $N$ users at terminals, observed over an interval of length $T > 0$ in which $C > 0$ interactions complete. At every time of the interval each user is either waiting for the system to respond or thinking: each user's waiting times form a measurable subset of the interval, and the rest of the interval is thinking time. Let $R$ be the accumulated waiting time of all users divided by $C$ (the average response time), $Z$ the accumulated thinking time divided by $C$ (the average think time), and $X = C/T$ the throughput. Then

$$
N = X(R + Z), \qquad \text{that is,} \qquad R = \frac{N}{X} - Z,
$$

For example, with $64$ users, think time $30$ seconds and throughput $2$ interactions per second, the response time is $64/2 - 30 = 2$ seconds.

## Sources

- E. D. Lazowska, J. Zahorjan, G. S. Graham and K. C. Sevcik, *Quantitative System Performance: Computer System Analysis Using Queueing Network Models*, Prentice-Hall, 1984, online edition <https://homes.cs.washington.edu/~lazowska/qsp/>, Chapter 3, Section 3.3 (Little's law applied to the entire system with its terminals, $N = X(R + Z)$, the response time law and its example).
