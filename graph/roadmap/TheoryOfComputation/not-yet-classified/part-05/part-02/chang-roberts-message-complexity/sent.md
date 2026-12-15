# Messages forwarded along a schedule

Let $\mathrm{id}$ assign a natural-number identifier
to each process $0, \dots, n$ of the Chang–Roberts ring. For a state $s$ and a list
$k_1, \dots, k_r$ of processes, this is the number of messages forwarded when, starting from $s$,
the oldest message in the channel into $k_1$, then into $k_2$, and so on, is delivered: delivering
the message of $j$ at $k$ forwards it to the successor of $k$ exactly when
$\mathrm{id}(k) < \mathrm{id}(j)$. The count stops at the first process whose channel is empty
at its turn. Each forwarding sends one message.

## Sources

- introduced here, for the message passes of E. Chang and R. Roberts, "An improved algorithm for decentralized extrema-finding in circular configurations of processes", Communications of the ACM 22(5) (1979), 281–283, which count there the sendings of a message (Introduction), for the distinct numbers $1, \dots, n$ on a circle (Performance Analysis).
