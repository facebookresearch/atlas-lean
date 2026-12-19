# Message complexity of Chang–Roberts leader election

Let $\mathrm{id}$ assign a
natural-number identifier to each process $0, \dots, n$ of the Chang–Roberts ring, in which every
process starts by sending its identifier to its successor, and let
$M = \sum_j \mathrm{hops}(j)$. An execution delivers messages along a schedule of processes,
starting from the initial state.

1. A state admits no delivery exactly when every channel is empty. Every execution has at most $M$
   deliveries, and every reachable state has an execution that empties every channel: the
   algorithm terminates.
2. An execution empties every channel exactly when it has $M$ deliveries. Then the messages sent,
   the $n + 1$ initial ones and the forwarded ones, number exactly $M$.
3. If the identifiers are distinct, every execution that empties every channel has elected the
   process with the largest identifier, and no other process.
4. $M \le (n + 1)(n + 2)/2$, with equality for the identifiers $n, n - 1, \dots, 0$, which
   decrease along the ring.
5. If the identifiers are distinct, the average of $M$ over the $(n + 1)!$ arrangements
   $\mathrm{id} \circ \sigma$ of the identifiers on the ring is $(n + 1) H_{n + 1}$, where
   $H_m = 1 + 1/2 + \dots + 1/m$. Moreover $M$ does not change when the identifiers are rotated
   one place along the ring, so the $n + 1$ rotations
   $\mathrm{id} \circ \sigma \circ \mathrm{succ}^r$ of an arrangement, which make up one cyclic
   arrangement, have the same $M$. Exactly one of these rotations has
   $\sigma(\mathrm{succ}^r(0)) = 0$, that is, puts $\mathrm{id}(0)$ at process $0$; so the $n!$
   arrangements with $\sigma(0) = 0$ stand for the cyclic arrangements, one each, and the average
   of $M$ over them, the average over cyclic arrangements, is also $(n + 1) H_{n + 1}$.

Source's version: Chang and Roberts count message passes, a pass being the sending of a message,
for processes numbered $1, \dots, n$ on a circle. They show that only the highest number is
detected (Proposition); that processes in decreasing order make message $i$ pass $i$ times,
$n(n + 1)/2$ passes in all, which they call the worst case; and that over a random arrangement of
the numbers the expected number of passes is $n(1 + 1/2 + \dots + 1/n)$. Derived here: the
termination; that every execution emptying every channel sends exactly $M$ messages; the bound
$M \le (n + 1)(n + 2)/2$ for all identifiers, distinct or not; the invariance under rotations;
and the average over cyclic arrangements.

## Sources

- E. Chang and R. Roberts, "An improved algorithm for decentralized extrema-finding in circular configurations of processes", Communications of the ACM 22(5) (1979), 281–283: the Proposition, and in the Performance Analysis the message passes in (b) Worst Case and (c) Average Case.
