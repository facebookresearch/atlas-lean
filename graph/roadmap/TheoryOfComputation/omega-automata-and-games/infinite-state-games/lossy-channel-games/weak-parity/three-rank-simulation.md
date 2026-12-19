# The three-rank simulation of an infinite channel computation

From a lossy channel system $L$ and a designated control state $s$, one can effectively construct a perfect-information A-LCS game with an initial configuration $c$ having empty channels and a rank in $\{1,2,3\}$ assigned to each control state. The construction has the following property: there is a channel valuation $w$ from which $L$ makes infinitely many steps starting in $(s,w)$ if and only if $A$ has a strategy from $c$ such that, against every strategy of $B$, the least rank ever visited is even.

In this construction, a rank-$3$ loop lets $A$ build the initial words before starting the simulation. In the simulation, the copies of old control states and the intermediate states for old transitions have rank $2$: $A$ chooses the simulated transition, and $B$ follows it with a no-change move. The deadlock loop has rank $1$.

## Depends on

- [Lossy channel systems](../../../../../ComputerScience/concurrent-systems-and-protocols/distributed-execution-models/communicating-finite-state-machines/lossy-channel-systems.md)
- [Perfect-information channel games with one-sided losses](one-sided-loss-game.md)

## Proof depends on

None.

## Sources

- P. A. Abdulla, A. Bouajjani and J. d’Orso, [“Monotonic and Downward Closed Games”](https://user.it.uu.se/~parosha/publications/papers/jlc08.pdf), *Journal of Logic and Computation* 18 (2008), §8, proof of Theorem 8.1, pp. 166–167 (construction, ranks, and equivalence at the empty-channel configuration).
