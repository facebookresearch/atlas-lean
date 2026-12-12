# Monotonic counter machines

A monotonic $k$-counter machine has a finite state set $Q$, an initial state $q_0$, a set $F\subseteq Q$ of final states, and $k$ counters taking values in $\mathbb{N}$. A transition consists of a source state, a test, a target state, and an update vector in $\{0,1\}^k$. The test is a conjunction specifying for each counter whether its source value is zero or positive. If the test holds, the machine may move to the target state and add the update vector componentwise. No counter is decremented.

A configuration is a pair of a state and a vector in $\mathbb{N}^k$. A run starts at $(q_0,(0,\ldots,0))$ and follows the transitions. A configuration is reachable if it is the endpoint of such a finite run, including the run of length zero. A reachable configuration is accepting if its state is in $F$.

## Depends on

None.

## Proof depends on

None.

## Sources

- A. W. Lin and P. Barceló, [POPL 2016](https://doi.org/10.1145/2837614.2837641), [full version arXiv:1511.01633v1](https://arxiv.org/abs/1511.01633v1), §5.1.4, definition of the machine and its runs before the construction of $B$.
