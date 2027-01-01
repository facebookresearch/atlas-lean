# Multiparty set disjointness with the unique intersection promise

Let $n \ge 1$ and $k \ge 2$. In the *$k$-party set disjointness problem with the unique intersection promise*, $\mathrm{UDISJ}_{n,k}$, each of $k$ players is given the characteristic vector $x_i \in \{0, 1\}^n$ of a subset $S_i \subseteq \{1, \dots, n\}$, in the [number-in-hand model](number-in-hand-blackboard-protocols.md). It is promised that either the subsets are pairwise disjoint, or a single element lies in all of them and the subsets are disjoint otherwise. The output should be $0$ in the first case and $1$ in the second; if the promise is broken, any answer is allowed.

On the promised inputs the problem agrees with $\mathrm{OR}_n(\mathrm{AND}_k(x_{1,1}, \dots, x_{k,1}), \dots, \mathrm{AND}_k(x_{1,n}, \dots, x_{k,n}))$, which is $1$ exactly when some element lies in all the subsets. For $k = 2$ that function is the [set intersection function](../../randomized-and-distributional-communication/randomized-communication-protocols/disj-fn.md).

## Sources

- A. Gronemeier, "Asymptotically optimal lower bounds on the NIH-multi-party information complexity of the AND-function and disjointness", *Proceedings of STACS 2009*, LIPIcs 3, pp. 505–516, 2009, <https://doi.org/10.4230/LIPIcs.STACS.2009.1846>: Definition 1.1 and Observation 2.9.
