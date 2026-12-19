# Zero-to-zero reachability in a guarded two-counter automaton

A guarded two-counter automaton is given by a finite set $L$ of locations, an initial location $l_0\in L$, and a finite table of transitions $(l,w,g,l')$ with source $l\in L$ and destination $l'\in L$. The update $w$ is in $\mathbb Z^2$. For each counter $i\in\{1,2\}$, the guard $g$ specifies a lower bound $a_i\in\mathbb N$ and an upper bound $b_i\in\mathbb N\cup\{\omega\}$, where $\omega$ means there is no upper bound.

A finite run starts at $(l_0,(0,0))$. From $(l,c)$ it can use $(l,w,g,l')$ if $a_i\le c_i\le b_i$ for both counters; the next configuration is $(l',c+w)$. The guard is tested **before** the update, and run valuations are integer vectors. Given a target location $t\in L$, the reachability predicate asks for a finite run ending at $(t,(0,0))$. It is not enough to visit $t$ with arbitrary counters. A run of length zero is allowed.

## Depends on

None.

## Proof depends on

None.

## Sources

- R. Condurache, C. Dima, M. Jitaru, Y. Oualhadj and N. Troquard, “Careful Autonomous Agents in Environments With Multiple Common Resources,” *EPTCS* 362 (AREA 2022), pp. 3–14, [doi:10.4204/EPTCS.362.3](https://doi.org/10.4204/EPTCS.362.3); [arXiv:2207.09707v1](https://arxiv.org/abs/2207.09707v1), §3.1, p. 8, definition of finite runs and the reachability problem, specialized to two counters.
