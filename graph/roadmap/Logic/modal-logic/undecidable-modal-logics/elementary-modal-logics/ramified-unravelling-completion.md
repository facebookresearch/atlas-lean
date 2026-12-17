# Ramified completion of a rooted unravelling

Let $M=(W,R,V)$ be a Kripke model, where $R\subseteq W\times W$ is the accessibility relation and $V(w)$ is the set of propositional letters true at $w$. Fix $r\in W$. The worlds of the rooted unravelling are the finite sequences $(w_0,\ldots,w_n)$ with $n\ge 0$, $w_0=r$, and $w_i R w_{i+1}$ for $0\le i<n$. The immediate children of a world $(w_0,\ldots,w_n)$ are the worlds $(w_0,\ldots,w_n,w_{n+1})$ of the rooted unravelling with $w_{n+1}\in W$ and $w_n R w_{n+1}$. A sequence is ramified if it has at least seven distinct immediate children. The ramified completion has the same worlds, with valuation $V(w_n)$ at $(w_0,\ldots,w_n)$. For any worlds $s$ and $t$ of the completion, there is an edge from $s$ to $t$ exactly when $t$ is an immediate child of $s$, or $s$ is ramified in the unravelling and is a proper prefix of $t$.

## Depends on

- [Degree-guarded transitivity and grid clauses](degree-guarded-frame-clauses.md)
- [Global satisfiability over elementary frame classes](../global-satisfiability-over-elementary-frames.md)

## Proof depends on

None.

## Sources

- J. Michaliszyn, J. Otop and P. Witkowski, “Satisfiability vs. Finite Satisfiability in Elementary Modal Logics”, GandALF 2012, EPTCS 96 (2012), 141–154, doi:10.4204/EPTCS.96.11, §2, p. 144 (ramified worlds), and §5.3, p. 152 (construction in the proof of Lemma 11).
