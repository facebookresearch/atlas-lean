# Dual Walk Bounds Region iff closed Dual Walk Parity

Let $V$ be a nonempty finite set and let $G_p$ (primal) and $G_d$ (dual) be simple graphs on $V$, with $G_p$ connected. Let $\psi$ be a bijection of the unordered pairs of elements of $V$ such that $\psi^{-1}$ takes every edge of $G_d$ to an edge of $G_p$. For a closed walk $W$ of $G_d$ let $E(W)$ be the set of edges traversed by $W$.

Then the following two conditions are equivalent:

- [closed dual walks bound regions](../../../../exact-solutions/kramers-wannier-duality/dual-walk-bounds-region.md): for every closed walk $W$ of $G_d$ without repeated edges there is $S : V \to \{0, 1\}$ such that for all adjacent $u, v$ in $G_p$, $\{u, v\} \in \psi^{-1}(E(W))$ if and only if $S(u) \ne S(v)$;
- the [closed-walk parity condition](../../../../exact-solutions/kramers-wannier-duality/closed-dual-walk-parity.md): for every closed walk $W$ of $G_d$ without repeated edges, every closed walk of $G_p$ traverses edges of $\psi^{-1}(E(W))$ an even number of times (counted with multiplicity).
