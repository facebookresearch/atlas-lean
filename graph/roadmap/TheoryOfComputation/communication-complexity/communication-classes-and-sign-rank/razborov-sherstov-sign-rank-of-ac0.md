# Razborov–Sherstov: the sign-rank of AC⁰

Razborov and Sherstov proved an exponential sign-rank lower bound for a depth-three AC0 function, separating the communication analogue of Σ2 from unbounded-error communication.

**Theorem (Razborov–Sherstov, 2010).** For $m \ge 1$ let $f_m : \{0,1\}^{m^3} \times \{0,1\}^{m^3} \to \{0,1\}$ be $f_m(x, y) = \bigwedge_{i=1}^{m} \bigvee_{j=1}^{m^2} (x_{ij} \wedge y_{ij})$. The sign matrix $[(-1)^{f_m(x,y)}]_{x,y}$ has sign-rank $\exp(\Omega(m))$. Consequently $\Sigma_2^{cc} \not\subseteq \mathrm{UPP}^{cc}$, and every real-weighted threshold of $r$ features that represents all polynomial-size DNF formulas on $n$ variables has $r \ge \exp(\Omega(n^{1/3}))$.

## Expansion

By Forster's theorem, sign-rank is at least the reciprocal of the smallest normalized margin over a suitable reweighting, so it suffices to show that every sign representation of $f_m$ has small margin after a change of input distribution. Razborov and Sherstov use the pattern matrix method together with a dual polynomial witnessing that the function $\bigwedge_i \bigvee_j$ has high threshold degree with a smooth dual object, and they control the spectral norm of the resulting pattern matrix to apply Forster's bound.

Key unstated prerequisites needed before this node is ready for formalization:

- Forster's spectral lower bound on sign-rank and its generalization to nonuniform weights.
- Smooth orthogonalizing distributions and the pattern matrix method.

## Depends on

- [Newman's theorem](../randomized-communication-protocols/newman-private-coins.md)

## Proof depends on

- [Parity is not in AC0](../../circuit-complexity/lower-bounds-for-ac0-circuits/parity-not-in-ac0.md)
- [Newman's theorem](../randomized-communication-protocols/newman-private-coins.md)

## Sources

- A. A. Razborov and A. A. Sherstov, "The sign-rank of AC^0", SIAM Journal on Computing 39(5) (2010), 1833–1855, [doi:10.1137/080744037](https://doi.org/10.1137/080744037) (main theorem, stated in the abstract and Section 1).
