# Orthogonalization of positive operator-valued measures in von Neumann algebras

**Theorem (de la Salle).** Let $\mathcal{M}$ be a unital von Neumann algebra, let $\varphi : \mathcal{M} \to \mathbb{C}$ be a normal state (linear, positive, $\varphi(1) = 1$, ultraweakly continuous), let $m \ge 1$, and let $(a_1, \dots, a_m)$ be a positive operator-valued measure (POVM) in $\mathcal{M}$ ($a_i \ge 0$ for each $i$ and $\sum_{i=1}^m a_i = 1$). For every $\varepsilon \in (0, 1]$ (equivalently $\varepsilon \in [0, 1]$, the hypothesis being vacuous at $\varepsilon = 0$ since $\sum_{i=1}^m a_i^2 \le \sum_{i=1}^m a_i = 1$), if

$$\varphi\Big(\sum_{i=1}^m a_i^2\Big) > 1 - \varepsilon,$$

then there exists a projection-valued measure $(p_1, \dots, p_m)$ of self-adjoint projections in $\mathcal{M}$ ($p_i = p_i^* = p_i^2$, $\sum_{i=1}^m p_i = 1$, hence pairwise orthogonal) such that

$$\varphi\Big(\sum_{i=1}^m |a_i - p_i|^2\Big) < 9\varepsilon,$$

where $|x|^2 := x^* x$.

In the degenerate case $m = 1$, $a_1 = 1$ is already a projection. In particular, when $\mathcal{M}$ is a finite (or tracial) von Neumann algebra with normal trace $\tau$, this yields $\sum_{i=1}^m \|a_i - p_i\|_2^2 < 9\varepsilon$ inside $\mathcal{M}$ itself with a linear bound independent of $m$ and $\mathcal{M}$ (de la Salle, Section 3, pp. 4-8).

## Remarks

The finite-dimensional full matrix algebra special case $\mathcal{M} = M_\iota(\mathbb{C})$ is stated on [Orthogonalization of measurements in a full matrix algebra (de la Salle)](../../../../QuantumInformation/quantum-foundations/states-and-measurements-on-operator-algebras/orthogonalization-of-measurements.md).

## Depends on

- [C*-algebra, not necessarily with an identity element](../../../../Analysis/operator-algebras/cstar-foundations/cstar-algebra.md)
- [Von Neumann's double commutant theorem](../../../../Analysis/operator-algebras/von-neumann-algebras/von-neumann-bicommutant-theorem/von-neumann-double-commutant-tfae.md)

## Proof depends on

None.

## Sources

- M. de la Salle, "Orthogonalization of Positive Operator Valued Measures", *Comptes Rendus. Mathématique* 360:549-560, 2022, doi:10.5802/crmath.326 (not read; unverified); read as arXiv:2103.14126v2, <https://arxiv.org/abs/2103.14126v2>: Section 1, Theorem 1.2 (p. 2), and Sections 2-5 (pp. 4-10; finite von Neumann algebra case in Section 3, pp. 4-8).
