# Conformal removability of chordal $\mathrm{SLE}_\kappa$ for $\kappa \in (0, 4)$

For $\kappa \in (0, 4)$, the chordal $\mathrm{SLE}_\kappa$ curve, its segments, and a segment together with its reflection across $\mathbb{R}$ are conformally removable: a homeomorphism that is conformal off such a set is conformal everywhere.

A compact subset $K$ of a domain $D \subseteq \mathbb{C}$ is **(conformally) removable** if every homeomorphism from $D$ onto a subset of $\mathbb{C}$ that is conformal on $D \setminus K$ is conformal on all of $D$. A compact set removable in one domain containing it is removable in every domain containing it, including $\mathbb{C}$, so for compact sets removability does not depend on the domain.

Fix $\kappa \in (0, 4)$ and let $\eta$ be the chordal $\mathrm{SLE}_\kappa$ trace in $\mathbb{H}$ from $0$ to $\infty$, as in [Rohde–Schramm theorem on existence of the chordal $\mathrm{SLE}_\kappa$ trace](../../../percolation/schramm-loewner-evolution/rohde-schramm-existence-of-sle-trace.md). Write $\overline{A}$ for the reflection $\{\bar z : z \in A\}$ of a set $A$.

1. **A segment with its reflection:** for each fixed $T > 0$, almost surely $\eta([0, T]) \cup \overline{\eta([0, T])}$ is removable: every homeomorphism of $\mathbb{C}$ that is conformal off this set is conformal on $\mathbb{C}$.
2. **Segments:** for each fixed $0 \le t_1 < t_2$, almost surely $\eta([t_1, t_2])$ is removable.
3. **The whole curve:** almost surely $\eta$ is removable in $\mathbb{H}$: every homeomorphism from $\mathbb{H}$ onto a subset of $\mathbb{C}$ that is conformal on $\mathbb{H} \setminus \eta$ is conformal on $\mathbb{H}$. In particular, the only homeomorphisms of $\mathbb{H}$ onto itself that fix $0$ and $\infty$ and are conformal on $\mathbb{H} \setminus \eta$ are the rescalings $z \mapsto a z$ with $a > 0$.

## Expansion

The proofs in both sources combine two results that a good expansion adds as pages:

1. **Hölder regularity of the $\mathrm{SLE}_\kappa$ maps:** for $\kappa\ne4$, for each fixed $t>0$ and each fixed bounded subset of $\mathbb H$, the centered inverse Loewner map $\hat f_t=g_t^{-1}(\cdot+W_t)$ is almost surely Hölder continuous there (Rohde–Schramm, Theorem 5.2). With the simplicity of $\eta$ for $\kappa \le 4$, this makes the complement of $\eta([0, T]) \cup \overline{\eta([0, T])}$ a Hölder domain with that set as its boundary (Sheffield, p. 16), and the union of an $\mathrm{SLE}_\kappa$ from $0$ to $1$ with its reflection the boundary of a bounded Hölder domain (Duplantier–Miller–Sheffield, p. 65).
2. **Jones–Smirnov removability:** boundaries of Hölder domains are removable (Jones–Smirnov, Corollary 2, as Sheffield, p. 17, and Duplantier–Miller–Sheffield, p. 65, cite it).

## Depends on

- [Rohde–Schramm theorem on existence of the chordal $\mathrm{SLE}_\kappa$ trace](../../../percolation/schramm-loewner-evolution/rohde-schramm-existence-of-sle-trace.md)
- [Homeomorphism](../../../../Topology/topological-spaces/homeomorphism.md)
- [Biholomorphic maps between open sets of the plane](../../../../Analysis/complex-analysis/geometric-function-theory/riemann-mapping-theorem/is-biholomorphic-on.md)

## Proof depends on

- [Phase transitions of chordal $\mathrm{SLE}_\kappa$ at $\kappa = 4$ and $\kappa = 8$](../../../percolation/schramm-loewner-evolution/sle-phase-transitions-at-four-and-eight.md)
- [Rohde–Schramm theorem on existence of the chordal $\mathrm{SLE}_\kappa$ trace](../../../percolation/schramm-loewner-evolution/rohde-schramm-existence-of-sle-trace.md)

## Sources

- S. Sheffield, [*Conformal weldings of random surfaces: SLE and the quantum gravity zipper*](https://doi.org/10.1214/15-AOP1055), Ann. Probab. 44 (2016), 3474–3545. In [arXiv:1012.4797v2](https://arxiv.org/pdf/1012.4797v2), see the proof of Theorem 1.4 and the remark after it (§1.4, pp. 16–17).
- B. Duplantier, J. Miller, and S. Sheffield, [*Liouville quantum gravity as a mating of trees*](https://doi.org/10.24033/ast.1149), Astérisque 427 (2021). In [arXiv:1409.7055v4](https://arxiv.org/pdf/1409.7055v4), see Definition 3.13 and the discussion after it (§3.5, p. 65).
- S. Rohde and O. Schramm, [*Basic properties of SLE*](https://doi.org/10.4007/annals.2005.161.883), Ann. of Math. (2) 161 (2005), 883–924. In [arXiv:math/0106036v4](https://arxiv.org/pdf/math/0106036v4), see Theorem 5.2 (p. 21).
- P. W. Jones and S. K. Smirnov, [*Removability theorems for Sobolev functions and quasiconformal maps*](https://doi.org/10.1007/BF02384320), Ark. Mat. 38 (2000), 263–279, Corollary 2.
