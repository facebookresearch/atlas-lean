# Quasi-unipotence and potential semistability

Fix a prime $p$, a finite extension $K/\mathbb{Q}_p$ and an algebraic closure $\bar K$.
For $K\subseteq L\subseteq\bar K$ write $G_L=\operatorname{Gal}(\bar K/L)$.
Let $V$ be a finite-dimensional continuous $\mathbb{Q}_p$-linear representation of $G_K$
which is de Rham. Let $N_{\mathrm{dR}}(V)$ be Berger's differential equation over the Robba
ring $B^\dagger_{\mathrm{rig},K}$. The following conditions are equivalent:

1. $N_{\mathrm{dR}}(V)$ is quasi-unipotent.
2. $V$ is potentially semistable: for some finite extension $L/K$ in $\bar K$, the restriction
   of $V$ to $G_L$ is semistable.

## Depends on

- [de Rham representations](../de-rham-representations.md), for the hypothesis on $V$.
- [Berger's differential equation](berger-differential-equation.md), for $N_{\mathrm{dR}}(V)$.
- [Differential equations with Frobenius structure](frobenius-differential-equations.md), for quasi-unipotence.
- [Semistable and potentially semistable representations](../semistable-representations.md), for the condition after restriction.

## Proof depends on

- [Berger's construction](berger-differential-equation.md) and the comparison in both directions under Expansion.

## Expansion

Separate the comparison of the differential equation with semistability after restriction into the
two implications. For each, specify the extension on the differential side and how it relates to the
finite extension on the Galois side. The implication from 1 to 2 is the one needed in the
[p-adic monodromy theorem](../p-adic-monodromy-theorem.md); establishing condition 1 for every such
$V$ is a separate application of the [local monodromy theorem](local-monodromy.md).

## Sources

- [ATLAS account](README.md#sources), item 3, for the equivalence. The
  [p-adic monodromy theorem](../p-adic-monodromy-theorem.md) records its application.
- L. Berger, [*Représentations p-adiques et équations différentielles*](https://perso.ens-lyon.fr/laurent.berger/articles/article02.pdf),
  Invent. Math. 148 (2002), 219–284, author's version, introduction and §5, leading to
  Corollaire 5.22 (not read; unverified).
