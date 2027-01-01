# Berger's differential equation of a de Rham representation

Let $K$ be a finite extension of $\mathbb{Q}_p$ for a prime $p$, and let
$G_K=\operatorname{Gal}(\bar K/K)$ for an algebraic closure $\bar K$. Let $V$ be a finite-dimensional
continuous $\mathbb{Q}_p$-linear representation of $G_K$. Suppose that $V$ is de Rham, that is,

$$\dim_K (B_{\mathrm{dR}}\otimes_{\mathbb{Q}_p} V)^{G_K}=\dim_{\mathbb{Q}_p}V,$$

where $B_{\mathrm{dR}}$ is the de Rham period field. Berger's construction attaches to $V$ a
module $N_{\mathrm{dR}}(V)$ over the Robba ring $B^\dagger_{\mathrm{rig},K}$ with a connection
and Frobenius structure. It is this $(\varphi,\partial)$-module, rather than the $K$-space of
invariants in the dimension condition, that enters the
[criterion for potential semistability](potential-semistability-criterion.md).

## Depends on

- [de Rham representations](../de-rham-representations.md), for the hypothesis on $V$ and the field $B_{\mathrm{dR}}$.
- [Overconvergent coefficients and the Robba ring](robba-ring.md), for $B^\dagger_{\mathrm{rig},K}$.
- [Differential equations with Frobenius structure](frobenius-differential-equations.md), for the connection $\partial$ and Frobenius $\varphi$.

## Proof depends on

- [Fontaine's equivalence for étale (φ, Γ)-modules](../phi-gamma-modules-proof/fontaine-equivalence-for-etale-phi-gamma-modules.md) and [overconvergence](overconvergence.md), for the module attached to $V$ and its overconvergent model.
- [Fontaine's ring R and its valuation](../period-rings/ring-r-and-b-dr/the-ring-r.md) and [the de Rham period ring](../period-rings/ring-r-and-b-dr/b-dr-plus.md), for the period rings in the construction.
- [Sen's operator](../period-rings/sen-theory/sen-operator.md) and [Tate's normalized traces](../period-rings/sen-theory/tate-normalized-traces.md), for the Sen theory used in the construction.
- The intermediate modules and connection under Expansion.

## Expansion

State the constructions of the Sen module $D_{\mathrm{Sen}}(V)$ and the differential module
$D_{\mathrm{dif}}(V)$ in the cyclotomic tower. In applying the trace and Sen results, specify the
passage to a totally ramified $\mathbb{Z}_p$-tower; the linked results assume such a tower.
Then give Berger's construction of $N_{\mathrm{dR}}(V)$ itself, distinguishing the use of
overconvergence from the use of the de Rham hypothesis. Include the connection and its compatibility
with Frobenius, so the output is an input to the [local monodromy theorem](local-monodromy.md).

## Sources

- [ATLAS account](README.md#sources), items 2–3 and their proof prerequisites, and the
  [p-adic monodromy theorem](../p-adic-monodromy-theorem.md), for the construction used in the proof.
- L. Berger, [*Représentations p-adiques et équations différentielles*](https://perso.ens-lyon.fr/laurent.berger/articles/article02.pdf),
  Invent. Math. 148 (2002), 219–284, author's version, introduction, §§1–2 and §5, especially §5.3
  (not read; unverified).
