# The Albanese–Picard definition of the Cassels–Tate pairing

Let $K$ be a number field, $A$ an [abelian variety](../../../../AlgebraicGeometry/abelian-varieties/abelian-schemes/abelian-scheme.md) over
$K$ with [dual](../../../../AlgebraicGeometry/abelian-varieties/rigidity-line-bundles-and-duality/dual-abelian-variety.md) $A^\vee$, and $V$ either $A$ or a
principal homogeneous space $X$ of $A$ over $K$, with the exact sequences and the pairings $\cup$ (the
[Albanese–Picard pairing](albanese-picard-pairing-of-zero-cycles-and-divisors.md) on $Y^0 \times \operatorname{Div}^0$ and
evaluation on $Z^0 \times \bar K(V)^\times/\bar K^\times$) of $V$ over $K$ and over each completion $K_v$, the group law of $\bar K^\times$
written additively. For $a \in \text{Ш}(K, A)$ and $a' \in \text{Ш}(K, A^\vee)$ define $\langle a, a'\rangle_V \in \mathbb{Q}/\mathbb{Z}$ as follows.

1. Choose cocycles $\alpha \in Z^1(G_K, A(\bar K))$ and $\alpha' \in Z^1(G_K, A^\vee(\bar K))$ representing $a$ and $a'$, and lift them
   to cochains $\mathfrak{a} \in C^1(G_K, Z^0(V_{\bar K}))$ and $\mathfrak{a}' \in C^1(G_K, \operatorname{Div}^0(V_{\bar K}))$ such that all
   $G_K$-conjugates of $\mathfrak{a}_\sigma$ have support disjoint from that of $\mathfrak{a}'_\tau$, for all $\sigma, \tau \in G_K$.
2. Then $\eta = d\mathfrak{a} \cup \mathfrak{a}' - \mathfrak{a} \cup d\mathfrak{a}' \in C^3(G_K, \bar K^\times)$ is a cocycle, and as
   $H^3(G_K, \bar K^\times) = 0$, $\eta = d\epsilon$ for some $\epsilon \in C^2(G_K, \bar K^\times)$.
3. For each place $v$ choose $\beta_v \in A(\bar K_v)$ with $\alpha_v = d\beta_v$, and $b_v \in Z^0(V_{\bar K_v})$ mapping to $\beta_v$ such
   that all $G_v$-conjugates of $b_v$ have support disjoint from that of $\mathfrak{a}'_\sigma$, for all $\sigma \in G_K$. Then

    $$\gamma_v = (\mathfrak{a}_v - db_v) \cup \mathfrak{a}'_v - b_v \cup d\mathfrak{a}'_v - \epsilon_v \in C^2(G_v, \bar K_v^\times)$$

    is a cocycle, representing $c_v \in \mathrm{Br}(K_v)$; here $\mathfrak{a}_v - db_v$ takes values in $Y^0$, and the term
    cannot be split.
4. $\langle a, a'\rangle_V = \sum_v \mathrm{inv}_v(c_v)$.

The pairings $\cup$ are only partially defined; the support conditions in 1 and 3 are there so that every value used is
defined, and such choices exist (Poonen and Stoll, §12, p. 1142).

The value is defined and does not depend on the choices; the independence of $\beta_v$ uses the local triviality of $a'$.

## Expansion

The [global 3-cocycle](albanese-picard-global-cocycle.md) and [local 2-cocycle](albanese-picard-local-cocycle.md) use the cup-product differential rule and the agreement of the two pairings on principal divisors paired with cycles in the Albanese kernel. The remaining steps are:

- Prove that the global cochain lifts and the local zero-cycle lifts can be chosen with the required disjointness of all indicated Galois conjugates (Poonen and Stoll, §12, p. 1142).
- Prove that $c_v=0$ for all but finitely many places $v$.
- Prove independence of all choices, including the two cocycle representatives, their global cochain lifts, and the local lifts $b_v$. For changing $\beta_v$, show how local triviality of $a'$ removes the change in the local class. For changing $\epsilon$, compare the primitives by a global $2$-cocycle and apply the [vanishing of the sum of its local invariants](../../../algebraic-number-theory/adeles-class-field-theory/reciprocity-law/sum-of-local-invariants.md).

## Depends on

- [The Albanese–Picard pairing of zero-cycles and divisors](albanese-picard-pairing-of-zero-cycles-and-divisors.md)
- [The Shafarevich–Tate and Selmer groups of an abelian variety](../selmer-and-shafarevich-tate-groups/selmer-and-shafarevich-tate-groups.md), for $\text{Ш}(K, A)$ and $\text{Ш}(K, A^\vee)$
- [Vanishing of the third cohomology of the multiplicative group of a number field](../../../algebraic-number-theory/galois-representations/galois-cohomology-of-number-fields/vanishing-of-h3-of-the-multiplicative-group.md), for $\epsilon$
- [Local class field theory: cohomology and the existence theorem](../../../p-adic-numbers/class-field-theory-of-local-fields/local-class-field-theory-cohomology.md), for the local invariant maps (its item 2)
- [Cup products for profinite groups](../../../../RepresentationTheory/group-cohomology/continuous-cohomology/profinite-group-cohomology/discrete-coefficients/cup-products.md), for cochains and their cup products

## Proof depends on


- [The local invariants of a global class in H² sum to zero](../../../algebraic-number-theory/adeles-class-field-theory/reciprocity-law/sum-of-local-invariants.md)
- [The global Albanese–Picard cochain is a 3-cocycle](albanese-picard-global-cocycle.md)
- [The corrected local Albanese–Picard cochain is a 2-cocycle](albanese-picard-local-cocycle.md)

## Sources

- B. Poonen and M. Stoll, *The Cassels-Tate pairing on polarized abelian varieties*, Ann. of Math. (2) 150 (1999),
  1109–1149, doi:10.2307/121064: §3.2, pp. 1116–1117 (the definition (1) for any geometrically integral, smooth, projective variety $V$, with
  $\text{Ш}(\mathrm{Alb}^0_{V/k}) \times \text{Ш}(\mathrm{Pic}^0_{V/k,\mathrm{red}}) \to \mathbb{Q}/\mathbb{Z}$, and footnote 6; "One checks using
  $d(x \cup y) = dx \cup y + (-1)^{\deg x} x \cup dy$ [AW, p. 106] that this is well-defined and independent of choices. In
  proving independence of the choice of $\beta_v$ one uses the local triviality of $a'$, which has not been used so far").
