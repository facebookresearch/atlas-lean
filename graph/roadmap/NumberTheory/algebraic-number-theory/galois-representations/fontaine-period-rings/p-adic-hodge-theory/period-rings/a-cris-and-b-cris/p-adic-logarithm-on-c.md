# The Iwasawa logarithm on C^×

This node is still to be broken down. Let $K$ be a $p$-adic field in the sense of Fontaine–Ouyang and $C$ the completion of $\bar K$, with $v(p) = 1$. The series $\log x = \sum_{n \ge 1} (-1)^{n-1}(x - 1)^n/n$ converges for $x \in 1 + \mathfrak{m}_C$ and defines a continuous homomorphism $\log \colon 1 + \mathfrak{m}_C \to C$. It is surjective, its kernel is the group $\mu_{p^\infty}(C) = \mu_{p^\infty}(\bar K)$ of $p$-power roots of unity, and $\log x = p^{-m} \log(x^{p^m})$. It extends uniquely to a homomorphism $\log_p \colon C^\times \to C$ (the Iwasawa logarithm) that vanishes on the Teichmüller lifts of $\bar k^\times$ and with $\log_p p = 0$.

See also: [Log Series](../../../fontaine-s-map-and-de-rham-period-rings/log-series.md) and [`log(1 + y)`](../../../fontaine-s-map-and-de-rham-period-rings/log-one-add.md).

For finite extensions of $\mathbb{Q}_p$, see [The p-adic exponential on a neighbourhood of zero](../../../../../../p-adic-numbers/p-adic-exponential.md).

## Depends on

- [Fontaine's ring R and its valuation](../ring-r-and-b-dr/the-ring-r.md), for the fields $K$, $\bar K$, $C$ and $\bar k$ and the normalization of $v$.
- [Principal units of a local ring](../../../../../../../RingTheory/local-rings/units-residues-dimension-and-depth-of-local-ring/principal-units.md), for the level-one subgroup $1 + \mathfrak{m}_C$ of $\mathcal{O}_C^\times$.
- [Roots of unity](../../../../../../../GroupTheory/semigroups-and-monoids/powers-torsion-and-roots-of-unity/roots-of-unity-in-commutative-monoids/the-subgroup-cut-out-by-a-power-equation.md), for $\mu_{p^m}$ in $\bar K$ and $C$.
- [The residue section in Fontaine's ring](../ring-r-and-b-dr/residue-section-in-fontaines-ring.md), for the Teichmüller representatives in $W(\bar k) \subset \mathcal{O}_C$.

## Proof depends on

- [The logarithm series $\ln(1 + T)$](../../../../../../zeta-l-functions/multiple-zeta-values/q-analogues-of-multiple-zeta-values/part-05/log-one-add-series.md), for the formal series over $\mathbb{Q}$ in the truncated logarithm identity.
- [Legendre's formula](../../../../../../distribution-of-primes/prime-gaps-short-intervals/breusch-s-theorem-on-primes-between-x-and-9x-8/part-07/legendre-sum9.md), for the valuations of the factorials in the exponential series.
- [Power series identities over complete non-archimedean fields](../../../../../../p-adic-numbers/power-series-identities-over-complete-nonarchimedean-fields.md), for convergence, substitution and the inverse identities for $\log$ and $\exp$ on the open balls of radius $p^{-1/(p-1)}$ about $1$ and $0$, respectively.
- [Density and completeness in an ultrametric field](../../../../../../../Analysis/normed-groups-and-fields/algebraic-closure-from-a-dense-algebraically-clo/density-and-completeness-in-an-ultrametric-field.md), for algebraic closedness of $C$.
- [Existence of roots of arbitrary positive order](../../../../../../../FieldTheory/extensions-and-closure/algebraic-closures/every-element-of-an-algebraically-closed-field-h/existence-of-roots-of-arbitrary-positive-order.md), for $p^m$-th roots in $C$.
- [First principal units as a kernel](../../../../../../../RingTheory/local-rings/units-residues-dimension-and-depth-of-local-ring/principal-units-one-eq-ker-map-residue.md), for reduction of units modulo $\mathfrak{m}_C$.
- [Injectivity of Frobenius iterates](../../../../../../../Algebra/rings-and-fields/frobenius-endomorphism-basics/reduced-rings.md), for uniqueness of $p^m$-th roots in $\bar k$.
- [Roots of unity of power order in an algebraic closure](../../../../../../../FieldTheory/extensions-and-closure/separable-and-purely-inseparable-extensions/separable-extensions-over-separably-closed-field/roots-of-unity-in-separably-closed-fields/algebraic-closure-power-orders.md), for primitive $p^m$-th roots of unity in $\bar K$.
- [The multiplicative Teichmüller lift](../../../../../../../RingTheory/ideals-and-constructions/witt-vectors-delta-rings-and-prisms/witt-vectors/teichm-ller-lifts-and-expansions/multiplicative-lift.md), for multiplicativity of $a \mapsto [a]$.
- [Divisible abelian groups are injective](../../../../../../../Algebra/categories-of-algebraic-structures/groups-and-monoids/divisible-abelian-groups-are-injective/statement.md), for extension of homomorphisms from $p^{\mathbb{Z}}\mathcal{O}_C^\times$ to $C^\times$ with values in $(C,+)$.

## Expansion

A good expansion states and links:

- the identity (7.5) of truncated logarithm series modulo terms of high degree (Fontaine–Ouyang, Lemma 7.9), giving $\log(xy) = \log x + \log y$;
- the bijection $\log \colon 1 + p^c\mathcal{O}_C \to p^c\mathcal{O}_C$ with inverse $\exp$ for $c > 1/(p-1)$. Fontaine–Ouyang's (7.7) states it with $c = 1$, which needs $p \ne 2$: for $p = 2$, $\log(-1) = 0$. Surjectivity of $\log$ onto $C$ then uses $p^m$-th roots in the algebraically closed field $C$ (Theorem 4.2);
- the extension steps (7.8)–(7.10);
- the kernel on $1 + \mathfrak{m}_C$ (Exercise 7.10).

The statement rests only on Fontaine–Ouyang's book draft, cited below as context; it would be settled by a published treatment of the Iwasawa logarithm.

## Sources

- J.-M. Fontaine and Y. Ouyang, *Theory of p-adic Galois Representations*, book draft (PDF of 2022-05-26), archived at <http://web.archive.org/web/20261014003209/http://staff.ustc.edu.cn/~yiouyang/galoisrep.pdf>: §7.1.4, Lemma 7.9 (p. 157), steps (a)–(d) with (7.6)–(7.10) and Exercise 7.10 (p. 158); Theorem 4.2 (p. 87).
