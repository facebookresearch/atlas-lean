# The Galois action on the tame inertia quotient factors through the residue field

Let $L/K$, $L_0$, $L_1$, $N$ and the Kummer map $\kappa$ be as in
[The Kummer map of the tame inertia quotient](kummer-map-of-the-tame-quotient.md), and $k_K$ the residue field of
$K$. Then there is a short exact sequence

$$1 \to \operatorname{Gal}(L_1/L_0) \to \operatorname{Gal}(L_1/K) \to \operatorname{Gal}(k_L/k_K) \to 1,$$

through which $\operatorname{Gal}(L_1/K)$ acts on $\operatorname{Gal}(L_1/L_0)$ by conjugation. As
$\operatorname{Gal}(L_1/L_0)$ is abelian, this action factors through $\operatorname{Gal}(k_L/k_K)$, and under
$\kappa$ it is the natural action of $\operatorname{Gal}(k_L/k_K)$ on $\mu_N(k_L)$: for
$h \in \operatorname{Gal}(L_1/K)$ with image $\bar h$ in $\operatorname{Gal}(k_L/k_K)$ and
$g \in \operatorname{Gal}(L_1/L_0)$,

$$\kappa(h g h^{-1}) = \bar h(\kappa(g)).$$

## Depends on

- [Residue Galois group as the quotient by inertia](../../ramification-groups-in-the-lower-numbering/residue-galois-group-as-the-quotient-by-inertia.md), for the map $\operatorname{Gal}(L_1/K) \to \operatorname{Gal}(k_L/k_K)$
- [The Kummer map of the tame inertia quotient](kummer-map-of-the-tame-quotient.md), for $\kappa$

## Proof depends on

- [Residue Galois group as the quotient by inertia](../../ramification-groups-in-the-lower-numbering/residue-galois-group-as-the-quotient-by-inertia.md), applied to $L_1/K$, for the exact sequence
- [The inertia and wild inertia fields as maximal subextensions](../../ramification-groups-in-the-lower-numbering/inertia-and-wild-inertia-fields.md), for the inertia group $\operatorname{Gal}(L_1/L_0)$ of $L_1/K$
- [Order of the inertia group](../../../../NumberTheory/algebraic-number-theory/discriminants-ramification/card-inertia-eq-ramification-idx-in-mul.md), for the residue extension of $L_1/K$
- [An element of a valuation subring that is a root of unity of order a unit of the subring and is `1` modulo its maximal ideal is `1`](../../../valuation-rings/inertia-and-places-above-a-prime/inertia-and-roots-of-unity/eq-one-of-pow-eq-one-of-residue-eq-one.md), for roots of unity of $\mathcal{O}_{L_1}$ with residue $1$
- [Teichmüller representatives of a complete discrete valuation ring](teichmuller-representatives.md), for the Teichmüller representatives $[\varepsilon]$
- [The Kummer map of the tame inertia quotient](kummer-map-of-the-tame-quotient.md), for $g\alpha = [\kappa(g)]\alpha$

## Sources

- J.-M. Fontaine and Y. Ouyang, *Theory of p-adic Galois Representations*, 2022 version (preface dated May 24,
  2022), archived at <https://web.archive.org/web/20261014003209/http://staff.ustc.edu.cn/~yiouyang/galoisrep.pdf>:
  §1.3.1, p. 24 ("By the short exact sequence $1 \to \operatorname{Gal}(L_1/L_0) \to \operatorname{Gal}(L_1/K) \to
  \operatorname{Gal}(k_L/k) \to 1$, $\operatorname{Gal}(L_1/K)$ acts on $\operatorname{Gal}(L_1/L_0)$ by conjugation.
  Because the group $\operatorname{Gal}(L_1/L_0)$ is abelian, this action factors through an action of
  $\operatorname{Gal}(k_L/k)$. The isomorphism $\operatorname{Gal}(L_1/L_0) \xrightarrow{\sim} \mu_N(k_L)$ then
  induces an action of $\operatorname{Gal}(k_L/k)$ over $\mu_N(k_L)$, which is the natural action of
  $\operatorname{Gal}(k_L/k)$.").
