# The Kummer map of the tame inertia quotient

Let $L/K$, $G_0$, $G_1$, $L_0$, $L_1$ and $N$ be as in
[A Kummer generator of the maximal tamely ramified subextension](kummer-generator-of-the-tame-subextension.md),
and $\varpi$ and $\alpha$ a uniformizer of $L_0$ and a root of $X^N - \varpi$ with $L_1 = L_0(\alpha)$, as there.
The residue field $k_L$ of $L$ is that of $L_0$; for $\varepsilon \in k_L$ let $[\varepsilon] \in \mathcal{O}_{L_0}$
be its [Teichmüller representative](teichmuller-representatives.md). Then the **Kummer map**

$$\kappa \colon \operatorname{Gal}(L_1/L_0) \to \mu_N(k_L), \qquad g \mapsto \varepsilon \text{ if } g\alpha = [\varepsilon]\alpha,$$

is a well-defined group isomorphism, where $\mu_N(k_L) = \{\varepsilon \in k_L : \varepsilon^N = 1\}$.

## Depends on

- [Ramification groups of a finite Galois extension of local fields](../../ramification-groups-in-the-lower-numbering/ramification-groups-of-a-finite-galois-extension.md), for $G_0$, $G_1$, $L_0$ and $L_1$
- [A Kummer generator of the maximal tamely ramified subextension](kummer-generator-of-the-tame-subextension.md), for $\varpi$ and $\alpha$
- [Teichmüller representatives of a complete discrete valuation ring](teichmuller-representatives.md), for the Teichmüller representatives $[\varepsilon]$

## Proof depends on

- [An element of a valuation subring that is a root of unity of order a unit of the subring and is `1` modulo its maximal ideal is `1`](../../../valuation-rings/inertia-and-places-above-a-prime/inertia-and-roots-of-unity/eq-one-of-pow-eq-one-of-residue-eq-one.md), for roots of unity of $\mathcal{O}_{L_1}$ with residue $1$
- [Residue Galois group as the quotient by inertia](../../ramification-groups-in-the-lower-numbering/residue-galois-group-as-the-quotient-by-inertia.md), for $k_L = k_{L_0}$
- [Ramification groups of a subgroup](../../ramification-groups-in-the-lower-numbering/ramification-groups-of-a-subgroup.md), for the inertia group of $L/L_0$
- [Order of the inertia group](../../../../NumberTheory/algebraic-number-theory/discriminants-ramification/card-inertia-eq-ramification-idx-in-mul.md), for the residue extension of $L/L_0$
- [Teichmüller representatives of a complete discrete valuation ring](teichmuller-representatives.md), for the multiplicativity of $\varepsilon \mapsto [\varepsilon]$
- [A Kummer generator of the maximal tamely ramified subextension](kummer-generator-of-the-tame-subextension.md), for $L_1 = L_0(\alpha)$

## Sources

- J.-M. Fontaine and Y. Ouyang, *Theory of p-adic Galois Representations*, 2022 version (preface dated May 24,
  2022), archived at <https://web.archive.org/web/20261014003209/http://staff.ustc.edu.cn/~yiouyang/galoisrep.pdf>:
  §1.3.1, p. 23, the passage after Remark 1.65 ("thus $k_L = k_{L_0}$ contains a primitive $N^{th}$-root of 1";
  "The homomorphism $\theta_0$ is the canonical isomorphism $\operatorname{Gal}(L_1/L_0) \xrightarrow{\sim}
  \mu_N(k_L)$, $g \mapsto \varepsilon$ if $g\alpha = [\varepsilon]\alpha$, where $[\varepsilon]$ is the Teichmüller
  representative of $\varepsilon$."), quoted here for the isomorphism of $\operatorname{Gal}(L_1/L_0)$; its
  identification with the $\theta_0$ of $L/K$ is corrected on
  [The tame inertia quotient through Kummer theory](../tame-inertia-through-kummer-theory.md).
