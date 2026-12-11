# Surjectivity of the restriction to the separable closure of k((π))

This node is still to be broken down. Let $E_0 = k((\pi))$, its separable closure $E_0^s$ in $\operatorname{Frac} R$, $H_{K_0} = \operatorname{Gal}(\bar K/K_0^{\mathrm{cyc}})$ and the homomorphism $H_{K_0} \to \operatorname{Gal}(E_0^s/E_0)$, $g \mapsto g|_{E_0^s}$, be as in [The Galois action on k((π)) and its separable closure in Frac R](galois-action-on-the-separable-closure-of-e0.md). Then every element of $\operatorname{Gal}(E_0^s/E_0)$ is $g|_{E_0^s}$ for some $g \in H_{K_0}$: the homomorphism $g \mapsto g|_{E_0^s}$ is surjective.

## Depends on

- [The Galois action on k((π)) and its separable closure in Frac R](galois-action-on-the-separable-closure-of-e0.md), for the setting and the restriction homomorphism

## Proof depends on

- [Injectivity of the restriction to the separable closure of k((π))](injectivity-of-the-restriction-map.md), to identify $H_{K_0}$ with a subgroup $H$ of $\operatorname{Gal}(E_0^s/E_0)$
- the steps listed under Expansion, for $H$ closed in $\operatorname{Gal}(E_0^s/E_0)$
- [The closure of a Galois subgroup is the fixing group of its fixed field](../../../../../../FieldTheory/galois-theory/topological-closure-eq-fixing-subgroup-f.md), so that if $H$ is closed and proper, its fixed field $F = (E_0^s)^H$ satisfies $E_0 \subsetneq F$
- [The invariants of R under the Galois group of the cyclotomic extension of K_0](../h-invariants-of-r-for-the-cyclotomic-tower.md), clause 1, for $F \subset (\operatorname{Frac} R)^{H_{K_0}} = \widehat{E_0^{\mathrm{rad}}}$
- [No separable extension inside the completed perfect closure](../no-separable-extension-in-the-completed-perfect-closure.md), applied to the complete field $E_0$, which contradicts $E_0 \subsetneq F \subset \widehat{E_0^{\mathrm{rad}}}$ with $F$ separable over $E_0$

## Expansion

A good expansion states and links:

1. the continuity of the restriction homomorphism $H_{K_0} \to \operatorname{Gal}(E_0^s/E_0)$ for the Krull topologies, from the continuity of the action of $G_{K_0}$ on $\operatorname{Frac} R$, so that its image, the image of the compact group $H_{K_0}$, is closed (Fontaine–Ouyang, proof of Theorem 5.13, p. 123: "We identify $H = \operatorname{Gal}(\overline{K}/K_0^{\mathrm{cyc}})$ with a closed subgroup of $\operatorname{Gal}(E_0^s/E_0)$ by injectivity").

## Sources

- J.-M. Fontaine and Y. Ouyang, *Theory of p-adic Galois Representations*, 2022 version (preface dated May 24, 2022),
  <http://staff.ustc.edu.cn/~yiouyang/galoisrep.pdf>:
  - proof of Theorem 5.13, p. 123: "Surjectivity: We identify $H = \operatorname{Gal}(\overline{K}/K_0^{\mathrm{cyc}})$ with a closed subgroup of $\operatorname{Gal}(E_0^s/E_0)$ by injectivity. If the above map is not onto, we have $E_0 \subsetneq F = (E_0^s)^H \subset (\operatorname{Fr} R)^H = \widehat{E_0^{\mathrm{rad}}}$, that is, $F$ is a separable proper extension of $E_0$ contained in $\widehat{E_0^{\mathrm{rad}}}$. To finish the proof, we just need to prove the following lemma."
  - §5.2.3, Lemma 5.15, p. 124: "Let $E$ be a complete field of characteristic $p > 0$. There is no nontrivial separable extension $F$ of $E$ contained in $\widehat{E^{\mathrm{rad}}}$."
