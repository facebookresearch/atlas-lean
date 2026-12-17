# The Fontaine–Wintenberger theorem for the cyclotomic tower

This node is still to be broken down. Let $K_0$, $\bar K$, $R$, $\pi$, $K_0^{\mathrm{cyc}}$ and $H_{K_0}$ be as in [The invariants of R under the Galois group of the cyclotomic extension of K_0](h-invariants-of-r-for-the-cyclotomic-tower.md), let $G_{K_0} = \operatorname{Gal}(\bar K/K_0)$, let $E_0 = k((\pi)) \subset \operatorname{Frac} R$, and let $E_0^s$ be the separable closure of $E_0$ in $\operatorname{Frac} R$. Then $E_0^s$ is dense in $\operatorname{Frac} R$ and stable under $G_{K_0}$. Every $g \in H_{K_0}$ restricts to an element $g|_{E_0^s}$ of $\operatorname{Gal}(E_0^s/E_0)$, and $g \mapsto g|_{E_0^s}$ is an isomorphism $H_{K_0} \to \operatorname{Gal}(E_0^s/E_0)$.

## Depends on

- [Fontaine's ring R and its valuation](../period-rings/ring-r-and-b-dr/the-ring-r.md)
- [The element ε of R and the cyclotomic character](../period-rings/ring-r-and-b-dr/the-element-epsilon.md), for $\pi$
- [The invariants of R under the Galois group of the cyclotomic extension of K_0](h-invariants-of-r-for-the-cyclotomic-tower.md), for the setting and $E_0 \subset (\operatorname{Frac} R)^{H_{K_0}}$

## Proof depends on


- [The invariants of R under the Galois group of an extension of K_0](invariants-of-r-under-a-subgroup.md), for $R^H$ and $(\operatorname{Frac} R)^H$ (item 1 under Expansion)
- [Totally ramified layers of the cyclotomic tower after a finite extension](totally-ramified-cyclotomic-layers.md), for the reduction in the proof of the degree formula (item 3 under Expansion)
- the steps listed under Expansion
- [The perfect norm field of an algebraic extension](perfect-norm-field.md)
- [Density of the separable closure of the cyclotomic norm field](cyclotomic-separable-closure-density.md)
- [Galois stability of the separable closure of the cyclotomic norm field](cyclotomic-separable-closure-stability.md)

## Expansion

Item 1 is covered by [The perfect norm field of an algebraic extension](perfect-norm-field.md) and [The invariants of R under the Galois group of an extension of K_0](invariants-of-r-under-a-subgroup.md) (Brinon–Conrad, Definition 13.2.3 and Proposition 13.2.4, p. 207). Item 7 is covered by the [density](cyclotomic-separable-closure-density.md) and [Galois stability](cyclotomic-separable-closure-stability.md) results (Fontaine–Ouyang, Theorem 5.13, pp. 122–123).

The remaining steps of Brinon–Conrad's norm-field proof for the base $K_0=W(k)[1/p]$ are:

2. Construct the imperfect norm field $E_M$ for every finite extension $M$ of $K_0^{\mathrm{cyc}}$ inside $\bar K$ and identify $E_{K_0^{\mathrm{cyc}}}$ with $E_0$. Show that the subring obtained by adjoining all $p$-power roots of elements of the valuation ring of $E_M$ is dense in $R_M$ (§13.3, Proposition 13.3.11, p. 215). For a finite Galois extension $M'/M$ in this setting, show that an element of $\operatorname{Gal}(M'/M)$ acting trivially on $R_{M'}$ is the identity (Corollary 13.3.12, p. 216).
3. Prove $[E_{M'}:E_M]=[M':M]$ for a finite tower $M'/M/K_0^{\mathrm{cyc}}$ inside $\bar K$ (Proposition 13.4.1, p. 216). The proof first reduces to totally ramified layers $L_n/L$, as recorded in [Totally ramified layers of the cyclotomic tower after a finite extension](totally-ramified-cyclotomic-layers.md).
4. For such a finite tower with $M'/M$ Galois, identify $\operatorname{Gal}(M'/M)$ with $\operatorname{Aut}(E_{M'}/E_M)$ via its induced action (Proposition 13.4.2, p. 217).
5. Show that every finite separable extension of $E_M$ in $\operatorname{Frac}R$ equals $E_{M'}$ for a finite extension $M'/M$ inside $\bar K$ (Proposition 13.4.4, pp. 218–219).
6. Establish the equivalence of Galois categories $M\mapsto E_M$ between finite extensions of $K_0^{\mathrm{cyc}}$ inside $\bar K$ and finite separable extensions of $E_0$ inside $\operatorname{Frac}R$ (Theorem 13.4.3, p. 218). Deduce that the union of the $E_M$ is $E_0^s$ and that restriction identifies $H_{K_0}$ with $\operatorname{Gal}(E_0^s/E_0)$ (§13.5, p. 224, the paragraph preceding Lemma 13.5.7 and the proof of that lemma).

## Sources

- O. Brinon and B. Conrad, *CMI summer school notes on p-adic Hodge theory* (preliminary version, June 24, 2009),
  <https://math.stanford.edu/~conrad/papers/notes.pdf>: §13.4, Theorem 13.4.3, p. 218, the equivalence of Galois
  categories between finite extensions of the cyclotomic extension inside $\bar K$ and finite separable extensions of
  its imperfect norm field inside $\operatorname{Frac} R$; §13.5, p. 224, the paragraph before Lemma 13.5.7, which
  deduces from it that the union of the norm fields of finite extensions is the separable closure of the norm field of
  the base inside $\operatorname{Frac} R$, and the proof of Lemma 13.5.7, which identifies the Galois group of the
  cyclotomic extension with the Galois group of that separable closure; Propositions 13.2.4 (p. 207), 13.3.11 (p. 215), 13.4.1 (p. 216), 13.4.2 (p. 217) and 13.4.4
  (pp. 218–219) and Corollary 13.3.12 (p. 216) for the proof.
- J.-M. Fontaine and Y. Ouyang, *Theory of p-adic Galois Representations*, 2022 version (preface dated May 24, 2022),
  <https://web.archive.org/web/20261014003209/http://staff.ustc.edu.cn/~yiouyang/galoisrep.pdf>: §5.2.3, Theorem 5.13,
  p. 122, which states the density of $E_0^s$ in $\operatorname{Fr} R$, its stability under $G_{K_0}$ and the
  restriction isomorphism, with a proof on pp. 122–123 through the algebraic closure of $E_0$ in $\operatorname{Fr} R$,
  Krasner's lemma and their Lemma 5.15 (p. 124).
- Attribution, not read for this page: J.-M. Fontaine and J.-P. Wintenberger, *C. R. Acad. Sci. Paris* 288 (1979); J.-P. Wintenberger, *Ann. Sci. École Norm. Sup.* 16 (1983).
