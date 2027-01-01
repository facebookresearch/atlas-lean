# Frobenius eigenspaces of B_cris^+ and the ring B_e

Let $K$ be a complete discretely valued field of characteristic zero with perfect residue field
of characteristic $p>0$. Let $C$ be the completion of an algebraic closure of $K$, and let $R$
be Fontaine's ring of compatible $p$-power roots in $\mathcal O_C$, with maximal ideal $\mathfrak m_R$.
Write $\theta\colon B_{\mathrm{dR}}^+\to C$ for the residue map and $t=\log[\varepsilon]$ for the period of a compatible system $\varepsilon$ of
primitive $p$-power roots of unity. Use the crystalline rings
$B_{\mathrm{cris}}^+=A_{\mathrm{cris}}[1/p]$ and $B_{\mathrm{cris}}=B_{\mathrm{cris}}^+[1/t]$ inside
$B_{\mathrm{dR}}$, with Frobenius $\varphi$.

For integers $h\ge 1$ and $d$, put

$$P_{h,d}=\{x\in B_{\mathrm{cris}}:\varphi^h(x)=p^d x\},\qquad P_{h,d}^+=P_{h,d}\cap B_{\mathrm{cris}}^+.$$

Write ${}^h B_e=P_{h,0}$ and $B_e=P_{1,0}$. Each $P_{h,d}$ is a $\mathbb Q_p$-vector space
and a module over the ring ${}^h B_e$. For any integers $d,d'$ one has
$P_{h,d}P_{h,d'}\subseteq P_{h,d+d'}$. For $d\ne 0$, $P_{h,d}$ is not a unital subring:
$1\notin P_{h,d}$. For example, $t\in P_{1,1}^+$ and $t^2\in P_{1,2}^+$.
The ring $B_e$ contains $\mathbb Q_p$, and $P_{1,d}=B_e t^d$ is free of rank one over $B_e$.

Let $U$ be the image of $1+\mathfrak m_R$ under Fontaine's logarithm $x\mapsto\log[x]$.
For $h=1$ the eigenspaces in the positive crystalline ring have the following description:

1. [The fixed part in filtration degree zero](a-cris-and-b-cris/exact-sequences-for-fil-r-b-cris.md) is
   $B_e\cap B_{\mathrm{dR}}^+=\mathbb Q_p$, and $P_{1,d}^+=0$ for every $d<0$.
2. $P_{1,1}^+=U$. Under this identification the [exact sequence for U](a-cris-and-b-cris/logarithm-on-principal-units-of-r.md) reads

    $$0\longrightarrow\mathbb Q_p t\longrightarrow P_{1,1}^+\xrightarrow{\theta} C\longrightarrow 0.$$

3. For every $u\in U\setminus\mathbb Q_p t$ and every integer $d\ge 1$,

    $$P_{1,d}^+=\left\{\sum_{i=0}^{d-1} x_i u^i t^{d-1-i}:x_0,\ldots,x_{d-1}\in U\right\}.$$

    Thus products of $d$ elements of $U$ span $P_{1,d}^+$ over $\mathbb Q_p$, and $\theta(P_{1,d}^+)=C$.

## Depends on

- [Fontaine's ring R and its valuation](ring-r-and-b-dr/the-ring-r.md)
- [Valuation subgroups of Fontaine's unit group](ring-r-and-b-dr/valuation-subgroups-of-fontaines-unit-group.md)
- [The system of roots of unity ε](ring-r-and-b-dr/the-element-epsilon.md)
- [Fontaine's map θ](ring-r-and-b-dr/fontaine-s-map-theta.md) and [the de Rham period rings](ring-r-and-b-dr/b-dr-plus.md)
- [The period t](ring-r-and-b-dr/the-element-t.md)
- [The ring A_cris and its embedding in B_dR^+](a-cris-and-b-cris/a-cris.md)
- [The element t lies in A_cris, and the ring B_cris](a-cris-and-b-cris/t-in-a-cris.md)
- [The crystalline Frobenius](a-cris-and-b-cris/frobenius-on-b-cris.md)
- [Fontaine's logarithm](a-cris-and-b-cris/fontaine-logarithm.md) and [its image U](a-cris-and-b-cris/logarithm-on-principal-units-of-r.md)

## Proof depends on

- [The inversion of t in B_cris](a-cris-and-b-cris/t-in-a-cris.md) and [the action of Frobenius on t](a-cris-and-b-cris/frobenius-on-b-cris.md)
- [The uniformizer t and the de Rham filtration](ring-r-and-b-dr/the-element-t.md)
- [The filtered crystalline exact sequences](a-cris-and-b-cris/exact-sequences-for-fil-r-b-cris.md), for the kernel in filtration degree zero
- [The exact sequence for U](a-cris-and-b-cris/logarithm-on-principal-units-of-r.md), for degree one
- [Principal parts of logarithmic periods](principal-parts-of-logarithmic-periods.md), for degrees $d\ge 2$

## Sources

- P. Colmez and J.-M. Fontaine, *Construction des représentations p-adiques semi-stables*, Invent. Math. 140 (2000), 1–43.
  Numbering and pages follow [Colmez's copy](https://webusers.imj-prg.fr/~pierre.colmez/CF.pdf): introduction, p. 2;
  §§1.1–1.5, especially Proposition 1.2 and the diagrams on p. 10; §1.6, Proposition 1.3 (i)–(iii) and proof, pp. 11–12
  (the polynomial description in the pole filtration, with $v=u/t$ and coefficients in $U(-1)$);
  §4.2, proof of Proposition 4.4, p. 24 (change of Frobenius eigenvalue by a power of $t$).
- L. Fargues and J.-M. Fontaine, *Courbes et fibrés vectoriels en théorie de Hodge p-adique*, Astérisque 406 (2018).
  Numbering and pages follow [Fargues's copy](https://webusers.imj-prg.fr/~laurent.fargues/Courbe_fichier_principal.pdf):
  Examples 5.2.6 and 5.2.9 and the proof of Theorem 5.2.7, pp. 155–158 (the graded algebra and the filtration by pole order);
  Propositions 4.1.2–4.1.3, pp. 102–103, Theorem 6.2.1, p. 195, and Corollary 6.4.3, p. 204
  (vanishing, factorization and reduction in the graded algebra for the auxiliary period ring $B$),
  with Theorem 6.5.2 (5)–(7), p. 205 (comparison with the crystalline rings for $E=\mathbb Q_p$);
  Chapter 10, introduction and proof of Proposition 10.2.12, pp. 263 and 273 (the eigenspaces after inverting $t$).
  In the same volume, P. Colmez, *La courbe de Fargues et Fontaine*, §1.2, pp. 2–3 (period rings),
  pp. 8–9 (the graded algebra and the logarithmic description of degree one), and §2.3.3, p. 19,
  including Remark 2.19 (the pole filtration in terms of the Frobenius eigenspaces in $\widetilde B_{\mathrm{rig}}^+$).
- J.-M. Fontaine and Y. Ouyang, *Theory of p-adic Galois Representations*, book draft (PDF of 2022-05-26), archived at <http://web.archive.org/web/20261014003209/http://staff.ustc.edu.cn/~yiouyang/galoisrep.pdf>: §7.3.1, Definition 7.27, the paragraph before Theorem 7.28, Theorem 7.28 (1)–(3) and their proofs, pp. 170–171; Theorem 7.26 (1) and (3), p. 169; Definition 7.11, Lemma 7.12 ((7.16)) and Remark 7.13, p. 160.
