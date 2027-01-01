# Residue and principal factors of Fontaine's unit group

Let $K$ be a complete discretely valued field of characteristic zero with perfect residue field $k$ of characteristic $p>0$. Let $C$ be the completion of an algebraic closure $\bar K$, with $v_C(p)=1$, and write $\bar k$ for its residue field. Use Fontaine's ring $R$ of compatible sequences $x=(x^{(n)})_{n\ge0}$ in $\mathcal O_C$ with $(x^{(n+1)})^p=x^{(n)}$, with $v_R(x)=v_C(x^{(0)})$. Let $s:\bar k\to R$ be the residue section given by compatible Teichmüller lifts. Write $[a]\in\mathcal O_C$ for the Teichmüller representative of $a\in\bar k$, and $U_C^+$ and $U_R^+$ for the units in $\mathcal O_C$ and $R$ reducing to $1$. Multiplication gives group isomorphisms

$$
\bar k^\times\times U_C^+\longrightarrow\mathcal O_C^\times,\qquad(a,u)\longmapsto[a]u,
$$

$$
\bar k^\times\times U_R^+\longrightarrow R^\times,\qquad(a,u)\longmapsto s(a)u.
$$

## Depends on

- [Fontaine's ring R and its valuation](the-ring-r.md)
- [Valuation subgroups of Fontaine's unit group](valuation-subgroups-of-fontaines-unit-group.md)
- [The residue section in Fontaine's ring](residue-section-in-fontaines-ring.md)
- [The multiplicative Teichmüller lift](../../../../../../../RingTheory/ideals-and-constructions/witt-vectors-delta-rings-and-prisms/witt-vectors/teichm-ller-lifts-and-expansions/multiplicative-lift.md)
- [Direct product of two groups](../../../../../../../GroupTheory/group-basics/products-and-standard-examples/direct-product-of-groups.md)

## Proof depends on

- [First principal units as a kernel](../../../../../../../RingTheory/local-rings/units-residues-dimension-and-depth-of-local-ring/principal-units-one-eq-ker-map-residue.md), for the two reduction maps
- [The residue section in Fontaine's ring](residue-section-in-fontaines-ring.md), for the residue representatives in $R$
- [The multiplicative Teichmüller lift](../../../../../../../RingTheory/ideals-and-constructions/witt-vectors-delta-rings-and-prisms/witt-vectors/teichm-ller-lifts-and-expansions/multiplicative-lift.md), for the multiplicative representatives in $\mathcal O_C$

## Sources

- J.-M. Fontaine, [*Le corps des périodes p-adiques*](https://www.numdam.org/item/AST_1994__223__59_0.pdf#page=22), Astérisque 223 (1994), Exposé II, §3.1.2, p. 79, for both decompositions.
- O. Brinon and B. Conrad, [*CMI Summer School Notes on p-adic Hodge Theory*](https://math.stanford.edu/~conrad/papers/notes.pdf#page=137), preliminary version of 24 June 2009, end of p. 137, after the proof of Lemma 9.2.2, for the decomposition of $R^\times$.
- J.-M. Fontaine and Y. Ouyang, [*Theory of p-adic Galois Representations*](http://web.archive.org/web/20261014003209/http://staff.ustc.edu.cn/~yiouyang/galoisrep.pdf#page=128), book draft of 26 May 2022, §5.1.3(b) and Proposition 5.8(1), pp. 118–119, for the two factorizations in the draft.
