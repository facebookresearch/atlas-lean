# The residue section in Fontaine's ring

Let $K$ be a complete discretely valued field of characteristic zero with perfect residue field $k$ of characteristic $p>0$. Let $C$ be the completion of an algebraic closure $\bar K$, with $v_C(p)=1$, and write $\bar k$ for its residue field. Use Fontaine's ring $R$ of compatible sequences $x=(x^{(n)})_{n\ge0}$ in $\mathcal O_C$ with $(x^{(n+1)})^p=x^{(n)}$, with $v_R(x)=v_C(x^{(0)})$. For $a\in\bar k$, write $[a]$ for its Teichmüller representative in $W(\bar k)\subset\mathcal O_C$, and $a^{p^{-n}}$ for its unique $p^n$-th root in $\bar k$. A ring section of reduction $R\to\bar k$ is given by

$$
s:\bar k\longrightarrow R,\qquad a\longmapsto\bigl([a^{p^{-n}}]\bigr)_{n\ge0}.
$$

## Depends on

- [Fontaine's ring R and its valuation](the-ring-r.md)
- [Teichmüller expansion of Witt vectors over a perfect ring](witt-vectors-of-a-perfect-ring.md)
- [The multiplicative Teichmüller lift](../../../../../../../RingTheory/ideals-and-constructions/witt-vectors-delta-rings-and-prisms/witt-vectors/teichm-ller-lifts-and-expansions/multiplicative-lift.md)

## Proof depends on

- [Fontaine's ring R and its valuation](the-ring-r.md), for passage between compatible sequences modulo $p$ and in $\mathcal O_C$ and the residue field
- [The multiplicative Teichmüller lift](../../../../../../../RingTheory/ideals-and-constructions/witt-vectors-delta-rings-and-prisms/witt-vectors/teichm-ller-lifts-and-expansions/multiplicative-lift.md), for the products and powers of the chosen representatives

## Expansion

Track the embedding of the completed maximal unramified coefficient ring and compare the lifted coordinates with the residue-field embedding modulo $p$. For uniqueness, fix the coefficient map $k\to R$ and compare sections as $k$-algebra maps, using separability of $\bar k/k$. Also track compatibility with the Galois action on the residue field.

## Sources

- J.-M. Fontaine, [*Le corps des périodes p-adiques*](https://www.numdam.org/item/AST_1994__223__59_0.pdf#page=7), Astérisque 223 (1994), Exposé II, §1.2.4(a),(c), p. 64, for the subring given by the Teichmüller coordinates, applied with $W(\bar k)$ and $\mathcal O_C$.
- O. Brinon and B. Conrad, [*CMI Summer School Notes on p-adic Hodge Theory*](https://math.stanford.edu/~conrad/papers/notes.pdf#page=51), preliminary version of 24 June 2009, Remark 4.2.4, pp. 50–51, for $W(\bar k)\subset\mathcal O_C$; (4.2.2)–(4.2.3), p. 51, Proposition 4.3.1, p. 52, and Lemma 4.3.3, p. 53, for the ring map, compatible lifts and residue field.
- J.-M. Fontaine and Y. Ouyang, [*Theory of p-adic Galois Representations*](http://web.archive.org/web/20261014003209/http://staff.ustc.edu.cn/~yiouyang/galoisrep.pdf#page=126), book draft of 26 May 2022, the paragraph before Proposition 5.6 and Proposition 5.6, p. 116, for the coordinate formula. The statement here specifies the canonical section, without the draft’s unrestricted uniqueness assertion.
