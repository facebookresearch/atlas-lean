# Principal parts of logarithmic periods

Let $K$ be a complete discretely valued field of characteristic zero with perfect residue field of
characteristic $p>0$, and let $C$ be the completion of an algebraic closure of $K$. Write $R$ for
Fontaine's ring of compatible $p$-power roots in $\mathcal O_C$ and $\mathfrak m_R$ for its maximal ideal.
Let $U\subset B_{\mathrm{cris}}^+$ be the image of $1+\mathfrak m_R$ under Fontaine's logarithm $x\mapsto\log[x]$.
For a compatible system $\varepsilon$ of primitive $p$-power roots of unity put $t=\log[\varepsilon]$.
In $B_{\mathrm{dR}}$ set $V=t^{-1}U$.

Fix $v\in V\setminus\mathbb Q_p$. For each integer $r\ge 2$, let

$$X_r=\left\{\sum_{i=0}^{r-1} b_i v^i : b_0,\ldots,b_{r-1}\in V\right\}.$$

Taking the principal part, that is, reducing modulo $B_{\mathrm{dR}}^+$, gives an exact sequence
of $\mathbb Q_p$-vector spaces

$$0\longrightarrow\mathbb Q_p\longrightarrow X_r\longrightarrow t^{-r} B_{\mathrm{dR}}^+/B_{\mathrm{dR}}^+\longrightarrow 0,$$

where the first map out of $\mathbb Q_p$ is the inclusion.

## Depends on

- [Fontaine's ring R and its valuation](ring-r-and-b-dr/the-ring-r.md)
- [Valuation subgroups of Fontaine's unit group](ring-r-and-b-dr/valuation-subgroups-of-fontaines-unit-group.md)
- [The system of roots of unity ε](ring-r-and-b-dr/the-element-epsilon.md)
- [The de Rham period rings](ring-r-and-b-dr/b-dr-plus.md)
- [The period t](ring-r-and-b-dr/the-element-t.md)
- [The ring A_cris and its embedding in B_dR^+](a-cris-and-b-cris/a-cris.md), for $B_{\mathrm{cris}}^+$
- [Fontaine's logarithm](a-cris-and-b-cris/fontaine-logarithm.md)
- [Its image U on principal units](a-cris-and-b-cris/logarithm-on-principal-units-of-r.md)

## Proof depends on

- [The exact sequence for U](a-cris-and-b-cris/logarithm-on-principal-units-of-r.md), for the reduction of logarithmic periods and their Frobenius eigenvalue
- [Fontaine's map θ](ring-r-and-b-dr/fontaine-s-map-theta.md) and [the uniformizer t and the graded pieces of the de Rham filtration](ring-r-and-b-dr/the-element-t.md)
- [The ring B_cris](a-cris-and-b-cris/t-in-a-cris.md) and [its Frobenius](a-cris-and-b-cris/frobenius-on-b-cris.md)
- [The filtered crystalline exact sequences](a-cris-and-b-cris/exact-sequences-for-fil-r-b-cris.md), for the kernel in filtration degree zero

## Sources

- P. Colmez and J.-M. Fontaine, *Construction des représentations p-adiques semi-stables*, Invent. Math. 140 (2000), 1–43.
  Numbering and pages follow [Colmez's copy](https://webusers.imj-prg.fr/~pierre.colmez/CF.pdf): introduction, p. 2;
  §§1.1–1.5, pp. 5–11 (the case of $C$, with $V$ denoted by $U(-1)$ in §1.6);
  §1.6, proof of Proposition 1.3 (iii)–(iv), p. 12, the upper row of the diagram for $X_r$.
