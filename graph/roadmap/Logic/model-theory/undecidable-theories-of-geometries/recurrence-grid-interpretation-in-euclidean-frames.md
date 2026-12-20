# Labelled recurrence grids are uniformly interpretable in Euclidean Cartesian frames

Expand the [grid $G=(\mathbb N^2,H,V)$](decoded-structure-of-a-labelled-cartesian-frame.md) by the binary relation

$$
R=\{((0,i),(0,j)):i,j\in\mathbb N,\ i<j\}.
$$

This is the *recurrence grid*. For each nonempty finite set $S$ of tile symbols, write $\mathcal R_S$ for all its $S$-labellings and $\mathcal C(\mathbb R^n,S)$ for all [$S$-labelled Cartesian frames](decoded-structure-of-a-labelled-cartesian-frame.md) on $\mathbb R^n$ with its [betweenness relation](affine-betweenness-structures.md).

**Uniform interpretation.** For nonempty classes $\mathcal B$ of structures in a purely relational vocabulary $\sigma$ and $\mathcal C$ of structures in a vocabulary $\tau$ with relations and possibly constants, use first-order $\tau$-formulas $\varphi_{\mathrm{Dom}}(x)$ and $\varphi_Q(x_1,\ldots,x_k)$ for each $k$-ary $Q\in\sigma$. There must be a surjection $F:\mathcal C\to\mathcal B$ and, for each $C\in\mathcal C$, a bijection $f$ from the domain of $F(C)$ onto the set defined by $\varphi_{\mathrm{Dom}}$ in $C$ such that for every $Q$ and tuple $\bar u$ in $F(C)$,

$$
Q^{F(C)}(\bar u)\iff C\models\varphi_Q(f(\bar u)).
$$

The interpretation is the translation $I$ of first-order $\sigma$-formulas that replaces $Q(\bar x)$ by $\varphi_Q(\bar x)$, leaves equality unchanged, commutes with negation and conjunction, and sends $\exists x\,\psi$ to $\exists x\,(\varphi_{\mathrm{Dom}}(x)\land I(\psi))$.

**Theorem.** Let $n\ge 2$. There is a computable function $K$ which, for every nonempty finite set $S$ of tile symbols, is a uniform interpretation of $\mathcal R_S$ in $\mathcal C(\mathbb R^n,S)$. The source vocabulary is $\{H,V,R\}\cup S$ and the target vocabulary is $\{\beta,P,p_0,p_x,p_y\}$.

## Depends on

- [Affine betweenness structures](affine-betweenness-structures.md)
- [The structure decoded from a labelled Cartesian frame](decoded-structure-of-a-labelled-cartesian-frame.md)

## Proof depends on

- [ω-like sequences in Euclidean space are copies of the naturals](omega-like-sequences-in-euclidean-space-are-copies-of-the-naturals.md)
- [A labelled Cartesian frame decodes to a labelled supergrid](labelled-supergrid-in-a-cartesian-frame.md)

## Expansion

- For $T=\mathbb R^n$, verify that $\mathcal D_C$ is isomorphic to an $S$-labelled grid on $\mathbb N^2$, not just to a labelled supergrid.
- Specify and verify a first-order formula in the frame vocabulary that picks out exactly the ordered pairs in $R$ under that isomorphism.
- Establish surjectivity onto $\mathcal R_S$: account for every prescribed labelling, not just the labelling read from a given frame. Check computability of the full translation uniformly in the tile symbols.

## Sources

- A. Kuusisto, J. Meyers and J. Virtema, *Undecidable First-Order Theories of Affine Geometries*, Logical Methods in Computer Science 9(4:26), 2013, [arXiv:1310.8200v3](https://arxiv.org/abs/1310.8200v3), §§2.1–2.2 (uniform interpretations and the recurrence grid), §4.2, p. 15 (labellings), proof of Lemma 4.13 and Lemma 4.14, p. 16 (the recurrence-grid statement and its reference to Lemma 4.7 and the proof of Lemma 4.13).
