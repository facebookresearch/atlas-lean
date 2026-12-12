# Mixed identity for the two weighted forest extractions

Let $\Delta_1,\Delta_2$ be the operators (3.7) for the subforest families $\mathcal A_1,\mathcal A_2$ of Definition 4.1. On the triangular bigraded space of decorated forests using colours $0,1,2$,

$$
\mathcal M^{(13)(2)(4)}(\Delta_1\otimes\Delta_1)\Delta_2=(\mathrm{id}\otimes\Delta_2)\Delta_1,
$$

where $\mathcal M^{(13)(2)(4)}(a\otimes b\otimes c\otimes d)=ac\otimes b\otimes d$ and the product is the forest product. The subforest families obey the mixed nesting identity: for each forest and pair $A,B$ of subforests,

$$
\begin{aligned}
&A\in\mathcal A_1(F,c),\quad B\in\mathcal A_2(F,c\cup_1 A)\\
&\quad\Longleftrightarrow\quad
B\in\mathcal A_2(F,c),\quad
A\in\mathcal A_1(F,c\cup_2 B)\sqcup\mathcal A_1(B,c|_B),
\end{aligned}
$$

where the disjoint-union notation on the right is the family of all unions of one subforest from each of the two families.

## Depends on

- [Weighted extraction and contraction of coloured subforests](weighted-subforest-extraction-and-contraction.md)

## Proof depends on

- [Weighted extraction and contraction of coloured subforests](weighted-subforest-extraction-and-contraction.md)

## Expansion

Verify the split into the part inside $B$ and the part disjoint from $B$ in (3.47). Reindex the boundary and polynomial decorations of the terms using the coefficient identities in the proof of Proposition 3.27.

## Sources

- Y. Bruned, M. Hairer, and L. Zambotti, *Algebraic renormalisation of regularity structures*, Invent. Math. 215 (2019), 1039–1156, Assumption 6, Proposition 3.27 with (3.47)–(3.49), and Lemma 4.4, pp. 1084–1087, 1091–1092, [published article](https://doi.org/10.1007/s00222-018-0841-x).
