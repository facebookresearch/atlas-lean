# The functionality conjuncts force two successor functions with different values

Let $\mathcal M = (W, R_u, R_r, V)$ be a relational model with two accessibility relations, in the semantics of the [modal logic of stepwise removal](../modal-logic-of-stepwise-removal.md), and suppose that the two (*Func*) conjuncts of the [tiling formula](tiling-formula.md),

$$
\mathsf U\langle -\top\rangle(\Box_u\bot \wedge \Diamond_r\top) \quad\text{and}\quad \mathsf U\langle -\top\rangle(\Box_r\bot \wedge \Diamond_u\top),
$$

are true at some point of $\mathcal M$, where $\mathsf U$ is the [universal modality](universal-modality.md). Then every point $x \in W$ has exactly one $R_u$-successor $R_u[x]$ and exactly one $R_r$-successor $R_r[x]$, and $R_u[x] \neq R_r[x]$.

## Remarks

The source states, in the proof of its Theorem 5.3: "The formula (*Func*) ensures that the relations $R_u$ and $R_r$ are functions, and that for every point $x$, that $R_u[x]\neq R_r[x]$ (the $R_u$ and $R_r$-images of $x$ are different)." (Section 5.2, p. 23). The page reads "functions" as functions defined at every point of $W$.

## Depends on

- [Modal logic of stepwise removal](../modal-logic-of-stepwise-removal.md)
- [Relational models with indexed accessibility relations](../rel-model.md)
- [The universal modality of stepwise removal logic](universal-modality.md)
- [The stepwise removal tiling formula of a set of tile types](tiling-formula.md)

## Proof depends on

- [The universal modality of stepwise removal logic holds where its argument holds at every point](universal-modality-holds-everywhere.md)

## Sources

- J. van Benthem, K. Mierzewski and F. Zaffora Blando, "The modal logic of stepwise removal", *The Review of Symbolic Logic* 15(1):36–63, 2022, doi:10.1017/S1755020320000258; read as [arXiv:2103.05117v1](https://arxiv.org/abs/2103.05117v1), whose numbering and page numbers are used here: the proof of Theorem 5.3, Section 5.2, p. 23.
