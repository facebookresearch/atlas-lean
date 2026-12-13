# The confluence conjunct makes two successor functions commute

Let $\mathcal M = (W, R_u, R_r, V)$ be a relational model with two accessibility relations, in the semantics of the [modal logic of stepwise removal](../modal-logic-of-stepwise-removal.md), in which $R_u$ and $R_r$ are functions: every point $x \in W$ has exactly one $R_u$-successor $R_u[x]$ and exactly one $R_r$-successor $R_r[x]$. If the (*Conf*) conjunct of the [tiling formula](tiling-formula.md),

$$
\mathsf U\langle -\top\rangle(\Diamond_r\Box_u\bot \wedge \Diamond_u\Box_r\bot),
$$

is true at some point of $\mathcal M$, where $\mathsf U$ is the [universal modality](universal-modality.md), then $R_u[R_r[x]] = R_r[R_u[x]]$ for every $x \in W$.

## Remarks

The source states, in the proof of its Theorem 5.3, right after deriving from (*Func*) that $R_u$ and $R_r$ are functions: "The formula (*Conf*) then guarantees that the functions commute: $R_{u}\circ R_{r} = R_{r}\circ R_{u}$." (Section 5.2, p. 23). The page assumes the functionality as a hypothesis; the source derives it from the (*Func*) conjuncts, as [the functionality conjuncts](functionality-conjuncts-force-functions.md) page states.

## Depends on

- [Modal logic of stepwise removal](../modal-logic-of-stepwise-removal.md)
- [Relational models with indexed accessibility relations](../rel-model.md)
- [The universal modality of stepwise removal logic](universal-modality.md)
- [The stepwise removal tiling formula of a set of tile types](tiling-formula.md)

## Proof depends on

- [The universal modality of stepwise removal logic holds where its argument holds at every point](universal-modality-holds-everywhere.md)

## Sources

- J. van Benthem, K. Mierzewski and F. Zaffora Blando, "The modal logic of stepwise removal", *The Review of Symbolic Logic* 15(1):36–63, 2022, doi:10.1017/S1755020320000258; read as [arXiv:2103.05117v1](https://arxiv.org/abs/2103.05117v1), whose numbering and page numbers are used here: the proof of Theorem 5.3, Section 5.2, p. 23.
