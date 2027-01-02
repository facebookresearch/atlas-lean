# The checkerboard model satisfies the forcing formulas

Let $\lambda$ be a valid quadrant tiling from a finite tile set $\Gamma$, and consider the [epistemic checkerboard model of $\lambda$](../wang-tiling-checkerboard-model.md) with its distinguished world $(0, 0, m)$. That world satisfies $\heartsuit$, and every world of the model satisfies the [local checkerboard formula](checkerboard-local-formula.md) $\mathrm{local}$. For each $L \in \{\mathrm{APAL}, \mathrm{GAL}, \mathrm{CAL}\}$ it also satisfies the [checkerboard-forcing formula](checkerboard-forcing-formulas.md) $CB_L$ in $L$.

## Depends on

- [Epistemic checkerboard model of a Wang tiling](../wang-tiling-checkerboard-model.md)
- [Epistemic formula for the local checkerboard structure](checkerboard-local-formula.md)
- [Checkerboard-forcing formulas and the reduction formula](checkerboard-forcing-formulas.md)
- [Arbitrary, group and coalition announcement logics](../quantified-public-announcement-logics.md)

## Proof sketch

The centre $(0, 0, m)$ has even coordinates, so it carries $\heartsuit$. $\mathrm{local}$ is purely epistemic and is checked directly on the model. Fix a centre $t = (i, j, m)$ carrying $\heartsuit$; the other suits are similar.

- **Cycle formulas** ($c_{apa}$, $c_{ga}$, $c_{ca}$). After an announcement, either the nine worlds of the right–up–left–down walk from $t$ all remain, and the walk returns to $t$'s square; or one is removed, and the nested formula holds vacuously at that step. For GAL, the square agent's announcement keeps $t$ and the two side worlds of its own square that start and end the walk. For GAL and CAL the last step asks that the $u$-world of $t$'s square remain. What the square agent announces truly at $t$ is true in the whole square, and in CAL what the edge agent announces is true at this $u$-world too when it is true at the surviving $d$-world before it. The conjunct $\mathrm{ret}$ of $\mathrm{cyc}_{apa}$ is checked before any announcement: the lower side reached after right, up and left faces the upper side of the starting square, so $\mathrm{ret}$ holds.
- **Reachability formulas.** For APAL and CAL, if an announcement removes every $\clubsuit$-centre that the edge agent confuses with $t$, it removes the centre $(i+1, j, m)$ of the square to the right, so the required formula holds. For GAL, an announcement that the edge agent knows keeps every centre, so the square to the right keeps its $\clubsuit$-centre.

## Sources

- T. Ågotnes, H. van Ditmarsch, and T. French, *The Undecidability of Quantified Announcements*, Studia Logica 104(4), 597–640 (2016), <https://doi.org/10.1007/s11225-016-9657-0>; [corrected manuscript](https://arxiv.org/abs/2405.15671v2), §6, Lemma 6.3 and its proof, pp. 37–40, checks 5–11 (pp. 39–40) and Figure 7 (p. 38).
