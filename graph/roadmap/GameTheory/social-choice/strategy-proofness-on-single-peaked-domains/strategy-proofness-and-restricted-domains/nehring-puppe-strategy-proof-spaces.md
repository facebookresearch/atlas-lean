# Nehring-Puppe strategy-proofness on property spaces

On any space of alternatives described by properties, with preferences single-peaked with respect to the induced betweenness, the unanimous strategy-proof rules are exactly issue-by-issue committee voting whose committees jointly avoid infeasible combinations of properties.

**Setting.** Let $(X,\mathcal H)$ be a property space with critical families as in [Majority consistency on median spaces](../../computational-social-choice/aggregation-and-judgment-theorems/nehring-puppe-median-space-majority.md). Say $y$ is *between* $x$ and $z$ if every $H\in\mathcal H$ containing both $x$ and $z$ contains $y$. A linear order $\succ$ with top $\tau$ is *generalized single-peaked* if $y\succ z$ whenever $y\ne z$ and $y$ is between $\tau$ and $z$. Let $\mathcal S$ be the set of such orders and $N=\{1,\dots,n\}$.

**Definition (voting by issues).** A *structure of committees* assigns to each $H\in\mathcal H$ a nonempty upward-closed family $\mathcal W_H\subseteq 2^N$ with $\emptyset\notin\mathcal W_H$ (compare [Voting by committees](voting-by-committees-rule.md)), such that $S\in\mathcal W_H$ iff $N\setminus S\notin\mathcal W_{X\setminus H}$, and $H\subseteq H'$ implies $\mathcal W_H\subseteq\mathcal W_{H'}$. It has the *intersection property* if for every critical family $\mathcal G$ and every choice $S_H\in\mathcal W_H$ for $H\in\mathcal G$,

$$
\bigcap_{H\in\mathcal G}S_H\ne\emptyset .
$$

**Theorem (Nehring-Puppe 2007).** A social choice function $f:\mathcal S^N\to X$ is unanimous and strategy-proof if and only if there is a structure of committees with the intersection property such that $f(\succ)\in H$ iff $\{i : \tau(\succ_i)\in H\}\in\mathcal W_H$, for every $H\in\mathcal H$ and every profile.

## Expansion

- Show unanimous strategy-proof rules on generalized single-peaked domains depend only on tops and are monotone with respect to betweenness.
- Show for each property whether the outcome has it depends only on which voters' tops have it, defining winning-coalition families W_H.
- Derive the complement and monotonicity conditions, and show feasibility of the outcome is equivalent to the intersection property over critical families.
- Check the converse: voting by issues with these conditions is strategy-proof.

## Depends on

- [Voting by committees](voting-by-committees-rule.md)

## Proof depends on

- [Voting by committees](voting-by-committees-rule.md)
- [Barbera-Sonnenschein-Zhou voting by committees](bsz-voting-by-committees.md)
- [Majority consistency on median spaces](../../computational-social-choice/aggregation-and-judgment-theorems/nehring-puppe-median-space-majority.md)

## Sources

- [Nehring and Puppe (2007), The structure of strategy-proof social choice, Part I: General characterization and possibility results on median spaces, Journal of Economic Theory 135, 269-305](https://doi.org/10.1016/j.jet.2006.04.008)
