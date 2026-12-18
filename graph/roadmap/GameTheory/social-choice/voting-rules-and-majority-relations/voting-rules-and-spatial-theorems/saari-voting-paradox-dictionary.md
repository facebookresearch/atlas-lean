# Saari's dictionary of voting paradoxes

For generic choices of positional rules on all subsets of candidates, every assignment of rankings to the subsets is produced by some profile; the Borda count on every subset admits the fewest such inconsistencies.

**Setting.** Let $A$ be finite with $m=|A|\ge 3$. For each $S\subseteq A$ with $|S|\ge 2$ choose a positional score vector $w^S\in\mathbb{R}^{|S|}$ (nonincreasing and nonconstant) and call $\mathbf{w}=(w^S)_S$ a positional system. A profile of strict rankings of $A$ induces rankings of each $S$; tallying them with $w^S$ gives a complete weak order $R_S(\mathbf{n})$ on $S$. The dictionary of $\mathbf{w}$ is the set of all lists $(R_S(\mathbf{n}))_{S}$ over profiles $\mathbf{n}$.

**Theorem (Saari 1989).**

- For all positional systems $\mathbf{w}$ outside a closed set of measure zero in the space of systems, the strict dictionary is universal: for every list $(R_S)_S$ of strict linear orders, one on each $S$, there is a finite voter profile $\mathbf{n}$ with

    $$
    R_S(\mathbf{n})=R_S\quad\text{for every } S\subseteq A,\ |S|\ge 2.
    $$

- The Borda system, with $w^S=(|S|-1,|S|-2,\dots,0)$ for every $S$, has the smallest dictionary: it is contained in the dictionary of every positional system, and strictly so for any system using a non-Borda vector on some subset with at least three candidates.

**Conventions.** Pairs use the majority vector $(1,0)$, which every positional system shares up to affine change. Outcomes may contain ties.

## Depends on

- [Positional scoring rule](positional-scoring-rule.md)

## Proof depends on

- [Positional scoring rule](positional-scoring-rule.md)

## Expansion

- Represent profiles as points of a simplex and each subset tally as a linear map to an outcome space.
- Show that, generically, the combined linear map from profiles to all subset tallies is surjective onto an open cone, which yields universality.
- Decompose profile space into Borda-neutral and cyclic components and show that Borda tallies annihilate the components that generate inconsistencies.

## Sources

- Saari, D. G. (1989). [A dictionary for voting paradoxes](https://doi.org/10.1016/0022-0531(89)90037-9). Journal of Economic Theory 48, 443-475.
