# Saari's dictionary of voting paradoxes

For generic choices of positional rules on all subsets of candidates, every assignment of rankings to the subsets is produced by some profile; the Borda count on every subset admits the fewest such inconsistencies.

**Setting.** Let $A$ be finite with $m=|A|\ge 3$. For each $S\subseteq A$ with $|S|\ge 2$ choose a positional score vector $w^S\in\mathbb{R}^{|S|}$ (nonincreasing and nonconstant) and call $\mathbf{w}=(w^S)_S$ a positional system. A profile of strict rankings of $A$ induces rankings of each $S$; tallying them with $w^S$ gives a complete weak order $R_S(\mathbf{n})$ on $S$. The dictionary of $\mathbf{w}$ is the set of all lists $(R_S(\mathbf{n}))_{S}$ over profiles $\mathbf{n}$.

**Theorem (Saari 1989).**

- For all positional systems $\mathbf{w}$ outside a closed set of measure zero in the space of systems, the strict dictionary is universal: for every list $(R_S)_S$ of strict linear orders, one on each $S$, there is a finite voter profile $\mathbf{n}$ with

    $$
    R_S(\mathbf{n})=R_S\quad\text{for every } S\subseteq A,\ |S|\ge 2.
    $$

- The Borda system, with $w^S=(|S|-1,|S|-2,\dots,0)$ for every $S$, has the smallest dictionary: every list of weak rankings, ties included, that some profile produces under it is produced by some profile under every positional system, and for a system using on some subset a vector that is not a positive affine transform of the Borda vector, the subset having at least three candidates, the inclusion is strict, also when only lists of strict rankings are compared.

**Conventions.** Pairs use the majority vector $(1,0)$, which every positional system shares up to affine change. Outcomes may contain ties. The inclusion holds for lists with ties as well; the generic universality in the first assertion is asserted for strict rankings only.

## Depends on

- [Positional scoring rule](positional-scoring-rule.md)

## Proof depends on

- [Positional scoring rule](positional-scoring-rule.md)

## Expansion

- Represent profiles as points of a simplex and each subset tally as a linear map to an outcome space.
- Show that, generically, the combined linear map from profiles to all centered subset tallies covers a neighbourhood of zero as the profile varies near the uniform one, which yields every strict list, first for rational and then for integer profiles. Normalized profiles form a bounded set, so they cannot cover an unbounded cone.
- Decompose profile space into Borda-neutral and cyclic components and show that Borda tallies annihilate the components that generate inconsistencies.
- For the inclusion, let $\mu_{ab}$ be the number of voters of a profile who rank $a$ above $b$ minus the number who rank $b$ above $a$. For each pair $a,b$ form a signed profile: for every ordering of the other candidates and one block, add a ballot in which the block is $ab$ and subtract the one in which it is $ba$. On a subset without $a$ or without $b$ this has no effect. On a subset $S$ with both, the block takes every position equally often and the other candidates get nothing. The gaps between neighbouring weights add up to the first minus the last weight, so $a$ gets a score $c_S>0$ and $b$ gets $-c_S$, where $c_S$ depends only on $S$ and $w^S$. Multiply the signed profile of each pair by $\mu_{ab}$ and add over all pairs. On $S$ the candidate $a$ gets the score $c_S\sum_{b\in S\setminus\{a\}}\mu_{ab}$, and these sums order $S$ as the Borda count of the original profile does, ties included. Copies of the uniform profile change no ranking; add enough of them to make every number of voters nonnegative.
- For strictness, let $w^S$ have two unequal gaps between neighbouring ranks. Start from a uniform profile. In a ballot that ranks the candidates outside $S$ last and has two members $a,b$ of $S$ next to each other at the first gap, replace $ba$ by $ab$; in one that has them at the second gap, replace $ab$ by $ba$. Then all pairs stay tied but $S$ is not tied, which is impossible under the Borda system. For strict lists, take a large multiple of such a change that puts a candidate $c$ below all others in $S$, and add a small generic profile in which $c$ beats every other member of $S$ pairwise. Then $c$ is last in $S$ but wins all its pairs in $S$. The Borda count cannot do this: up to a common constant its scores on $S$ are half the sums $\sum_b\mu_{ab}$, which add up to zero over $S$, and the sum of $c$ is positive.

## Sources

- Saari, D. G. (1989). [A dictionary for voting paradoxes](https://doi.org/10.1016/0022-0531(89)90037-9). Journal of Economic Theory 48, 443-475.
