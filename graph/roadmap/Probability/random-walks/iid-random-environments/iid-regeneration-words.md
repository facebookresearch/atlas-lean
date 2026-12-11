# I.i.d. regeneration words under the no-drop law

The following is claimed in the openai/math directional ballisticity formal development (revision 3344da59).

Let $\nu$ be a probability law on rows, and let $P_0$ be the [annealed path law](nearest-neighbor-environment-law.md) from the origin. Let $\ell\in\mathbb R^d$ be any vector with $\langle X_n,\ell\rangle\to+\infty$, $P_0$-almost surely. No ellipticity is assumed. Use the no-drop event $D_\ell$, the no-drop law $P^+_\ell$, the renewal shift $\theta$ and the regeneration words $W_n$ of [Directional regeneration words](directional-regeneration-words.md). Then:

1. $P_0(D_\ell)>0$, and $P^+_\ell$ is a probability measure.
2. $P^+_\ell$-almost surely, $X_0=0$ and, for every $n\ge0$, the path $\theta^nX$ lies in $D_\ell$, follows $W_n$, and has first true record $|W_n|$. In particular every $W_n$ is nonempty.
3. Under $P^+_\ell$ the words $W_0,W_1,W_2,\dots$ are mutually independent, and each $W_n$ has the law of $W_0$.
4. For every $u\in\mathbb R^d$: if $\langle X_n,u\rangle\to+\infty$ $P^+_\ell$-almost surely, then $\langle X_n,u\rangle\to+\infty$ $P_0$-almost surely.
5. For every $v\in\mathbb R^d$: if $X_n/n\to v$ $P^+_\ell$-almost surely, then $X_n/n\to v$ $P_0$-almost surely. Convergence in $\mathbb R^d$ is coordinatewise.

## Depends on

- [IID nearest-neighbor environments and the annealed path law](nearest-neighbor-environment-law.md)
- [Directional regeneration words](directional-regeneration-words.md)

## Proof depends on

The prerequisites still to be written are listed under Expansion.

## Expansion

Give pages to the development's ingredients of this proof, and list them under Proof depends on:

- $P_0$-almost surely, true records occur at arbitrarily late times (`annealed_trueRecords_unbounded`), so a first true record exists (`annealed_firstTrueRecord_exists`);
- the factorization at a word $w$ whose departure sites $x_j(w)$, $0\le j<|w|$, all have height strictly below $\langle x(w),\ell\rangle$: for every measurable set $A\subseteq D_\ell$ of paths, the $P_0$-probability that $X$ follows $w$ and $(X_{|w|+j}-X_{|w|})_{j\ge0}\in A$ equals $P_0(X\text{ follows }w)\,P_0(A)$ (`annealed_record_suffix`);
- the renewal shift $\theta$ preserves $P^+_\ell$ (`renewSuffix_preserves_conditioned`), and under $P^+_\ell$ the first word $W_0$ is independent of $\theta X$ (`firstWord_indep_renewSuffix`); iterating gives parts 2 and 3 (`conditioned_all_firstWords`).

## Sources

- [Claimed proof of `OAI.DirectionalTransience.noDrop_positive_of_directionallyTransient`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Probability/Ballisticity/Estimates/StayUntil.lean#L297-L322) with [`conditionedLaw_probability`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Probability/Ballisticity/Estimates/StrictRecord.lean#L164-L170) (part 1); [claimed proof of `conditioned_regenerationSupport`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Probability/Ballisticity/Renewal/Regeneration.lean#L35-L40), for the set [`RegenerationSupport`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Probability/Ballisticity/Renewal/Regeneration.lean#L12-L14) (part 2).
- [Claimed proofs of `regenerationWords_independent` and `regenerationWords_identDistrib`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Probability/Ballisticity/Renewal/RegenerationWords.lean#L27-L40) (part 3).
- [Claimed proof of `conditioned_to_annealed_transience`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Probability/Ballisticity/Walk/FixedQuenchedKernel.lean#L92-L148) (part 4); [claimed proof of `conditioned_to_annealed_velocity`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Probability/Ballisticity/Renewal/DurationMoment.lean#L155-L204) (part 5).
- [*Directional transience implies ballisticity*, Lemma 2.1, p. 6](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/Directional-transience-implies-ballisticity-September-23-2026/paper.pdf#page=6): "We have $p_h>0$. Under $P_0(\,\cdot\mid D_h)$, include time zero as a true boundary. The relative finite path words between consecutive true boundaries are iid. The raw path has a finite first positive-time true record, after which its translated suffix has this conditioned law." Claimed (preprint, 23 Sep 2026).
