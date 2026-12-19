# Directional regeneration words

The following definitions are those of the openai/math directional ballisticity formal development (revision 3344da59), for paths from the origin and a probability law on rows; the development defines the no-drop event from any reference site and the no-drop law for any measure on rows.

Fix a vector $\ell\in\mathbb R^d$ and call $\langle x,\ell\rangle$ the height of a site $x\in\mathbb Z^d$. A path is a sequence $X=(X_n)_{n\ge0}$ in $\mathbb Z^d$. A word is a finite sequence $w=(w_1,\dots,w_m)$ of the $2d$ signed coordinate steps $\pm e_1,\dots,\pm e_d$. Its length is $|w|=m$, its partial sums are $x_j(w)=w_1+\dots+w_j$ for $0\le j\le m$, so that $x_0(w)=0$, and its displacement is $x(w)=x_m(w)$. A path follows $w$ when $X_j=x_j(w)$ for $0\le j\le|w|$; in particular it starts at the origin.

- **No-drop event and no-drop law.** $D_\ell$ is the set of paths with $\langle X_n,\ell\rangle\ge0$ for every $n\ge0$. With $P_0$ the [annealed path law](nearest-neighbor-environment-law.md) from the origin, for a probability law $\nu$ on rows, the no-drop law is, for every measurable set $B$ of paths,

    $$
    P^+_\ell(B)=\frac{P_0(B\cap D_\ell)}{P_0(D_\ell)},
    $$

    the annealed law conditioned on $D_\ell$. With $1/0=\infty$ and $\infty\cdot0=0$, it is the zero measure when $P_0(D_\ell)=0$. Write $E^+_\ell$ for its expectation.
- **Records.** A time $n\ge0$ is a strict record of $X$ if $\langle X_j,\ell\rangle<\langle X_n,\ell\rangle$ for every $j<n$; thus $n=0$ is one. It is a true record if moreover $\langle X_{n+i},\ell\rangle\ge\langle X_n,\ell\rangle$ for every $i\ge0$. The first true record of $X$ is the least true record $n\ge1$.
- **First word.** If $X\in D_\ell$ and $X$ follows a word $w$ whose length $|w|$ is the first true record of $X$, then $W(X)=w$. Such a word is unique and nonempty. Otherwise $W(X)$ is the empty word.
- **Regeneration words and times.** The renewal shift is $\theta X=(X_{|W(X)|+j}-X_{|W(X)|})_{j\ge0}$. The regeneration words are $W_n(X)=W(\theta^nX)$ and the regeneration times are $T_n(X)=\sum_{i<n}|W_i(X)|$, for $n\ge0$.
- **Word statistics.** For a word $w$: its length $|w|$; its height gain $\langle x(w),\ell\rangle$; its signed coordinate gains $\langle x(w),u\rangle$ for $u\in\{\pm e_1,\dots,\pm e_d\}$; and its radius $R(w)=\max_{0\le j\le|w|}\|x_j(w)\|$, the largest Euclidean norm of a partial sum, endpoint included.

Words form a countable set, and every set of words is measurable.

## Depends on

- [IID nearest-neighbor environments and the annealed path law](nearest-neighbor-environment-law.md)

## Sources

- [Pinned source definitions: the no-drop event `NoDrop`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Probability/Ballisticity/Estimates/WordDepartures.lean#L340-L341), [the no-drop law `conditionedLaw`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Probability/Ballisticity/Estimates/StrictRecord.lean#L160-L162), [strict, true and first true records](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Probability/Ballisticity/Estimates/StrictRecord.lean#L12-L19) with [`FutureNoDrop`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Probability/Ballisticity/Estimates/WordDepartures.lean#L392-L393), and [the path of a word and the paths that follow it](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Probability/Ballisticity/Estimates/WordDepartures.lean#L84-L93).
- [Pinned source definitions: the first-word event `FirstWordEvent` and the first word `firstWord`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Probability/Ballisticity/Estimates/FirstWordEvent.lean#L166-L223), [the renewal shift `renewSuffix`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Probability/Ballisticity/Estimates/FirstWordEvent.lean#L317-L318), [the regeneration words `regenerationWords`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Probability/Ballisticity/Renewal/RegenerationWords.lean#L20-L21) and [the regeneration times `regenerationTimes`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Probability/Ballisticity/Renewal/RegenerationWords.lean#L47-L48).
- [Pinned source definitions: the height gain `wordHeightGain`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Probability/Ballisticity/Geometry/WordHeightGain.lean#L208-L209), [the signed coordinate gain `wordCoordinate`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Probability/Ballisticity/Geometry/WordCoordinate.lean#L394-L395) with [`signedCoordinate`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Probability/Ballisticity/Geometry/SignedCoordinate.lean#L95-L96), and [the radius `wordRadius`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Probability/Ballisticity/Geometry/LatticeVector.lean#L144-L172).
- [*Directional transience implies ballisticity*, §2.1, pp. 5–6](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/Directional-transience-implies-ballisticity-September-23-2026/paper.pdf#page=5), which defines strict and true records, the no-drop event and the words between true records for the height $h(x)=(\ell/\|\ell\|_\infty)\cdot x$; preprint, 23 Sep 2026.
