# Small quenched crossing probabilities are rare

The following is claimed in the openai/math directional ballisticity formal development (revision 3344da59).

Let $d\ge2$, and let $\nu$ be a uniformly elliptic probability law on rows: for some $\kappa>0$, all $2d$ entries of a row are at least $\kappa$, $\nu$-almost surely. Let $P$ be the law of the environment, whose rows at the sites of $\mathbb Z^d$ are independent with law $\nu$, and $P_0$ the [annealed path law](nearest-neighbor-environment-law.md) from the origin. Let $u\in\{\pm e_1,\dots,\pm e_d\}$ be a signed coordinate vector with $\langle X_n,u\rangle\to+\infty$, $P_0$-almost surely. For an environment $\omega$ and an integer $N\ge0$, let $a_N(\omega)$ be the probability, under the quenched law of the walk from the origin in $\omega$, that some time $n$ has $\langle X_n,u\rangle\ge N$ and $\langle X_i,u\rangle\ge0$ for every $i<n$. Then for every real $D\ge0$ there is an integer $N_0\ge1$ such that

$$
P\bigl(a_N<N^{-1/2}\bigr)<N^{-D}\qquad\text{for every }N\ge N_0.
$$

## Depends on

- [IID nearest-neighbor environments and the annealed path law](nearest-neighbor-environment-law.md)

## Proof depends on

The prerequisites still to be written are listed under Expansion.

## Expansion

Give pages to the development's three ingredients of this proof, and list them under Proof depends on:

- for a second coordinate axis, different from that of $u$ (this uses $d\ge2$), and each $D\ge0$, the existence of the constants of the multiscale stage construction, with their bound on the environment probability of a stage's bad event (`operational_constants_exist`; the manuscript's §§3–7);
- along a sequence of large integers $N_k\to\infty$ with $P(a_{N_k}<N_k^{-1/2})\ge N_k^{-D}$, the existence of a stationary law of episode arrays with finite window entropy, positive mean cost and the survival and continuation properties (`OperationalConstants.bad_stationary_array_law`; §8);
- the nonexistence of such a law under uniform ellipticity and transience in the direction $u$ (`StationaryArrayLaw.impossible`; §8).

## Sources

- [Claimed proof of `OAI.DirectionalTransience.crossing_estimate`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Probability/Ballisticity/Crossings/CrossingEstimate.lean#L13-L33), for [the bad event `badCrossingEvent`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Probability/Ballisticity/Crossings/BadCrossingLaw.lean#L59-L60) and [the crossing probability `crossingQuenched` with the event `Cross`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Probability/Ballisticity/Crossings/Hit.lean#L112-L235).
- [Claimed proofs of `operational_constants_exist`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Probability/Ballisticity/Estimates/LocalRadiusOrder.lean#L86-L148), [`OperationalConstants.bad_stationary_array_law`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Probability/Ballisticity/Stationary/StationaryArrayLaw.lean#L51-L79) and [`StationaryArrayLaw.impossible`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Probability/Ballisticity/Stationary/StationaryProfile2.lean#L99-L129).
- [*Directional transience implies ballisticity*, estimate (5), p. 11](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/Directional-transience-implies-ballisticity-September-23-2026/paper.pdf#page=11), stated there as $P(a_N<N^{-\beta})<N^{-D_0}$ eventually, for one fixed $0<\beta<1$ and each fixed finite $D_0>0$, with $a_N=P_{0,\omega}(T_N<T_{-1})$ for the coordinate height $x_1$; with its claimed proof in §§3–8, pp. 13–57, concluded on [p. 57](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/Directional-transience-implies-ballisticity-September-23-2026/paper.pdf#page=57); claimed (preprint, 23 Sep 2026).
