# Finite mean duration of a coordinate regeneration word

The following is claimed in the openai/math directional ballisticity formal development (revision 3344da59).

Let $d\ge2$, and let $\nu$ be a uniformly elliptic probability law on rows: for some $\kappa>0$, all $2d$ entries of a row are at least $\kappa$, $\nu$-almost surely. Let $P_0$ be the [annealed path law](nearest-neighbor-environment-law.md) from the origin, and let $u\in\{\pm e_1,\dots,\pm e_d\}$ be a signed coordinate vector with $\langle X_n,u\rangle\to+\infty$, $P_0$-almost surely. Take the no-drop law $P^+_u$ and the first regeneration word $W_0$ of [Directional regeneration words](directional-regeneration-words.md) for the direction $\ell=u$. Then the length $|W_0|$ is $P^+_u$-integrable:

$$
E^+_u|W_0|<\infty.
$$

## Depends on

- [IID nearest-neighbor environments and the annealed path law](nearest-neighbor-environment-law.md)
- [Directional regeneration words](directional-regeneration-words.md)

## Proof depends on

- [Small quenched crossing probabilities are rare](small-quenched-crossing-probabilities-are-rare.md)
- [I.i.d. regeneration words under the no-drop law](iid-regeneration-words.md)

The prerequisites still to be written are listed under Expansion.

## Expansion

Give pages to the development's ingredients of this proof, and list them under Proof depends on. A sequence $(a_N)_{N\ge0}$ of nonnegative reals decays rapidly when $\sum_{N\ge0}(N+1)^ma_N<\infty$ for every integer $m\ge0$ (`RapidDecay`); a sequence given only for $N\ge1$ is summed from $N=1$. "Reaching height $N$ before dropping" means that some time $n$ has $\langle X_n,u\rangle\ge N$ and $\langle X_i,u\rangle\ge0$ for every $i<n$.

- The crossing estimate makes the sequence $P(a_N<N^{-1/2})$, $N\ge1$, decay rapidly, for the environment law $P$ and the quenched crossing probabilities $a_N$ of [Small quenched crossing probabilities are rare](small-quenched-crossing-probabilities-are-rare.md) (`bad_crossing_rapidDecay`).
- Confinement before exit from a height strip: there are $C>0$ and $0<\varepsilon\le1$ such that, for every $N$, the $P_0$-probability that some time $n$ has $0\le\langle X_j,u\rangle\le N$ for all $j\le n$ and a signed coordinate of $X_n$ above $C(N+1)^2$ is at most $2d(1-\varepsilon)^N$ (`spatial_confinement`).
- From these two: there is an integer $A>0$ such that the $P_0$-probability that $0\le\langle X_j,u\rangle<N+1$ for all $j\le A(N+1)^{2d+1}$ decays rapidly (`stripTime_rapidDecay`); and the $P_0$-probability of reaching height $N$ before dropping but not height $N+1$ before dropping decays rapidly (`crossingGap_rapidDecay`), hence so does the $P_0$-probability of reaching height $N$ before dropping and then going below height $0$ at some time (`crossing_failure_rapidDecay`).
- For integers $B\ge1$ and $k\ge0$, the $P_0$-probability of reaching height $(k+1)B$ for the first time at a time $n$ with no true record among the times $1,\dots,n$ is at most $(1-P_0(D_u))^k$ plus $k$ times the $P_0$-probability of reaching height $B$ before dropping and then going below height $0$ (`noTruePastHeight_grid_bound`). With the previous item, the $P_0$-probability of reaching height $(N+1)^2$ for the first time at a time $n$ with no true record among the times $1,\dots,n$ decays rapidly (`noTruePastSquare_rapidDecay`).
- Hence, with the $A$ above, $P^+_u(|W_0|>A(N+1)^{4d+2})$ decays rapidly (`duration_polynomial_rapidDecay`), and such a tail makes a natural-valued variable integrable (`natural_integrable_of_polynomial_rapid_tail`).

## Sources

- [Claimed proof of `OAI.DirectionalTransience.conditioned_wordDuration_integrable`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Probability/Ballisticity/Renewal/DurationMoment.lean#L13-L22); [claimed proof of `duration_polynomial_rapidDecay`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Probability/Ballisticity/Renewal/DurationTail.lean#L47-L76).
- [*Directional transience implies ballisticity*, Proposition 2.5, p. 11](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/Directional-transience-implies-ballisticity-September-23-2026/paper.pdf#page=11): "If (5) holds, then $\mathbb E\tau_{\rm s}<\infty$, and the walk has an almost-sure deterministic velocity with strictly positive projection on the original direction $\ell$", with its claimed proof on pp. 11–12, for the coordinate height $x_1$ after Corollary 2.3; claimed (preprint, 23 Sep 2026).
