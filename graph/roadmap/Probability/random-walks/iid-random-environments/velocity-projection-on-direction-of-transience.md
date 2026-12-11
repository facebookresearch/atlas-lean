# Positive projection of the velocity on the direction of transience

The following is claimed in the openai/math directional ballisticity formal development (revision 3344da59).

Let $\nu$ be a uniformly elliptic probability law on rows: for some $\kappa>0$, all $2d$ entries of a row are at least $\kappa$, $\nu$-almost surely. Let $P_0$ be the [annealed path law](nearest-neighbor-environment-law.md) from the origin, and let $\ell\in\mathbb R^d$ satisfy $\langle\ell,\ell\rangle=1$ and $\langle X_n,\ell\rangle\to+\infty$, $P_0$-almost surely. Use the no-drop law $P^+_\ell$ with expectation $E^+_\ell$ and the first regeneration word $W_0$, with displacement $x(W_0)$, of [Directional regeneration words](directional-regeneration-words.md). Let $u\in\{\pm e_1,\dots,\pm e_d\}$ be a signed coordinate vector with $E^+_\ell\langle x(W_0),u\rangle>0$, and let $v\in\mathbb R^d$ satisfy $\langle v,u\rangle>0$ and $X_n/n\to v$ coordinatewise, $P_0$-almost surely. Then

$$
\langle v,\ell\rangle>0.
$$

## Depends on

- [IID nearest-neighbor environments and the annealed path law](nearest-neighbor-environment-law.md)
- [Directional regeneration words](directional-regeneration-words.md)

## Proof depends on

- [I.i.d. regeneration words under the no-drop law](iid-regeneration-words.md)
- [Integrable height gain and radius of a regeneration word](regeneration-word-height-and-radius.md)
- [Strong law of large numbers from the ergodic theorem](../../../Dynamics/ergodic-theory/birkhoff-ergodic-theorem/tendsto-average-coordinates-ae.md)

## Sources

- [Claimed proof of `OAI.DirectionalTransience.velocity_positive_original_direction`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Probability/Ballisticity/Renewal/VelocityWords.lean#L112-L150), with [the strong law of the heights at the regeneration times, `conditioned_word_height_strong_law`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Probability/Ballisticity/Renewal/VelocityWords.lean#L99-L110).
- [*Directional transience implies ballisticity*, proof of Proposition 2.5, p. 12](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/Directional-transience-implies-ballisticity-September-23-2026/paper.pdf#page=12), which obtains the positive projection on the original direction from the limiting ray of Corollary 2.3 instead: "Finally the velocity is a positive multiple of the ray in Corollary 2.3, which has positive projection on the original $\ell$"; claimed (preprint, 23 Sep 2026).
