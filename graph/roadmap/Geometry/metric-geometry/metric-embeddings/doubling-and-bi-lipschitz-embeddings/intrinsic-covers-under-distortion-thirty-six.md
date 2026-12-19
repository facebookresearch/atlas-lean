# Covering an image with distortion at most 36

Let $X$ and $Y$ be metric spaces, $Z$ any set and $S\subseteq X$ an intrinsically $L$-doubling subset for a nonnegative integer $L$. Let $p:Z\to X$ have image in $S$, let $f:Z\to Y$, and suppose that for some real $a>0$ and all $z,w\in Z$,

$$
a\,d_X(p(z),p(w))\le d_Y(f(z),f(w))\le 36a\,d_X(p(z),p(w)).
$$

Then $f(Z)$ is intrinsically $L^8$-doubling in $Y$. The maps need not be injective and $Z$ may be empty.

## Depends on

- [Intrinsic doubling with an open-ball cover bound](intrinsic-open-ball-doubling.md)
- [Open ball in a pseudometric space](../../../../Topology/metric-spaces/metric-open-ball.md)

## Proof depends on

- [Iteration of intrinsic open-ball covers](iteration-of-intrinsic-covers.md)

## Sources

- [`CoverTransfer.lean`, `intrinsic_doubling_of_distortion36` and `range_doubling_of_distortion36`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Geometry/DoublingHilbert/CoverTransfer.lean#L11-L64).
- [Verification configuration for the compact embedding obstruction](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/CompactBanach.json#L1-L14).
