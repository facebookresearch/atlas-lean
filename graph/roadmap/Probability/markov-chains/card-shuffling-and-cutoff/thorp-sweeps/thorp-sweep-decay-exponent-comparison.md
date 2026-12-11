# Decay exponent comparison for the Thorp sweep bound

Let $D\ge 1$ and $b>0$ be real numbers, and set $P=2/b$. Then

$$
D^{-b}\le D^{-3/(4P)}.
$$

## Depends on

- [Real power of a real number](../../../../Analysis/special-functions/elementary-transcendental-functions/real-powers/rpow.md)

## Proof depends on

For a real base $D\ge1$, raising $D$ to a real exponent is nondecreasing in that exponent. The comparison here uses $P>0$ and $bP=2$: the two exponents are $-2/P$ and $-3/(4P)$, in that order. At $D=1$ both powers are $1$.

## Sources

- [`Real.rpow_le_rpow_of_exponent_le`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/SpecialFunctions/Pow/Real.lean#L617-L621), for the real-power comparison at a base at least $1$.
- [`OAI.CubeShuffle.WeightedSweep.weighted_sweep_moments`](https://github.com/openai/math/blob/fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb/lean/OAI/Probability/CubeShuffle/WeightedMoments.lean#L30-L34) chooses $P$ and records $bP=2$. Its [last comparison](https://github.com/openai/math/blob/fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb/lean/OAI/Probability/CubeShuffle/WeightedMoments.lean#L59-L62) uses these facts with $D$ equal to the Specht dimension.
