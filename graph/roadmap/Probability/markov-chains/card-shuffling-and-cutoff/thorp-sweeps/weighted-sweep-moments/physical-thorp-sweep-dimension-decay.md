# Uniform dimension decay of the physical Thorp sweep

There is a real constant $b$ with $0<b\le 1$ such that for every integer $d\ge 1$ and every Young diagram $\mu$ of size $2^d$, the Fourier average $Q_{d,\mu}$ of one physical Thorp sweep on the tabloid Hilbert Specht space satisfies

$$
\|Q_{d,\mu}\|_{\mathrm{op}}\le D_\mu^{-b}.
$$

Here $D_\mu$ is the dimension of that space, and a sweep is the composition of $d$ independent physical pair-swap-and-rotate steps. The exponent is independent of $d$ and $\mu$; the bound includes dimension-one representations and $d=1$.

## Depends on

- [Physical Thorp pair steps and Specht Fourier averages](../physical-thorp-step-and-specht-averages.md)
- [Tabloid Specht modules and all-copy subgroups on occupied boards](../occupied-board-specht-model.md)
- [Real power of a real number](../../../../../Analysis/special-functions/elementary-transcendental-functions/real-powers/rpow.md)

## Proof depends on

The uniform dimension decay of the physical palindrome average and the identity between its operator norm and the square of the sweep norm, in the pinned solution. The palindrome estimate covers the large-$d$ spectral regimes, the finitely many smaller dimensions and the one-dimensional representations.

## Sources

- [Pinned Lean proof `uniform_sweep_dimension_decay`, with `uniform_palindrome_dimension_decay`](https://github.com/openai/math/blob/fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb/lean/OAI/Probability/CubeShuffle/UniformDecay.lean#L101-L161). This is an input to the checked [weighted-sweep result](https://github.com/openai/math/blob/fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb/lean/OAI/Probability/CubeShuffle/WeightedMoments.lean#L19-L62); see the [public check record](https://github.com/carlostoledo1891/cert-machine/blob/250a6ce116bcb511254582ec10ee91667dfb8a8c/certs/openai-math-kernel.json), entry `WeightedSweepMoments`.
