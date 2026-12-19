# Gaussian energy comparison at centered-disk density one

Let $b=\sqrt3/2$ and let $A=b^{-1/2}\{(j+k/2,bk):j,k\in\mathbb Z\}$ be the covolume-one triangular lattice in the Euclidean plane. For a set $C\subseteq\mathbb R^2$ and a radius $R$, let $D_R=C\cap\overline B(0,R)$ when that intersection is finite, and let $D_R=\varnothing$ otherwise. Assume that $|D_R|/(\pi R^2)\to1$ as $R\to\infty$. In particular, for locally finite sets the count is the ordinary count in the closed disk.

For every real $\alpha>0$,

$$
\sum_{a\in A\setminus\{0\}} e^{-\pi\alpha|a|^2}
\le \liminf_{R\to\infty}\frac{1}{|D_R|}
\sum_{x\in D_R}\sum_{y\in D_R\setminus\{x\}}e^{-\pi\alpha|x-y|^2}.
$$

The sums count ordered pairs of distinct points in each disk and use extended nonnegative values. An empty disk contributes zero. No translation-uniform density or minimum separation is assumed.

## Depends on

Centered closed disks and their finite point counts, the covolume-one triangular lattice, and the Gaussian as a function of squared distance.

## Proof depends on

- [Sharp Gaussian minorants for the triangular lattice](triangular-gaussian-minorants-with-atomic-construction.md), using only the pointwise minorant, the nonnegative Fourier transform and the prescribed nonzero lattice and dual-lattice values.

The cutoff estimate for a centered disk uses positivity of the Fourier transform and the asymptotic count in growing disks. Poisson summation on the covolume-one lattice identifies the resulting bound $\widehat f(0)-f(0)$ with the nonzero-lattice Gaussian sum; it does not require equality between $f(0)$ and the Gaussian at zero.

## Sources

- OpenAI, [`OAI.AtomicTriangular.gaussian_energy_bound`](https://github.com/openai/math/blob/fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb/lean/OAI/Analysis/Triangular/Energy/Gaussian.lean#L60-L80), with [density and energy conventions](https://github.com/openai/math/blob/fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb/lean/OAI/Analysis/Triangular/Energy/Basic.lean#L12-L48) and [identification of the two descriptions of the lattice](https://github.com/openai/math/blob/fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb/lean/OAI/Analysis/Triangular/Energy/Universal.lean#L12-L22). This lemma is used in the [checked universal energy proof](https://github.com/carlostoledo1891/cert-machine/blob/9814e4c06281e34a113ce853d7d99ccce160b750/certs/openai-math-kernel.json), challenge `TriangularEnergy`, 10 October 2026.
- OpenAI, [*An atomic certificate for triangular-lattice universal optimality*](https://github.com/openai/math/blob/fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb/preprints/An-atomic-certificate-for-triangular-lattice-universal-optimality-September-26-2026/paper.pdf), preprint dated 26 September 2026, §2 and equation (5).
