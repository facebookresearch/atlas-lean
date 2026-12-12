# Universal energy minimum for the density-one triangular lattice

Let $b=\sqrt3/2$ and $A=b^{-1/2}\{(j+k/2,bk):j,k\in\mathbb Z\}\subset\mathbb R^2$. Suppose every intersection $C_R=C\cap\overline B(0,R)$ is finite and $|C_R|/(\pi R^2)\to1$ as $R\to\infty$. Let $g:\mathbb R\to\mathbb R$ be smooth on $(0,\infty)$ and satisfy $g(t)\geq0$ and $(-1)^k g^{(k)}(t)\geq0$ for all integers $k\geq0$ and $t>0$. Define

$$
E_g(C)=\liminf_{R\to\infty}\frac{1}{|C_R|}\sum_{x\in C_R}\sum_{y\in C_R\setminus\{x\}}g(|x-y|^2).
$$

Use extended nonnegative values, with the empty-disk expression zero and pairs ordered. Then $\sum_{a\in A\setminus\{0\}}g(|a|^2)\leq E_g(C)$ and $E_g(A)=\sum_{a\in A\setminus\{0\}}g(|a|^2)$. Divergent energies are allowed; no neutralizing background or separation assumption is included.

## Depends on

- [Complete monotonicity on positive arguments](aimgeometry-problem81/is-completely-monotone.md) for the sign condition on the squared-distance potential.

The lattice has covolume one. Density is measured in disks centered at the origin, and each disk energy counts ordered pairs of distinct points.

## Proof depends on

- [Gaussian energy comparison at centered-disk density one](triangular-gaussian-energy-comparison.md): apply it at each positive Gaussian parameter.
- [Positive shifts of completely monotone functions as power mixtures](shifted-completely-monotone-power-mixtures.md): apply it to $g(\varepsilon+t)$ before removing the shift.
- [Triangular-lattice attainment for disk energy](triangular-lattice-disk-energy-attainment.md): identify the lattice series with the lower limit of the disk averages.

## Expansion

For $0<v<1$, the power $v^t$ is the Gaussian potential with parameter $-\log(v)/\pi$. At positive squared distances, $v=0$ gives the zero potential and $v=1$ gives the constant-one potential; in the latter case a nonempty disk with $N$ points contributes $N-1$, which tends to infinity. Use Fatou's lemma for the lower limit of the nonnegative disk averages and Tonelli's theorem for the lattice sum. For shifts $\varepsilon_n=1/(n+1)$, $n=0,1,\ldots$, the full lattice series is the supremum of the shifted series, and the shifted competitor energies are bounded above by $E_g(C)$. This passage does not require the competing disk averages to converge or the lattice series to be finite.

## Sources

- OpenAI, [`OAI.AtomicTriangular.universal_energy_minimum`](https://github.com/openai/math/blob/fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb/lean/OAI/Analysis/Triangular/Energy/Universal.lean#L9-L22), with the [covolume-one lattice](https://github.com/openai/math/blob/fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb/lean/OAI/Analysis/Triangular/Basic.lean#L11-L20) and [energy definitions](https://github.com/openai/math/blob/fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb/lean/OAI/Analysis/Triangular/Energy/Definitions.lean#L11-L21). The [statement check](https://github.com/carlostoledo1891/cert-machine/blob/9814e4c06281e34a113ce853d7d99ccce160b750/certs/openai-math-kernel.json) records acceptance by the Lean and nanoda kernels on 10 October 2026 for `TriangularEnergy` at this release, with no definition holes and only the three standard axioms permitted by the [challenge configuration](https://github.com/openai/math/blob/fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb/lean/ComparatorChallenges/TriangularEnergy.json).
- OpenAI, [*An atomic certificate for triangular-lattice universal optimality*](https://github.com/openai/math/blob/fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb/preprints/An-atomic-certificate-for-triangular-lattice-universal-optimality-September-26-2026/paper.pdf), preprint dated 26 September 2026, Theorem 1.1 and §2. The manuscript uses a direct Laplace representation; the checked proof instead uses finite measures for positive shifts.
