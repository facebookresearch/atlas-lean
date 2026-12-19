# Triangular-lattice attainment for disk energy

Let $b=\sqrt3/2$, $A=b^{-1/2}\{(j+k/2,bk):j,k\in\mathbb Z\}$, and $A_R=A\cap\overline B(0,R)$ in the Euclidean plane. Let $g:\mathbb R\to\mathbb R$ be any function and write $g_+(t)=\max(g(t),0)$, the value used to view $g(t)$ in the extended nonnegative reals. For a nonnegative potential this does not change its values. Then

$$
\liminf_{R\to\infty}\frac1{|A_R|}\sum_{x\in A_R}\sum_{y\in A_R\setminus\{x\}}g_+(|x-y|^2)
=\sum_{a\in A\setminus\{0\}}g_+(|a|^2).
$$

The empty-disk expression is zero, the sums in each disk count ordered pairs, and the equality includes a divergent lattice series. This statement does not compare $A$ with another configuration.

## Depends on

The covolume-one triangular lattice and the ordered off-diagonal energy of its finite intersections with centered closed disks.

## Proof depends on

For a fixed finite set of nonzero lattice displacements, every point far enough inside the disk has all those neighbours inside it. For any fixed margin $M\ge0$, the fraction $|A_{R-M}|/|A_R|$ tends to one by the density count for the lattice. Taking the supremum over finite displacement sets gives the lower bound in extended nonnegative values. Each point's disk neighbour sum is bounded above by the full lattice series, giving the reverse bound.

## Sources

- OpenAI, [`OAI.TriangularUniversal.lattice_energy_eq`](https://github.com/openai/math/blob/fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb/lean/OAI/Analysis/Triangular/Energy/Mixtures.lean#L446-L463), using the [upper bound](https://github.com/openai/math/blob/fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb/lean/OAI/Analysis/Triangular/Energy/Mixtures.lean#L190-L193) and the [positive-part energy convention](https://github.com/openai/math/blob/fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb/lean/OAI/Analysis/Triangular/Energy/Basic.lean#L31-L48). This lemma is part of the [checked universal energy proof](https://github.com/carlostoledo1891/cert-machine/blob/9814e4c06281e34a113ce853d7d99ccce160b750/certs/openai-math-kernel.json), challenge `TriangularEnergy`, 10 October 2026.
- OpenAI, [*An atomic certificate for triangular-lattice universal optimality*](https://github.com/openai/math/blob/fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb/preprints/An-atomic-certificate-for-triangular-lattice-universal-optimality-September-26-2026/paper.pdf), preprint dated 26 September 2026, final paragraph of §2.4 for the nonnegative-potential argument.
