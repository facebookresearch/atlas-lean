# Ambient ball growth bounds mass near an affine plane

Let $d\ge1$, let $\mu$ be a finite Borel measure on $\mathbb R^d$ supported in $\overline B(z,R)$, and suppose $H,R>0$, $\beta\in\mathbb R$, and $\mu(\overline B(x,r))\le H r^\beta$ for all $x\in\mathbb R^d$ and $r>0$. For any nonempty affine $j$-plane $L$ and $0<t\le R$,

$$
\mu\{x:\operatorname{dist}(x,L)\le t\}\le 3^j 2^\beta H R^j t^{\beta-j}.
$$

The ambient ball bound is for closed Euclidean balls, and the tube includes its boundary. The statement includes $j=0$.

## Depends on

- [Ambient closed-ball growth of a finite measure](ambient-ball-growth.md)

## Proof depends on

- [Volumetric covering bound for Euclidean balls](../../../../Analysis/banach-spaces/geometry-of-banach-spaces/metric-and-nonlinear-geometry/euclidean-ball-net.md)

## Sources

- [Affine projected net with covering radius $2t$](https://github.com/openai/math/blob/fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb/lean/OAI/Probability/MemoryPrecision/AmbientGram.lean#L174-L223)
- [The affine tube bound `ambient_tube`](https://github.com/openai/math/blob/fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb/lean/OAI/Probability/MemoryPrecision/AmbientGram.lean#L231-L270)
- [Proposition 3.2, p. 8, (12) and the projected net argument; there $j\le p-2$ and $\beta>m+p-2$](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/Memory-and-precision-in-noiseless-Gaussian-regression-September-27-2026/paper.pdf#page=8) (accompanying preprint, 27 September 2026).
