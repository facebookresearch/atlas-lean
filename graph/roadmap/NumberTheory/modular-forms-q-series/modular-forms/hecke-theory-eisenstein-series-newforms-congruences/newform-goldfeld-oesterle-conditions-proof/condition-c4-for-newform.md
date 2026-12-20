# Goldfeld's condition (C4) for $L(f, s) L(f \otimes \lambda, s)$

Let $f$ be a normalized newform of weight $2$ and level $N$, let $\lambda$ be the completely multiplicative
function with $\lambda(p) = -1$ for every prime $p$, let $\Psi(s) = L(f, s) L(f \otimes \lambda, s)$, $M = N/(4\pi^2)$ and
$\gamma(s) = M^s \Gamma(s)^2$. Then $\Psi$ extends holomorphically to a neighbourhood of the half-plane
$\operatorname{Re} s \ge 1$, has a simple zero at $s = 1$, and $\gamma \Psi$ is of rapid decay at infinity in the vertical
strips of that half-plane: condition (C4) of Oesterlé's form of Goldfeld's criterion.

By the definition of the [symmetric square](symmetric-square-of-weight-two-newform.md),

$$\Psi(s) = L(\mathrm{Sym}^2 f, 2s) \prod_{p \nmid N} (1 - p^{1 - 2s}) = \frac{L(\mathrm{Sym}^2 f, 2s)}{\zeta(2s - 1)} \prod_{p \mid N} (1 - p^{1 - 2s})^{-1}$$

for $\operatorname{Re} s$ large, and the right side continues $\Psi$. On a neighbourhood of $\operatorname{Re} s \ge 1$,
$L(\mathrm{Sym}^2 f, 2s)$ is holomorphic, $1/\zeta(2s - 1)$ is holomorphic, as $\zeta$ has no zero on $\operatorname{Re} w \ge 1$ and a simple
pole at $w = 1$, and the finite product is holomorphic and nonzero. So $\Psi$ is holomorphic there and its
order at $s = 1$ is that of $1/\zeta(2s - 1)$, which is $1$, as $L(\mathrm{Sym}^2 f, 2) \ne 0$. For the decay, the proof uses one more
step: for every $\sigma_1 \ge 2$ there are constants $C \ge 0$ and $0 \le c < \pi/2$ such that $L(\mathrm{Sym}^2 f, w)$ is bounded by
$C e^{c |\operatorname{Im} w|}$ on $2 \le \operatorname{Re} w \le \sigma_1$, $|\operatorname{Im} w| \ge 2$. No source cited here states this bound.
With it, in the vertical strips of
$\operatorname{Re} s \ge 1$, $L(\mathrm{Sym}^2 f, 2s)$ is bounded by $C e^{2c |\operatorname{Im} s|}$ with $c < \pi/2$, and $1/\zeta(2s - 1)$, away from $s = 1$,
and the finite product grow at most polynomially, while $\Gamma(s)^2$ decays like $|\operatorname{Im} s|^{2 \operatorname{Re} s - 1} e^{-\pi |\operatorname{Im} s|}$; as
$2c < \pi$, $\gamma \Psi$ is of rapid decay there. The polynomial growth of $1/\zeta$ on $\operatorname{Re} w \ge 1$, away
from $w = 1$, comes from bounds for $\zeta$ and $\zeta'$ in strips next to $\operatorname{Re} w = 1$.

## Depends on

- [Oesterlé's form of Goldfeld's class number criterion](../../../../quadratic-forms-sums-of-squares/binary-quaternary-forms/class-number-bounds/goldfeld-oesterle-class-number-criterion.md), for the condition (C4)

## Proof depends on

- [Symmetric square of a weight-two newform](symmetric-square-of-weight-two-newform.md), for the continuation of $L(\mathrm{Sym}^2 f, w)$ to $\operatorname{Re} w \ge 2$ and $L(\mathrm{Sym}^2 f, 2) \ne 0$

## Sources

- Joseph Oesterlé, *Nombres de classes des corps quadratiques imaginaires*, Séminaire Bourbaki, vol. 1983/84, exposé 631, Astérisque 121–122 (1985), 309–323, condition (C4) of §3, §2.3 and §4.1, Proposition 2, [https://www.numdam.org/item/SB_1983-1984__26__309_0/](https://www.numdam.org/item/SB_1983-1984__26__309_0/).
