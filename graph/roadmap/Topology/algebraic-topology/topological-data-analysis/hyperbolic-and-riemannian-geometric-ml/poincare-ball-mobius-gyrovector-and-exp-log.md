# Poincaré ball Möbius gyrovector operations and exponential/logarithmic maps

On the $n$-dimensional Poincaré ball $\mathbb{B}_c^n = \{x \in \mathbb{R}^n : c\|x\|_2^2 < 1\}$, Möbius addition $\oplus_c$ yields closed-form Riemannian exponential, logarithmic, and parallel-transport maps.

Fix $n \ge 1$ and curvature parameter $c > 0$. The Poincaré ball $\mathbb{B}_c^n = \{x \in \mathbb{R}^n : c\|x\|_2^2 < 1\}$ carries the conformal Riemannian metric $g_x^c = (\lambda_x^c)^2 g^E$ with conformal factor $\lambda_x^c = \frac{2}{1 - c\|x\|_2^2} > 0$ (for $c = 1$, this is the [Poincaré ball model](../../../../Geometry/metric-geometry/hyperbolic-geometry/hyperbolic-space/poincare-ball-model/poincare-ball.md) with [hyperbolic distance](../../../../Geometry/metric-geometry/hyperbolic-geometry/hyperbolic-space/poincare-ball-model/cosh-dist-2.md)).

1. *Möbius addition:* For $x, y \in \mathbb{B}_c^n$,

$$x \oplus_c y = \frac{(1 + 2c\langle x, y\rangle + c\|y\|_2^2)\,x + (1 - c\|x\|_2^2)\,y}{1 + 2c\langle x, y\rangle + c^2\|x\|_2^2\|y\|_2^2} \in \mathbb{B}_c^n.$$

2. *Exponential and logarithmic maps:* For $x \in \mathbb{B}_c^n$ and $v \in T_x \mathbb{B}_c^n \cong \mathbb{R}^n$, set $\exp_x^c(0) = x$ and for $v \ne 0$,

$$\exp_x^c(v) = x \oplus_c \left(\tanh\!\left(\frac{\sqrt{c}\,\lambda_x^c\,\|v\|_2}{2}\right) \frac{v}{\sqrt{c}\,\|v\|_2}\right).$$

Its inverse $\log_x^c \colon \mathbb{B}_c^n \to T_x \mathbb{B}_c^n$ satisfies $\log_x^c(x) = 0$ and for $y \ne x$,

$$\log_x^c(y) = \frac{2}{\sqrt{c}\,\lambda_x^c}\,\operatorname{artanh}\!\bigl(\sqrt{c}\,\|(-x) \oplus_c y\|_2\bigr)\, \frac{(-x) \oplus_c y}{\|(-x) \oplus_c y\|_2}.$$

3. *Distance and parallel transport:* The induced geodesic distance is $d_c(x, y) = \frac{2}{\sqrt{c}}\operatorname{artanh}(\sqrt{c}\|(-x) \oplus_c y\|_2)$, and parallel transport from $0$ to $x$ is the conformal rescaling $\mathrm{PT}_{0 \to x}^c(v) = (\lambda_0^c / \lambda_x^c)\, v = (1 - c\|x\|_2^2)\, v$.

## Depends on

- [The Poincaré ball model](../../../../Geometry/metric-geometry/hyperbolic-geometry/hyperbolic-space/poincare-ball-model/poincare-ball.md)
- [Distance in the Poincaré ball](../../../../Geometry/metric-geometry/hyperbolic-geometry/hyperbolic-space/poincare-ball-model/cosh-dist-2.md)

## Proof depends on

- [The Poincaré ball model](../../../../Geometry/metric-geometry/hyperbolic-geometry/hyperbolic-space/poincare-ball-model/poincare-ball.md)
- [Distance in the Poincaré ball](../../../../Geometry/metric-geometry/hyperbolic-geometry/hyperbolic-space/poincare-ball-model/cosh-dist-2.md)

## Sources

- O.-E. Ganea, G. Bécigneul, and T. Hofmann, [Hyperbolic neural networks](https://proceedings.neurips.cc/paper/2018/hash/dbab2adc8f9d078009ee3fa810bea142-Abstract.html), *Advances in Neural Information Processing Systems (NeurIPS 2018)* 31 (2018), 5345–5355, §2.2–§2.3, Equations (4) and (6), Lemma 2, and Theorem 4.
