# Mean-square sublinearity of the normalized corrector

Let $a(x,\omega)=A(\tau_x\omega)$ for a measurable ergodic measure-preserving $\mathbb R^d$-action on a probability space. Assume that $A$ is symmetric, stochastically continuous at zero and has deterministic bounds $|A\xi|\le\Lambda|\xi|$ and $\xi^\top A\xi\ge\lambda|\xi|^2$ almost surely for all $\xi\in\mathbb R^d$, with $0<\lambda\le\Lambda<\infty$. Let $\Phi_i$ be the $L^2$ potential field satisfying $\mathbb E[A(e_i+\Phi_i)\cdot V]=0$ for every $V$ in the $L^2$ closure of horizontal gradients, where $e_i$ is the $i$th coordinate vector.

For the primitive $\phi_i$ of $\Phi_i(\tau_x\omega)$ with zero unit-ball average, almost surely

$$
\lim_{R\to\infty}\frac{1}{R}\left(\frac{1}{|B_R|}\int_{B_R}|\phi_i(x)|^2\,dx\right)^{1/2}=0,
$$

where $B_R$ is the ball of radius $R$ about zero and $|B_R|$ is its Lebesgue volume.

## Depends on

- [The corrector with zero unit-ball average](unit-ball-normalized-corrector.md)
- [Open ball in a pseudometric space](../../../../Topology/metric-spaces/metric-open-ball.md)

## Proof depends on

- [Weak spatial limit of a rescaled stationary field](weak-ergodic-limit-of-spatial-rescalings.md)
- [Poincaré–Wirtinger inequality on bounded connected C¹ domains](../../../../Analysis/function-spaces/sobolev-spaces-and-variational-foundations/poincare-wirtinger-inequality-on-domains.md)
- [Rellich–Kondrachov compactness theorem on bounded C¹ domains](../../../../Analysis/function-spaces/sobolev-spaces-and-variational-foundations/rellich-kondrachov-compactness-on-domains.md)

## Sources

- B. Fehrman, [*Stochastic homogenization*](https://www.math.lsu.edu/~fehrman/Stochastic_homogenization_2020.pdf), Oxford lecture notes, Spring 2020, §3.4, Proposition 3.7 and (3.20)–(3.23), pp. 31–32.
