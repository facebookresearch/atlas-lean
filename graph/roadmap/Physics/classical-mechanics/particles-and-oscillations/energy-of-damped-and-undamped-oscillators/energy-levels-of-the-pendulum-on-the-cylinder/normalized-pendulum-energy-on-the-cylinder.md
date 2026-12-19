# Normalized pendulum energy on the cylinder

For the undriven, undamped equation $\ddot\theta=-\sin\theta$, write $q=[\theta]\in\mathbb R/(2\pi\mathbb Z)$ and $v=\dot\theta\in\mathbb R$. The phase cylinder consists of the pairs $(q,v)$. With zero potential at the hanging position, the normalized energy is the function

$$
H(q,v)=\tfrac12 v^2+1-\cos\theta.
$$

An energy level $H^{-1}(E)$ is the set of phase points at which this function has value $E$.

## Depends on

- [The circle $\mathbb{R}/2\pi\mathbb{Z}$](../../../../../Analysis/harmonic-analysis/fourier-series/fourier-coefficients/convolutions-and-translates-on-the-circle/t.md)
- [Fréchet derivative at a point](../../../../../Analysis/calculus-in-normed-spaces/frechet-derivatives/derivative-at-a-point.md)

## Sources

- Gerald Teschl, [*Ordinary Differential Equations and Dynamical Systems*](https://www.mat.univie.ac.at/~gerald/ftp/book-ode/ode.pdf#page=215), AMS Graduate Studies in Mathematics 140, §6.7, pp. 203–204, (6.43)–(6.46), (6.48) and the choice of potential and angular convention after (6.48).
- Physlib gives the [physical potential $mg\ell(1-\cos\theta)$](https://github.com/leanprover-community/physlib/blob/7d983883c51c3b2519026b9fff4a1d9d6bc44ad2/Physlib/ClassicalMechanics/Pendulum/SimplePendulum/Basic.lean#L299) and proves [its invariance under an integral number of turns](https://github.com/leanprover-community/physlib/blob/7d983883c51c3b2519026b9fff4a1d9d6bc44ad2/Physlib/ClassicalMechanics/Pendulum/SimplePendulum/LiftInvariance.lean#L95) for the lifted angle.
