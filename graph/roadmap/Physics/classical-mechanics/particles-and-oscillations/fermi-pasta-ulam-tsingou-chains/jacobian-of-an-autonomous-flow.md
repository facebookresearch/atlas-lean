# Jacobian of an autonomous flow along an orbit

Let $F$ be a $C^1$ vector field on an open subset of $\mathbb R^m$ with maximal flow $\Phi$. Let $x$ be in this open set and $t$ in the maximal time interval through $x$. The derivative in the initial point has determinant

$$
\det D_x\Phi_t(x)=\exp\!\left(\int_0^t \operatorname{div}F(\Phi_s(x))\,ds\right),
$$

where $\operatorname{div}F(y)=\operatorname{tr}DF(y)$ and the integral is oriented for $t<0$.

## Depends on

- [The maximal flow of a smooth autonomous vector field](maximal-autonomous-flow.md)
- [Divergence is the trace of the Jacobian](../../../../ComputerScience/machine-learning/diffusion-and-flow-generative-models/divergence-eq-trace-jacobian.md)

## Proof depends on

- [The differential of a nonlinear ODE with respect to its initial data](../../../../Analysis/ordinary-differential-equations/dependence-on-initial-data/first-variation-of-a-nonautonomous-banach-ode.md)
- [The derivative solves the variational equation](../../../../Analysis/ordinary-differential-equations/dependence-on-initial-data/has-deriv-at-fderiv-solutions-apply.md)
- [Liouville's formula for the principal matrix solution](../../../../Analysis/ordinary-differential-equations/linear-systems-and-fundamental-matrices/fundamental-matrix-liouville-det.md)

## Sources

- G. Teschl, [*Ordinary Differential Equations and Dynamical Systems*](https://www.mat.univie.ac.at/~gerald/ftp/book-ode/ode.pdf), Graduate Studies in Mathematics 140, AMS (2012); read in the author’s preliminary version: §8.2, proof of Lemma 8.8, p. 237, and §3.4, Lemma 3.11, (3.91), p. 83.
