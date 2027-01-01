# Ruelle's superstability estimates for continuum correlation functions

For superstable, lower regular pair potentials, the correlation functions of a classical continuum gas satisfy Ruelle's bounds $\rho(x_1,\dots,x_n)\le\xi^n$; these bounds give a theory of infinite-volume equilibrium states and, if $1-e^{-\beta\Phi}$ is integrable, continuity of the pressure as a function of the density.

Let $d\ge1$, $\beta>0$, and let $\Phi:\mathbb{R}^d\to\mathbb{R}\cup\{+\infty\}$ be measurable and even. For a finite configuration $X=(x_1,\dots,x_n)$ put $U(X)=\sum_{i<j}\Phi(x_i-x_j)$ and, for disjoint $X,Y$, $W(X;Y)=\sum_{x\in X,y\in Y}\Phi(x-y)$. Partition $\mathbb{R}^d$ into the unit cubes $\Delta_r=r+[0,1)^d$, $r\in\mathbb{Z}^d$, and let $n_r(X)$ be the number of points of $X$ in $\Delta_r$.

- *Superstability:* there are $A>0$, $B\ge0$ with $U(X)\ge\sum_r\bigl(An_r(X)^2-Bn_r(X)\bigr)$ for all finite $X$.
- *Lower regularity:* there is a decreasing $\Psi:[0,\infty)\to[0,\infty)$ with $\sum_{r\in\mathbb{Z}^d}\Psi(|r|)<\infty$ and $W(X;Y)\ge-\sum_{r,s}\Psi(|r-s|)\,n_r(X)\,n_s(Y)$ for all finite disjoint $X,Y$.

*Theorem (Ruelle 1970).* For superstable, lower regular pair potentials, the correlation functions of the system, in the classes of states and with the constants specified by the source, satisfy

$$\rho(x_1,\dots,x_n)\le\xi^n\qquad\text{for all }n\ge1\text{ and }x_1,\dots,x_n\in\mathbb{R}^d,$$

for some $\xi>0$. Using these and further inequalities, the source extends results of Dobrushin and Minlos for potentials non-integrably divergent at the origin to this class. In particular, let $z>0$ be the activity and let $p$ be the grand-canonical pressure in the thermodynamic limit of boxes whose sides all tend to infinity; this limit exists and is finite for this class. If $\int_{\mathbb{R}^d}|1-e^{-\beta\Phi(x)}|\,dx<\infty$, then $p$ is a continuous function of the density $\rho=\beta z\,\partial p/\partial z$, inside the interval on which it is defined (Theorem 0.2 of the source).

## Context

Graduate and research mathematical physics. Superstability covers Lennard-Jones type potentials and is the standard framework for infinite-volume continuum states; Ruelle also defines and studies infinite-system equilibrium states, by analogy with the work of Dobrushin and of Lanford and Ruelle for lattice gases. If $0<C(\beta):=\int_{\mathbb{R}^d}|e^{-\beta\Phi(x)}-1|\,dx<\infty$, then at sufficiently small positive activity the Kirkwood–Salsburg equations determine the infinite-volume correlation functions in the weighted space of [Kirkwood–Salsburg equations: analyticity of the correlation functions at small activity](kirkwood-salsburg-small-activity-analyticity.md).

## Depends on

- [Ruelle stability, superstability, and temperedness of pair potentials](ruelle-stability-and-temperedness.md)

## Proof depends on

- [Ruelle stability, superstability, and temperedness of pair potentials](ruelle-stability-and-temperedness.md)

## Expansion

Ruelle's superstability estimates bound the probabilities of large occupation numbers of cubes by Gaussian-type tails for a given tempered boundary condition, with constants that may depend on it, using lower regularity to control the interaction with distant particles; the correlation-function bounds follow. A good expansion copies the exact hypotheses, the class of tempered configurations and the constants from the source into separate statements for the finite-volume bounds, the infinite-volume bounds and the continuity of the pressure, and adds planned pages for point processes on $\mathbb{R}^d$, correlation functions of point processes and DLR Gibbs measures for continuum systems.

## Sources

- D. Ruelle, *Superstable interactions in classical statistical mechanics*, Communications in Mathematical Physics 18 (1970), no. 2, 127–159, doi:10.1007/bf01646091, Theorem 0.1, pp. 128–129 (the bounds on the correlation functions), and Theorem 0.2, p. 129 (existence of the pressure and its continuity in the density).
