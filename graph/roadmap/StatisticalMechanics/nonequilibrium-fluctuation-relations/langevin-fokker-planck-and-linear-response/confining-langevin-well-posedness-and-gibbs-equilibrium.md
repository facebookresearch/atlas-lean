# Confining Langevin dynamics: global well-posedness and Gibbs equilibrium

Let $d\geq 1$, inverse temperature $\beta>0$, friction $\gamma>0$, mass $m>0$, and $U\in C^2(\mathbb{R}^d)$. Following Pavliotis, call $U$ *confining* when $U(x)\to+\infty$ as $|x|\to\infty$ and $e^{-\theta U}\in L^1(\mathbb{R}^d)$ for every $\theta>0$. In scalar physical units, the overdamped and underdamped equations are

$$
dX_t=-\frac1\gamma\nabla U(X_t)\,dt+\sqrt{\frac{2}{\beta\gamma}}\,dW_t
$$

and

$$
dQ_t=\frac{P_t}{m}\,dt,
\qquad
dP_t=\left(-\nabla U(Q_t)-\frac\gamma mP_t\right)dt+\sqrt{\frac{2\gamma}{\beta}}\,dW_t.
$$

The sought full result gives global, nonexplosive strong solutions under explicit locally Lipschitz Lyapunov hypotheses broad enough for confining potentials beyond globally Lipschitz gradients. It also identifies $Z^{-1}e^{-\beta U}$ as invariant for the overdamped process and the normalized phase-space density

$$
\widetilde{Z}^{-1}\exp\left(-\beta\left(U(q)+\frac{|p|^2}{2m}\right)\right)
$$

as invariant for the underdamped process. For the quadratic potential $U(q)=\frac{\kappa}{2}|q|^2$, the overdamped equation is an Ornstein–Uhlenbeck process after the same constant time rescaling. The noise strength in both equations is the Einstein fluctuation–dissipation relation. The scalar underdamped parametrization is the matrix equation of Duncan–Nüsken–Pavliotis with $V=\beta U$, $M=\beta mI$, $\Gamma=\beta\gamma I$, and their momentum variable equal to $\beta P$.

## Depends on

- [Global strong solution for the overdamped Langevin SDE](overdamped-langevin-global-strong-solution.md)
- [Global strong solution for the underdamped Langevin SDE](underdamped-langevin-global-strong-solution.md)
- [Einstein relation](../../../Physics/thermodynamics-and-heat-transfer/kinetic-theory-fluctuations-and-transport/einstein-relation.md)
- [The Gibbs density is stationary](../../../Probability/stochastic-calculus/fokker-planck-equation/fokker-planck-op-gibbs-eq-zero.md)

## Proof depends on


- [Global strong solutions of multidimensional Itô SDEs under local monotonicity and coercivity](../../../Probability/stochastic-calculus/stochastic-differential-equations/multidimensional-ito-sde-global-strong-solution-local-monotonicity.md)
- [The phase-space Gibbs flux is divergence-free](kramers-gibbs-stationary-flux.md)

## Expansion

Two separate source-backed results remain. First, give a Lyapunov nonexplosion theorem for locally Lipschitz multidimensional SDEs and verify explicit hypotheses for both confining overdamped and underdamped Langevin equations beyond the coercivity and global-Lipschitz cases. Second, give the invariant-density criterion for the degenerate Kramers–Fokker–Planck operator, with hypotheses under which the normalized stationary density is invariant under the Markov evolution. The [phase-space Gibbs flux identity](kramers-gibbs-stationary-flux.md) verifies the stationary equation; it does not establish that criterion. The criterion must not use the scalar-diffusion Fokker–Planck operator as a proof prerequisite.

## Sources

- G. A. Pavliotis, *Stochastic Processes and Applications: Diffusion Processes, the Fokker–Planck and Langevin Equations*, Texts in Applied Mathematics 60, Springer, 2014, [doi:10.1007/978-1-4939-1323-7](https://doi.org/10.1007/978-1-4939-1323-7); read in the author's November 11, 2015 manuscript at <https://www.ma.imperial.ac.uk/~pavl/PavliotisBook.pdf>: Section 3.8, p. 73, for Lyapunov-function extensions of global well-posedness, and Section 4.5, Definition 4.5 and Proposition 4.6, pp. 96–97, for confining overdamped dynamics and Gibbs equilibrium.
- A. B. Duncan, N. Nüsken and G. A. Pavliotis, *Using Perturbed Underdamped Langevin Dynamics to Efficiently Sample from Probability Distributions*, Journal of Statistical Physics 169 (2017), 1098–1131, [doi:10.1007/s10955-017-1906-8](https://doi.org/10.1007/s10955-017-1906-8); read in the authors' copy of the published article at <http://wwwf.imperial.ac.uk/~pavl/ABDNNGAP042017.pdf>: equations (4)–(5), p. 1099, and Section 2.2, Theorem 1 and item 3, pp. 1102–1103.
- H. Risken, *The Fokker–Planck Equation*, 2nd ed., Springer, 1996, Chapter 3, [doi:10.1007/978-3-642-61544-3](https://doi.org/10.1007/978-3-642-61544-3).
