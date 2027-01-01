# Morris-Peres evolving-set bound via the isoperimetric profile

The evolving-set process gives mixing bounds for finite chains in terms of the isoperimetric profile, sharpening conductance bounds for chains with small sets of low conductance.

**Theorem (Morris–Peres).** Let $P$ be an irreducible Markov kernel on a finite set $S$ with $|S|\ge2$, stationary law $\pi$ and $P(x,x)\ge\tfrac12$ for all $x$. For $A\subseteq S$ with $\pi(A)>0$ let $\Phi_A=\pi(A)^{-1}\sum_{x\in A,\,y\notin A}\pi(x)P(x,y)$ and define the isoperimetric profile $\Phi(r)=\inf\{\Phi_A:0<\pi(A)\le r\}$ for $r\in[\pi_*,\tfrac12]$, extended by $\Phi(r)=\Phi(\tfrac12)$ for $r>\tfrac12$, where $\pi_*=\min_x\pi(x)\le\tfrac12$. If $\varepsilon\in(0,1)$, $x,y\in S$ and

$$n\ge1+\int_{4\min(\pi(x),\pi(y))}^{4/\varepsilon}\frac{4\,du}{u\,\Phi(u)^2},$$

then $\bigl|P^n(x,y)/\pi(y)-1\bigr|\le\varepsilon$.

## Expansion

Define the evolving-set process, a set-valued Markov chain whose stationary mass is a martingale, and its Doob transform conditioned on growth. Express P^n(x, y) / pi(y) through the evolving-set process started from {x} for the chain and from {y} for its time reversal. Prove the contraction lemma for evolving sets: the expected square root of the stationary mass of the complement-adjusted set decreases by a factor governed by the conductance of the current set, which yields the integral of 1/(u Phi(u)^2) without reversibility. Combine a forward and a reversed bound to get the two-point estimate.

## Depends on

- [Lovász–Simonovits s-conductance mixing bound](../../markov-chains/foster-lyapunov-criteria/quantitative-mcmc-and-couplings/harris-ergodicity-and-conductance/lovasz-simonovits-conductance-mixing-bound.md)

## Proof depends on

- [Martingale almost-sure convergence theorem](../../martingales/martingale-convergence-theorems/exists-ae-tendsto-of-pos-part-bdd-2.md)
- [Total variation distance of functions on a finite set](../../markov-chains/mixing-times-and-card-shuffling/mixing-times-of-markov-chains/tv-dist.md)

## Sources

- B. Morris and Y. Peres, Evolving sets, mixing and heat kernel bounds, Probability Theory and Related Fields 133 (2005), 245-266, Theorem 1, <https://doi.org/10.1007/s00440-005-0434-7>.
