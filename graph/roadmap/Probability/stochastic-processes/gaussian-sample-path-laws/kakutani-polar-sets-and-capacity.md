# Kakutani's theorem: Brownian motion hits exactly the sets of positive capacity

Brownian motion in three or more dimensions hits a compact set with positive probability exactly when the set has positive Newtonian capacity.

**Theorem (Kakutani).** Let $d\ge3$ and let $K\subset\mathbb R^d$ be compact, with Newtonian capacity $\operatorname{Cap}(K)=\bigl(\inf_\mu\iint|x-y|^{2-d}\,\mu(dx)\mu(dy)\bigr)^{-1}$, the infimum over Borel probability measures $\mu$ on $K$ (with $\operatorname{Cap}(K)=0$ if all such energies are infinite). Let $B$ be Brownian motion in $\mathbb R^d$ started at $x\notin K$ and $\tau_K=\inf\{t>0:B_t\in K\}$. Then $\Pr_x(\tau_K<\infty)>0$ if and only if $\operatorname{Cap}(K)>0$. Moreover, there are constants $0<c\le C<\infty$ depending only on $d$ and on bounds for $\operatorname{dist}(x,K)$ and $\operatorname{diam}(K)$ such that $c\operatorname{Cap}(K)\le\Pr_x(\tau_K<\infty)\le C\operatorname{Cap}(K)$. In dimension $d=2$ the same equivalence holds with logarithmic capacity.

## Expansion

Introduce the Green function of Brownian motion and the equilibrium measure of a compact set. Show that the hitting probability from $x$ is the potential at $x$ of the equilibrium measure of $K$, whose total mass is the capacity up to a constant depending on $d$. Bound the Green kernel $c_d|x-y|^{2-d}$ for $y\in K$ above and below by means of $\operatorname{dist}(x,K)$ and $\operatorname{diam}(K)$. For the lower bound apply the second-moment method to the occupation measure of a small neighbourhood weighted by an energy-minimizing measure. Treat the planar case with the logarithmic kernel and a killed process.

## Depends on

- [Multidimensional Brownian motion](../../stochastic-calculus/construction-of-brownian-motion/construction-and-sample-paths-of-brownian-motion/multidimensional-brownian-motion.md)
- [Newtonian capacity](../../../Analysis/potential-theory/capacity-and-asymmetry/capacity.md)

## Proof depends on

- [Strong Markov property of Brownian motion](../../stochastic-calculus/markov-properties-and-paths-of-brownian-motion/strong-markov-property-and-reflection-principle/strong-markov.md)
- [Newtonian capacity](../../../Analysis/potential-theory/capacity-and-asymmetry/capacity.md)

## Sources

- S. Kakutani, Two-dimensional Brownian motion and harmonic functions, Proceedings of the Imperial Academy (Tokyo) 20 (1944), 706-714, <https://doi.org/10.3792/pia/1195572706>.
- P. Morters and Y. Peres, Brownian Motion, Cambridge University Press (2010), Chapter 8, <https://doi.org/10.1017/CBO9780511750489>.
