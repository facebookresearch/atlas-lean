# The critical contact process dies out

Fix an integer $d \ge 1$. In the contact process on $\mathbb{Z}^d$ with infection rate $\lambda > 0$, an infected site recovers at rate $1$, and a healthy site becomes infected at rate $\lambda$ times the number of its infected nearest neighbours. Each infected site attempts to infect each of its $2d$ nearest neighbours at rate $\lambda$ (total attempt rate $2d\lambda$); an attempt changes the target's state only if it is healthy. Write $\xi^A_t \subseteq \mathbb{Z}^d$ for the set of infected sites at time $t$ when exactly the sites of $A \subseteq \mathbb{Z}^d$ are infected at time $0$, and $P_\lambda$ for the law of the process. The process $\xi^A$ *survives* if $\xi^A_t \ne \emptyset$ for all $t \ge 0$, and *dies out* otherwise. Survival from a single infected site is monotone in $\lambda$: if it has positive probability for some $\lambda$, then it does for every larger $\lambda$. The critical infection rate is

$$
\lambda_c = \lambda_c(d) = \inf\bigl\{\lambda > 0 : P_\lambda\bigl(\xi^{\{0\}} \text{ survives}\bigr) > 0\bigr\},
$$

and $0 < \lambda_c < \infty$. The upper invariant measure $\bar\nu_\lambda$ is the weak limit, as $t \to \infty$, of the law of $\xi^{\mathbb{Z}^d}_t$, the process started from all sites infected; self-duality gives $\lambda_c = \lambda_c'$, where $\lambda_c' = \inf\{\lambda > 0 : \bar\nu_\lambda \ne \delta_\emptyset\}$ and $\delta_\emptyset$ is the point mass on the empty set.

Then the process started from one infected site dies out almost surely at the critical rate:

$$
P_{\lambda_c}\bigl(\xi^{\{0\}} \text{ survives}\bigr) = 0,
$$

and hence $\bar\nu_{\lambda_c} = \delta_\emptyset$. This is the theorem of Bezuidenhout and Grimmett (1990), their Theorem (1); Steif and Warfheimer (2008) restate it as their Theorem 1.1.

## Depends on

- [Upper invariant measure and nontrivial critical rate of the contact process](contact-process-upper-invariant-measure-and-critical-rate.md)

## Proof depends on

- [Survival of the contact process in a slab at a smaller infection rate](contact-process-survival-in-a-slab-at-a-smaller-infection-rate.md)
- [Upper invariant measure and nontrivial critical rate of the contact process](contact-process-upper-invariant-measure-and-critical-rate.md)
- [Self-duality of the contact process](contact-process-self-duality.md)
- [Harris graphical construction of interacting particle systems](../../../stochastic-processes/interacting-particle-systems/harris-graphical-construction-of-ips.md)
- [Poisson process](../../../point-processes/poisson-processes/is-poisson-process.md)

## Related statements

- [Critical extinction for the contact process in an evolving background](critical-extinction-in-an-evolving-background.md) concerns a different mathematical process and critical parameter $p_c$, rather than $\lambda_c$.

## Sources

- C. Bezuidenhout and G. Grimmett, [*The Critical Contact Process Dies Out*](https://doi.org/10.1214/aop/1176990627), *Annals of Probability* 18(4) (1990), 1462–1482 (original result and proof): §1, pp. 1463–1464 (attempts at occupied sites, monotonicity in $\lambda$, the bounds that give $0 < \lambda_c < \infty$, and the remark that the upper invariant measure is nontrivial if and only if the process started from a single infected site survives with positive probability); §2, p. 1465 (the rates and survival) and p. 1466 (the definition of $\lambda_c$ and Theorem (1), $P_{\lambda_c}(\xi^0 \text{ survives}) = 0$ for $d \ge 1$, which they deduce from their statement (3)).
- J. E. Steif and M. Warfheimer, [*The critical contact process in a randomly evolving environment dies out*](https://alea.impa.br/articles/v4/04-16.pdf), *ALEA* 4 (2008), 337–357, §1, Theorem 1.1, p. 338 (ordinary lattice conventions, $\lambda_c$, $\lambda_c'$, the identity $\lambda_c = \lambda_c'$ by self-duality, and restatement).
- G. Grimmett, *Probability on Graphs: Random Processes on Graphs and Lattices*, 2nd edition, IMS Textbooks 8, Cambridge University Press (2018), author's copy dated January 2018, <https://www.statslab.cam.ac.uk/~grg/books/pgs.html>: §6.3, Proposition 6.5 and Theorem 6.6, pp. 136–137 of that copy (the density of infected sites under $\bar\nu_\lambda$ equals the survival probability from one site, and the only invariant measure is $\delta_\emptyset$ exactly when $\lambda \le \lambda_c$, crediting Bezuidenhout and Grimmett).
