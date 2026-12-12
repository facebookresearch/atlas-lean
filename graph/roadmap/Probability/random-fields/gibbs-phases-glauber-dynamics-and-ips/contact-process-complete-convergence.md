# Complete convergence theorem for the supercritical contact process

From any initial state, the contact process converges in law to a mixture of the empty configuration and its upper invariant measure, weighted by the survival probability.

**Theorem (complete convergence for the contact process).** Let $(\xi^A_t)_{t\ge0}$ be the contact process on $\mathbb Z^d$ with infection rate $\lambda>0$ and recovery rate $1$, started from the set $A\subseteq\mathbb Z^d$ of infected sites, and let $\bar\nu_\lambda$ be its upper invariant measure (the weak limit of the process started from $\mathbb Z^d$). Let $\tau^A=\inf\{t:\xi^A_t=\emptyset\}$ and $\alpha_A=\Pr(\tau^A=\infty)$. Then, for every $A$, the law of $\xi^A_t$ converges weakly as $t\to\infty$ to

$$\alpha_A\,\bar\nu_\lambda+(1-\alpha_A)\,\delta_\emptyset .$$

Consequently the extremal invariant measures of the contact process are $\delta_\emptyset$ and $\bar\nu_\lambda$, for every $\lambda>0$.

## Expansion

Construct the process by the Harris graphical representation and use self-duality to express finite-dimensional probabilities of the process from A through the process started from finite sets. For lambda at most the critical value, the result follows from the critical process dying out. For supercritical lambda, use the Bezuidenhout-Grimmett block construction to show that, on survival, the process eventually contains a linearly growing region coupled with the process from the whole lattice, giving convergence to the upper invariant measure.

## Depends on

- [Upper invariant measure and nontrivial critical rate of the contact process](../../markov-chains/markov-processes-from-transition-semigroups/contact-process/contact-process-upper-invariant-measure-and-critical-rate.md)

## Proof depends on

- [Self-duality of the contact process](../../markov-chains/markov-processes-from-transition-semigroups/contact-process/contact-process-self-duality.md)
- [The critical contact process dies out](../../markov-chains/markov-processes-from-transition-semigroups/contact-process/bezuidenhout-grimmett-the-critical-contact-process-dies-out.md)
- [Harris graphical construction of interacting particle systems](../../stochastic-processes/interacting-particle-systems/harris-graphical-construction-of-ips.md)

## Sources

- C. Bezuidenhout and G. Grimmett, The critical contact process dies out, Annals of Probability 18 (1990), 1462-1482, <https://doi.org/10.1214/aop/1176990627>.
- T. M. Liggett, Stochastic Interacting Systems: Contact, Voter and Exclusion Processes, Springer (1999), Part I, <https://doi.org/10.1007/978-3-662-03990-8>.
