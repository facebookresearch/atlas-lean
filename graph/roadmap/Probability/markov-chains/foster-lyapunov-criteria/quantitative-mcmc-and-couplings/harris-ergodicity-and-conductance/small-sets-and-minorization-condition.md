# Small sets and minorization conditions

A measurable subset $C$ of the state space of a Markov kernel $P$ is a small set if an iterate $P^m$ uniformly dominates a fixed nontrivial measure on $C$, providing the local regeneration overlap needed for quantitative coupling and Harris ergodicity.

Let $(\mathcal{X}, \mathcal{B})$ be a measurable space with countably generated $\sigma$-algebra $\mathcal{B}$, and let $P : \mathcal{X} \times \mathcal{B} \to [0, 1]$ be a Markov transition kernel. A measurable set $C \in \mathcal{B}$ is called a **small set** (or $\nu_m$-small set) if there exist an integer $m \ge 1$, a constant $\varepsilon > 0$, and a probability measure $\nu$ on $(\mathcal{X}, \mathcal{B})$ such that

$$
P^m(x, A) \ge \varepsilon \, \nu(A) \qquad \text{for all } x \in C \text{ and all } A \in \mathcal{B}.
$$

When $C = \mathcal{X}$, this inequality is the **Doeblin minorization condition** (uniform minorization). More generally, $C \in \mathcal{B}$ is a **petite set** if there exist a probability distribution $a = (a_n)_{n \ge 1}$ on $\mathbb{N}_{\ge 1}$, a constant $\varepsilon > 0$, and a probability measure $\nu$ such that the sampled kernel $K_a(x, A) = \sum_{n=1}^\infty a_n P^n(x, A)$ satisfies $K_a(x, A) \ge \varepsilon \, \nu(A)$ for all $x \in C$ and $A \in \mathcal{B}$. The minorization parameter $\varepsilon$ necessarily satisfies $0 < \varepsilon \le 1$ because $P^m(x, \mathcal{X}) = \nu(\mathcal{X}) = 1$.

## Depends on

- [Markov chain construction theorem](../../../construction-of-markov-chains/markov-chain-construction.md)
- [Doeblin's argument](../../../mixing-times-and-card-shuffling/convergence-theorem-for-finite-markov-chains/tv-dist-pow-le-of-minorization.md)

## Proof depends on

- [Markov chain construction theorem](../../../construction-of-markov-chains/markov-chain-construction.md)
- [Doeblin's argument](../../../mixing-times-and-card-shuffling/convergence-theorem-for-finite-markov-chains/tv-dist-pow-le-of-minorization.md)

## Sources

- S. P. Meyn and R. L. Tweedie, *Markov Chains and Stochastic Stability*, 2nd ed., Cambridge University Press (2009), Chapter 5, §5.2 and §5.5, [DOI:10.1017/CBO9780511626630](https://doi.org/10.1017/CBO9780511626630).
- G. O. Roberts and J. S. Rosenthal, *General state space Markov chains and MCMC algorithms*, Probability Surveys 1 (2004), 20–71, §3, [DOI:10.1214/154957804100000024](https://doi.org/10.1214/154957804100000024).
