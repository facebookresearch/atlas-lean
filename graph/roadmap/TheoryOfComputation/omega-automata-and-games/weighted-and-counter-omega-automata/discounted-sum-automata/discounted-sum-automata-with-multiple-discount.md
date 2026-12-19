# Discounted-sum automata with multiple discount factors

A discounted-sum automaton with multiple discount factors is a nondeterministic automaton whose transitions carry a rational weight and a rational discount factor greater than one; a run's value is its sum of weights, each divided by the product of the discount factors before it, and a word's value is the infimum over its runs.

A *nondeterministic discounted-sum automaton with multiple discount factors* (NMDA), on finite or on infinite words, is a tuple $\mathcal A=(\Sigma,Q,\iota,\delta,\gamma,\rho)$ with a finite alphabet $\Sigma$, a finite state set $Q$ (either set may be empty), a possibly empty set $\iota\subseteq Q$ of initial states, a transition relation $\delta\subseteq Q\times\Sigma\times Q$, a weight function $\gamma:\delta\to\mathbb Q$ and a discount-factor function $\rho:\delta\to\mathbb Q\cap(1,\infty)$. A run, finite or infinite, is a sequence $p_0\sigma_0p_1\sigma_1\cdots$ with $p_0\in\iota$ and $(p_i,\sigma_i,p_{i+1})\in\delta$; there is no acceptance condition or requirement that a state have a successor for every letter. A run on the empty word consists of just one initial state. With transitions indexed from $0$, writing $r[i]$ for transition $i$, the value of a run $r$ is

$$
\mathcal A(r)=\sum_{0\le i<|r|}\gamma(r[i])\prod_{j=0}^{i-1}\frac{1}{\rho(r[j])},
$$

where the empty sum is $0$, the empty product is $1$, and for an infinite run the sum goes over all nonnegative integers and [converges](../summable-term.md). The value of $\mathcal A$ on a word $w$ is $\mathcal A(w)=\inf\{\mathcal A(r): r \text{ a run on } w\}$ in the extended reals, which is $+\infty$ when $w$ has no run. The NMDA is *integral* if all discount factors are integers, and *deterministic* (a DMDA) if $|\iota|=1$ and each state has at most one successor per letter. When $\rho$ is constant, equal to some rational $\lambda > 1$, it is a $\lambda$-NDA (a classical discounted-sum automaton). The requirement $\lambda>1$ also applies to an automaton with no transitions.

For NMDAs $\mathcal A,\mathcal B$ over the same alphabet, choose either all finite words or all infinite words. In the containment convention of Boker and Hefetz, $\mathcal B$ is *contained in* $\mathcal A$ if $\mathcal A(w)\le\mathcal B(w)$ for every word $w$ of the chosen kind, and *strictly contained in* $\mathcal A$ if the inequality is strict for every such word. They are *equivalent* if $\mathcal A(w)=\mathcal B(w)$ for every such word.

## Sources

- Udi Boker and Guy Hefetz, "On the Comparison of Discounted-Sum Automata with Multiple Discount Factors", in *Foundations of Software Science and Computation Structures (FoSSaCS 2023)*, Lecture Notes in Computer Science 13992, Springer, 2023, pp. 371–391, doi:[10.1007/978-3-031-30829-1_18](https://doi.org/10.1007/978-3-031-30829-1_18); numbering of arXiv:2301.04086v2 ([arXiv](https://arxiv.org/abs/2301.04086v2)): Section 2, Definition 1 (NMDAs, runs, values, integral and deterministic NMDAs, NDAs) and the comparison problems of Section 3.
