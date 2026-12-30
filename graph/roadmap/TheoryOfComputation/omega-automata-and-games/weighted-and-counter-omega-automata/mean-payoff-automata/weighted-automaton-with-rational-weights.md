# Automaton

A weighted automaton has `q+1` states, a designated initial state and `a` letters.
Each state–letter–state triple either has one rational weight or is absent; each
state–letter pair has a successor. With no letters, totality is vacuous.

For $q,a\in\mathbb N$, the states are $0,\ldots,q$ and the letters form $\Sigma=\{0,\ldots,a-1\}$, empty for $a=0$.
Write $s_I$ for the initial state and $\gamma(s,\ell,t)$ for the rational weight of a transition from $s$ to $t$
on the letter $\ell$. A missing table entry means there is no such transition. For each $s$ and $\ell$ at least one
$t$ must have an entry. The automaton is called deterministic when this $t$ is always unique.

## Sources

- K. Chatterjee, L. Doyen, H. Edelsbrunner, T. A. Henzinger and P. Rannou, *Mean-Payoff Automaton Expressions*, CONCUR 2010, LNCS 6269, pp. 269–283, doi:10.1007/978-3-642-15375-4_19 (not read; unverified). Read in the [authors’ conference copy](https://lsv.ens-paris-saclay.fr/~doyen/papers/Mean-Payoff_Automaton_Expressions.pdf) and [arXiv:1006.1492v1](https://arxiv.org/abs/1006.1492v1), §2, weighted automata (including determinism). Numbering states and letters from zero and using a partial table for the weights are the conventions here.
