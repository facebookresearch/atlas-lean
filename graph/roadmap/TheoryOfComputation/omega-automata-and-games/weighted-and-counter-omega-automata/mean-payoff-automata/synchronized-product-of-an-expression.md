# Synchronized product and vector set of a mean-payoff automaton expression

The automata of a mean-payoff automaton expression read a word in lockstep in their synchronized product, whose cycles carry vectors of mean weights, and the vector set of the expression collects the vectors of values that its automata assign to words.

Let $E$ be a [mean-payoff automaton expression](mean-payoff-automaton-expression.md) over $\Sigma$ with automata $A_1, \dots, A_n$, where $A_i$ has state set $Q_i$, initial state $q_I^i$ and weights $\gamma_i$.

- The *synchronized product* $A_E$ has state set $Q_1 \times \dots \times Q_n$ and initial state $(q_I^1, \dots, q_I^n)$. For each letter $\sigma$ it has a transition from $(q_1, \dots, q_n)$ to $(q_1', \dots, q_n')$ exactly when each $A_i$ has a transition from $q_i$ to $q_i'$ on $\sigma$, and this transition carries the weight vector $(\gamma_1(q_1, \sigma, q_1'), \dots, \gamma_n(q_n, \sigma, q_n')) \in \mathbb Q^n$.
- A *cycle* of $A_E$ is a nonempty path of transitions that ends in its first state; it is *simple* when its states, apart from the final return to the first state, are pairwise distinct. The *vector value* of a cycle is the mean of the weight vectors of its transitions. For a set $C$ of states of $A_E$, the finite set $S_C \subseteq \mathbb Q^n$ collects the vector values of those simple cycles whose states all lie in $C$, and $S_E$ is $S_C$ for the set $C$ of all states.
- The *vector set* of $E$ is $V_E = \{(L_{A_1}(w), \dots, L_{A_n}(w)) : w \in \Sigma^\omega\} \subseteq \mathbb R^n$, where each $L_{A_i}$ is the [language](quantitative-language-of-a-mean-payoff-automaton.md) of $A_i$ in its mode.
- Order $\mathbb R^n$ coordinatewise, so that the meet of two points is their coordinatewise minimum. For a finite nonempty set $P \subseteq \mathbb R^n$, $f_{\min}(P)$ is the meet of the points of $P$, the point whose $i$-th coordinate is the least $i$-th coordinate of a point of $P$, for $1 \le i \le n$. For $X \subseteq \mathbb R^n$, $F_{\min}(X)$ is the [inf-closure](../../../../Order/lattices-boolean-algebras/complete-lattices-and-infinite-joins/sets-closed-under-joins-and-meets/inf-closure-of-a-subset.md) of $X$, the set of the points $f_{\min}(P)$ for the finite nonempty sets $P \subseteq X$.

A *lasso word* is a word $u v^\omega$ with $u \in \Sigma^*$ and $v$ a nonempty finite word.

## Depends on

- [Mean-payoff automaton expression](mean-payoff-automaton-expression.md)
- [Automaton](weighted-automaton-with-rational-weights.md)
- [Language](quantitative-language-of-a-mean-payoff-automaton.md)
- [Inf-closure of a subset](../../../../Order/lattices-boolean-algebras/complete-lattices-and-infinite-joins/sets-closed-under-joins-and-meets/inf-closure-of-a-subset.md)

## Sources

- K. Chatterjee, L. Doyen, H. Edelsbrunner, T. A. Henzinger and P. Rannou, *Mean-payoff automaton expressions*, in *CONCUR 2010 – Concurrency Theory*, Lecture Notes in Computer Science 6269, pp. 269–283, 2010, doi:10.1007/978-3-642-15375-4_19 (not read; unverified), read as arXiv:1006.1492v1, whose page numbers are used: lasso words (§2, p. 4); the vector set, the synchronized product, the vector values of simple cycles and the set $S_E$ (§3, p. 6); $f_{\min}$ and $F_{\min}$ (§3, p. 7); the sets $S_C$ (§3, p. 8). The source defines $S_C$ for the strongly connected components $C$ of $A_E$; defining it for every set of states is the convention here. <https://arxiv.org/abs/1006.1492v1>
