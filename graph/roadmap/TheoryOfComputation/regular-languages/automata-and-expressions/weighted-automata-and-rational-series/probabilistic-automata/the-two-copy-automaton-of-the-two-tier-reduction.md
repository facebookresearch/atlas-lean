# The two-copy automaton of the two-tier reduction

From a probabilistic automaton $\mathcal{A}$, one builds an automaton $\mathcal{B}$ over the alphabet of $\mathcal{A}$ extended by two letters $\mathtt{check}$ and $\mathtt{end}$, with two copies of the states of $\mathcal{A}$ and three further states.

**Definition.** Let $\mathcal{A}$ be a [probabilistic automaton](../probabilistic-automata-and-cut-point-languages.md) with alphabet $A$, state set $Q$, stochastic matrices $M_a$ for $a \in A$, initial state $q_0$ and accepting states $F \subseteq Q$. The automaton $\mathcal{B}$ has

- the alphabet $A \uplus \{\mathtt{check}, \mathtt{end}\}$, where $\mathtt{check}$ and $\mathtt{end}$ are two new letters;
- the states $Q \times \{L, R\} \uplus \{p_0, \bot, q_F\}$, the initial state $p_0$ and the single accepting state $q_F$;
- the following transitions, where a transition not listed leads to $\bot$ with probability $1$:
    - from $p_0$, the letter $\mathtt{check}$ leads to $(q_0, L)$ with probability $\tfrac12$ and to $(q_0, R)$ with probability $\tfrac12$, and each letter $a \in A$ and the letter $\mathtt{end}$ lead to $p_0$ with probability $1$;
    - from $(q, d)$ with $d \in \{L, R\}$, a letter $a \in A$ leads to $(q', d)$ with probability $M_a(q, q')$;
    - from $(q_0, L)$ the letter $\mathtt{check}$ leads to $q_F$, and from $(q_0, R)$ it leads to $\bot$, each with probability $1$;
    - from $(q, L)$ the letter $\mathtt{end}$ leads to $(q_0, L)$ if $q \in F$ and to $p_0$ if $q \notin F$;
    - from $(q, R)$ the letter $\mathtt{end}$ leads to $p_0$ if $q \in F$ and to $(q_0, R)$ if $q \notin F$;
    - from $q_F$ every letter leads to $q_F$, and from $\bot$ every letter leads to $\bot$, each with probability $1$.

Every transition has probability $0$, $\tfrac12$ or $1$ except those copied from $\mathcal{A}$, so $\mathcal{B}$ has transition probabilities in $\{0, \tfrac12, 1\}$ when $\mathcal{A}$ does, and rational ones when $\mathcal{A}$ has rational ones. The source's lemmas about $\mathcal{B}$ also assume that no transition of $\mathcal{A}$ enters $q_0$, which is not needed to define $\mathcal{B}$.

Two readings of the source's construction are made explicit here. The source writes $q_0$ for the targets of $\mathtt{end}$, which the computation $P_{\mathcal{B}}\bigl(p_0 \xrightarrow{\mathtt{check}\cdot(w\cdot\mathtt{end})^n} (q_0, L)\bigr) = \tfrac12 P_{\mathcal{A}}(w)^n$ in its proof reads as the states $(q_0, L)$ and $(q_0, R)$. And its displayed list of transitions gives $p_0$ only the letter $\mathtt{check}$, so that by its convention every other letter would lead from $p_0$ to $\bot$; its proof, however, computes the probability of going on to the next round, that is, of reaching $p_0$, as $1 - (p_n + q_n)$, which needs $p_0$ to stay at $p_0$ on the letters of $A$ and on $\mathtt{end}$, as stated above.

## Depends on

- [Probabilistic automata and cut-point languages](../probabilistic-automata-and-cut-point-languages.md)

## Sources

- N. Fijalkow, "Profinite techniques for probabilistic automata and the Markov Monoid algorithm", *Theoretical Computer Science* 680:1–14, 2017, doi:10.1016/j.tcs.2017.04.006; Section 5 of the version arXiv:1501.02997v4: Definition 1 of probabilistic automata in Section 2, and the construction of $\mathcal{B}$ in the proof of Theorem 7 in Section 5.1 (the alphabet, the states, the initial and final states and the list of transitions $\phi'$), and its computation of the probabilities of winning, losing and going to the next round.
