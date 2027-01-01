# Nested data class memory automaton

A **nested data set** of level $l \ge 1$ is a forest $\langle D, \mathrm{pred} \rangle$ with infinitely many rooted trees, where
$\mathrm{pred}$ maps each non-root node to its parent. Roots have level $1$, a child of a node of level $i$ has level
$i + 1$, every node has level at most $l$, and every node of level below $l$ has infinitely many children.

A **nested data class memory automaton** (NDCMA) of level $l$ over a finite alphabet $\Sigma$ is a tuple
$\langle Q, \Sigma, \delta, q_0, F_L, F_G \rangle$ with a finite set $Q$ of states, an initial state $q_0$, sets
$F_G \subseteq F_L \subseteq Q$ of globally and locally accepting states, and, for $1 \le i \le l$, maps

$$
\delta_i \colon Q \times \Sigma \times Q_\bot^{\,i} \to \mathcal{P}(Q), \qquad Q_\bot = Q \cup \{\bot\} .
$$

It reads words over $\Sigma \times D$. A configuration is a pair $(q, f)$ of a state and a **class memory function**
$f \colon D \to Q_\bot$ with $f(d) = \bot$ for all but finitely many $d$. The initial configuration is $(q_0, f_0)$ with
$f_0 = \bot$ everywhere. On reading $(a, d)$ with $d$ of level $i$, the automaton can move from $(q, f)$ to $(q', f')$ if

$$
q' \in \delta_i\bigl(q, a, (f(\mathrm{pred}^{i-1}(d)), \dots, f(\mathrm{pred}(d)), f(d))\bigr)
$$

and $f'$ is obtained from $f$ by giving $d$ and all its ancestors the value $q$, the state before the move.

A run is **accepting** if it ends in a configuration $(q, f)$ with $q \in F_G$ and $f(d) \in F_L \cup \{\bot\}$ for every
$d \in D$. The automaton is **weak** if $F_L = Q$. It accepts a data word if it has an accepting run on it.

## Expansion

A good expansion first checks the definition against Definitions 6 and 7 of the source, in particular which of the
two states, before or after the move, is stored. It then links the page of class memory automata on data words
without nesting, the case $l = 1$.

## Depends on

- [Register automata on data words](register-automata-on-data-words.md), for data words

## Sources

- C. Cotton-Barratt, A. S. Murawski and C.-H. L. Ong, "Weak and Nested Class Memory Automata", in *Language and
  Automata Theory and Applications (LATA 2015)*, Lecture Notes in Computer Science 8977, pp. 188–199, 2015,
  doi:[10.1007/978-3-319-15579-1_14](https://doi.org/10.1007/978-3-319-15579-1_14), Definitions 6 and 7 (not read;
  unverified).
