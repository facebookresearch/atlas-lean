# Turing machines with final states

A Turing machine with final states works on a tape indexed by the integers; at every step it writes a letter under its head and moves the head one square to the left or to the right, and it halts as soon as it is in a final state.

**Definition.** A *Turing machine with final states* is a six-tuple $M = (Q, q_0, F, \Gamma, \beta, \delta)$ of a finite set $Q$ of states, a start state $q_0 \in Q$, a set $F \subseteq Q$ of final states, a finite tape alphabet $\Gamma$, a blank letter $\beta \in \Gamma$ and a transition function

$$
\delta : (Q \setminus F) \times \Gamma \to Q \times \Gamma \times \{L, R\}.
$$

A *tape* is a map $T : \mathbb{Z} \to \Gamma$ with $T(n) = \beta$ for all but finitely many $n \in \mathbb{Z}$, and a *configuration* is a triple $(q, T, h)$ of a state $q \in Q$, a tape $T$ and a head position $h \in \mathbb{Z}$. If $q \notin F$ and $\delta(q, T(h)) = (q', \gamma', d)$, the *successor* of $(q, T, h)$ is $(q', T', h')$, where $T'(h) = \gamma'$, $T'(n) = T(n)$ for $n \ne h$, and $h' = h - 1$ if $d = L$ and $h' = h + 1$ if $d = R$; a configuration whose state is in $F$ has no successor. The *run* of $M$ on an initial tape $T_0$ starts from the configuration $(q_0, T_0, 0)$ and passes from each configuration to its successor for as long as there is one. The machine *halts* on $T_0$ if its run reaches a configuration whose state is in $F$; if $q_0 \in F$, it halts on every tape without making a step.

## Depends on

None.

## Proof depends on

None.

## Sources

- H. Cairns, "Some Halting Problems for Abelian Sandpiles Are Undecidable in Dimension Three", *SIAM Journal on Discrete Mathematics* 32(4):2636–2666, 2018, doi:[10.1137/16M1091964](https://doi.org/10.1137/16M1091964); read in arXiv:1508.00161v2: Section 3.1, p. 14 (the six-tuple, the tape indexed by $\mathbb{Z}$ and blank outside finitely many squares, the head starting on square zero, and one step of the machine); Section 3.2.1, p. 15 (the finiteness of $Q$ and $\Gamma$, used in the bit count $\lceil \log_2 \#\Gamma (1 + \#Q) \rceil$).
