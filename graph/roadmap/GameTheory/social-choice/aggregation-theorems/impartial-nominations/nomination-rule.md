# Nomination rules and their axioms

Let $N$ be a finite set of agents with $n = |N| \ge 2$. A *nomination profile* is a map $x : N \to N$ with $x_i \ne i$ for every $i$ (each agent nominates one other agent); write $N^N_-$ for the set of nomination profiles. A *nomination rule* is a function $\phi : N^N_- \to N$. The *score* of agent $i$ at $x$ is $s_i(x) = |\{j \in N : x_j = i\}|$. For $x \in N^N_-$, $i \in N$ and $y_i \in N \setminus \{i\}$, write $(y_i, x_{-i})$ for the profile that agrees with $x$ except that $i$ nominates $y_i$.

- *Impartiality:* for all $x \in N^N_-$, all $i \in N$ and all $y_i \in N \setminus \{i\}$, $\phi(x) = i$ if and only if $\phi(y_i, x_{-i}) = i$.
- *Positive unanimity:* for all $x$ and $i$, $s_i(x) = n - 1$ implies $\phi(x) = i$.
- *Negative unanimity:* for all $x$ and $i$, $s_i(x) = 0$ implies $\phi(x) \ne i$.
- *No exclusion:* for every $i \in N$ there is $x \in N^N_-$ with $\phi(x) = i$.
- *Monotonicity:* for all distinct $i, j \in N$ and all $x \in N^N_-$, if $\phi(x) = i$ then $\phi(i, x_{-j}) = i$, where $(i, x_{-j})$ is $x$ with $j$'s nomination changed to $i$.
- *Anonymous ballots:* for all $x, y \in N^N_-$, if $s_i(x) = s_i(y)$ for every $i$ then $\phi(x) = \phi(y)$.

## Depends on

None.

## Proof depends on

None; this page states definitions, which have no proof.

## Sources

- R. Holzman and H. Moulin, "Impartial Nominations for a Prize", *Econometrica* 81(1) (2013), 173–196, <https://doi.org/10.3982/ECTA10523>; published version, on R. Holzman's Technion page: <https://holzman.technion.ac.il/files/2012/09/ecta10523.pdf>. Section 1.2 (the model, impartiality, monotonicity on p. 175, no exclusion and the two unanimity axioms on pp. 175–176) and Section 3, p. 185 (anonymous ballots).
