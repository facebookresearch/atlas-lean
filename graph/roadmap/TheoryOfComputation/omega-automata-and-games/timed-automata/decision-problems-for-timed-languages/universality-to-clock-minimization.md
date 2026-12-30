# A timed language that needs n clocks exactly when a given automaton is not universal

Let $n \ge 2$, let $\Sigma$ be a finite alphabet containing the letter $a$, let $c \notin \Sigma$ be a new letter, and let $\mathcal{A}$ be a [timed automaton over finite timed words](timed-automata-over-finite-timed-words.md) over $\Sigma$ with at most $n$ clocks, with $L = L(\mathcal{A})$. Let $V_n$ be the timed language over $\Sigma \cup \{c\}$ that is the union of

- $L . (\mathcal{R} \times \{c\}) . (\mathcal{R} \times \Sigma)^\star$,
- the set of the finite timed words over $\Sigma \cup \{c\}$ in which $c$ occurs either not at all or at least twice, and
- $(\mathcal{R} \times \Sigma)^\star . (\mathcal{R} \times \{c\}) . A_n$, where $A_n$ is the language of the timed words over $\{a\}$ with at least $n$ pairs of occurrences of $a$ one time unit apart ([Timed words with n pairs of letters one time unit apart need n clocks](timed-words-with-n-unit-gaps-need-n-clocks.md)).

Then:

1. some timed automaton with at most $n$ clocks accepts $V_n$;
2. if $L = (\mathcal{R} \times \Sigma)^\star$, then $V_n = (\mathcal{R} \times (\Sigma \cup \{c\}))^\star$, which a deterministic timed automaton without clocks accepts;
3. if $L \ne (\mathcal{R} \times \Sigma)^\star$, then no timed automaton with at most $n - 1$ clocks accepts $V_n$.

## Depends on

- [Timed automata over finite timed words](timed-automata-over-finite-timed-words.md)
- [Timed words with n pairs of letters one time unit apart need n clocks](timed-words-with-n-unit-gaps-need-n-clocks.md)

## Proof depends on

- [Timed words with n pairs of letters one time unit apart need n clocks](timed-words-with-n-unit-gaps-need-n-clocks.md)

## Sources

- O. Finkel, "Undecidable problems about timed automata", in *Formal Modeling and Analysis of Timed Systems (FORMATS 2006)*, Lecture Notes in Computer Science 4202, pp. 187–199, Springer, 2006, doi:10.1007/11867340_14 (not read; unverified); read as arXiv:0712.1363v1, <https://arxiv.org/abs/0712.1363v1>: proof of Theorem 2 in Section 4 (the construction of $V_n$ and its three properties).
