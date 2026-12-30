# Synchronizing words of a one-counter automaton built from two others

Let $M_1$ and $M_2$ be [real-time deterministic one-counter automata](real-time-deterministic-one-counter-automaton.md) over the same alphabet $\Sigma$, with disjoint state sets $Q_1,Q_2$, initial states $p_1,p_2$ and sets of final states $F_1,F_2$. Let $a,b\notin\Sigma$ be two letters and let $M_S$ be the deterministic one-counter automaton over $\Sigma\cup\{a,b\}$ with states $Q_1\cup Q_2\cup\{f_1,f_2,s\}$, where $f_1,f_2,s$ are new, and the following steps on a configuration with counter value $c$:

- in $q\in Q_i$, a letter of $\Sigma$ acts as in $M_i$; the letter $a$ leads to $(p_i,0)$ if $c=0$ and to $(f_i,c)$ if $c>0$; the letter $b$ leads to $(s,c)$ if $q\in F_i$ and to $(f_i,c+1)$ if $q\notin F_i$;
- in $f_i$ with $c=0$, the letter $a$ leads to $(p_i,0)$ and every other letter to $(f_i,1)$; with $c>0$, every letter leads to $(f_i,c)$;
- in $s$, every letter leads to $(s,\max(c-1,0))$.

Call a word $w$ synchronizing for $M_S$ if its runs from the configurations $(q,0)$, for all states $q$ of $M_S$, end in configurations $(\hat q,c_q)$ with one common state $\hat q$. The following are equivalent:

1. some word is synchronizing for $M_S$;
2. some word is synchronizing for $M_S$ with $c_q=0$ for all $q$;
3. $L(M_1)\cap L(M_2)\ne\emptyset$.

## Depends on

- [Real-time deterministic one-counter automaton](real-time-deterministic-one-counter-automaton.md)
- [Synchronizing automata and reset words](synchronizing-automata-and-reset-words.md), for the notion without a counter

## Expansion

Compare the automaton with the one in the cited proof. The proof follows the runs from the definitions.

## Sources

- H. Fernau, P. Wolf and T. Yamakami, "Synchronizing deterministic push-down automata can be really hard", *Information and Computation* 295, 2023, article 105089, doi:[10.1016/j.ic.2023.105089](https://doi.org/10.1016/j.ic.2023.105089); in the numbering of arXiv:2005.01381v3, Definition 1 and the proof of Theorem 5 (not read; unverified), for the construction.
- The equivalence for the automaton described above is derived here.
