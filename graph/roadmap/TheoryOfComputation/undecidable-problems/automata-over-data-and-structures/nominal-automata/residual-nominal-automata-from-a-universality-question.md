# Two residual nominal automata that are equivalent exactly when a given one is universal

Let $\mathcal A=(\Sigma,Q,I,F,\delta)$ be a nondeterministic [nominal automaton](nominal-automata-and-residual-nominal-automata.md) with $\Sigma\ne\emptyset$. Let $\overline Q=\{\overline q:q\in Q\}$ be a copy of $Q$ with $\pi\overline q=\overline{\pi q}$, and let $\diamond$ be a letter fixed by all permutations. Over the alphabet $\Sigma'=\Sigma\uplus\overline Q\uplus\{\diamond\}$ define two nominal automata, with new states $s$ and $\top$ fixed by all permutations:

- $\mathcal A_1$ has the states $Q\uplus\{s\}$, the initial states $I\cup\{s\}$, the final states $F$, and the transitions of $\delta$ together with $(s,\diamond,s)$ and $(s,\overline q,q)$ for all $q\in Q$;
- $\mathcal A_2$ has the states $Q\uplus\{s,\top\}$, the initial states $\{s,\top\}$, the final states $F\cup\{\top\}$, and the transitions of $\mathcal A_1$ together with $(\top,a,\top)$ for all $a\in\Sigma$.

Then:

1. $\mathcal A_1$ and $\mathcal A_2$ are residual, and they are non-guessing if $\mathcal A$ is;
2. $\mathcal L(\mathcal A_1)=\mathcal L(\mathcal A_2)$ if and only if $\mathcal L(\mathcal A)=\Sigma^*$.

## Depends on

- [Nominal automata and residual nominal automata](nominal-automata-and-residual-nominal-automata.md)

## Expansion

Compare the automata with those of the cited construction, which uses two new letters for each state. The proof uses only the definitions.

## Sources

- J. Moerman and M. Sammartino, "Residuality and learning for nondeterministic nominal automata", *Logical Methods in Computer Science* 18(1), paper 29, 2022, doi:10.46298/lmcs-18(1:29)2022; in the numbering of arXiv:1910.11666v7, Construction 5.2 and the proof of Proposition 5.3 (not read; unverified), for the idea of adding letters that lead to each state.
- The automata above and both assertions are derived here.
