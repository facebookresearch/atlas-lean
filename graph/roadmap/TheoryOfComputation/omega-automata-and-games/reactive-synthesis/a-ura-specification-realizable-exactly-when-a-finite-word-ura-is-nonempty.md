# A specification built from a universal register automaton is realizable exactly when the automaton accepts some finite word

Let $S_1 = \{(u\#v, u\#w) : u \in \mathrm{DW}_f,\ v \in \mathrm{DW},\ \text{every datum of } u \text{ occurs infinitely often in } w\}$, where $\mathrm{DW}_f$ and $\mathrm{DW}$ are the finite and infinite data words over a finite alphabet with a separator $\#$, let $A$ be a universal register automaton over finite data words, let $S_2 = \{(u\#v, u\#w\#(a, d_0)^\omega) : u \in \mathrm{DW}_f,\ v \in \mathrm{DW},\ w \in L(A)\}$ for a fixed letter $a$ and the distinguished datum $d_0$, and let $T = \{(u, w) : u \notin \mathrm{DW}_f \# \mathrm{DW},\ w \in \mathrm{DW}\}$. The specification $S = S_1 \cup S_2 \cup T$ is realized by some [register transducer](register-transducer-synthesis-from-data-word.md) if and only if $L(A) \ne \emptyset$; if $w \in L(A)$ has $k$ data other than $d_0$, a transducer with $k + 2$ registers realizes $S$.

## Depends on

- [Register transducer synthesis from data-word specifications](register-transducer-synthesis-from-data-word.md)

## Proof depends on

- [Echoing every datum of a finite prefix infinitely often is not realizable by a register transducer](the-infinitely-often-copy-specification-is-not-realizable.md)

## Expansion

- Prove that for every $k \ge 1$ some register transducer $I$ with $k$ registers has $(u\#v, I(u\#v)) \in S_1$ for every input $u\#v$ with $u \in \mathrm{DW}_f$ having at most $k$ distinct data (Exibard, Filiot and Reynier, proof of Theorem 3.3).
- Prove that the languages of register automata are closed under injective renamings of data that fix $d_0$ (used without proof in Exibard, Filiot and Reynier, proof of Theorem 3.3, citing Kaminski and Francez).
- Prove that if $L(A) = \emptyset$, the pairs of $S$ whose input lies in $\mathrm{DW}_f\#\mathrm{DW}$ are exactly the pairs of $S_1$ (stated without proof in Exibard, Filiot and Reynier, proof of Theorem 3.3).

## Sources

- L. Exibard, E. Filiot and P.-A. Reynier, "Synthesis of Data Word Transducers", *Logical Methods in Computer Science* 17(1), 2021, paper 22, doi:10.23638/LMCS-17(1:22)2021; read as arXiv:1905.03538v5, <https://arxiv.org/abs/1905.03538v5>: Theorem 3.3 and its proof.
