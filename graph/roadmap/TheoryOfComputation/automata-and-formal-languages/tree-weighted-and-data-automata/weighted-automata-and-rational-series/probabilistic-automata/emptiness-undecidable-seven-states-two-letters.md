# Probabilistic automaton emptiness is undecidable for seven states, two letters or fixed matrices

Emptiness of probabilistic automata with a single accepting state is undecidable already for $7$ states, and for $2$ input letters, and stays
undecidable when the transition matrices are fixed and only the starting distribution is part of the input.

A [probabilistic automaton](../part-01/probabilistic-automata-and-cut-point-languages.md) with $d$ states is given by stochastic $d \times d$ transition
matrices $M_1, \dots, M_k$ (nonnegative entries, each row summing to $1$) with rational entries, one per input letter, a starting distribution
$\pi$ with rational entries and a $0$-$1$ vector $\eta$ marking the accepting states; all numbers are given as fractions of integers. For a
cutpoint $\lambda$, *emptiness* asks whether some sequence $i_1, \dots, i_m$ with $m \ge 0$ and $1 \le i_j \le k$ (the empty product being the
identity matrix) satisfies

$$
\pi^{T} M_{i_1} M_{i_2} \cdots M_{i_m} \eta > \lambda .
$$

A matrix is *positive* if all its entries are positive, and *doubly stochastic* if both its rows and its columns sum to $1$. A *single
accepting state* means that $\eta$ has exactly one entry $1$.

**Theorem (Rote).** Emptiness is undecidable for automata with a single accepting state in each of the following cases.

1. The input is $4$ positive doubly stochastic $7 \times 7$ matrices and a starting distribution, with cutpoint $1/7$ and the
   first state as the accepting state.
2. There are $6$ positive doubly stochastic $7 \times 7$ matrices and an accepting state, fixed once and for all, such that emptiness with
   cutpoint $1/7$ is undecidable when the only input is the starting distribution $\pi$.
3. The input is $2$ positive $18 \times 18$ matrices and a starting distribution, with cutpoint $1/18$ and the first state as
   the accepting state.
4. There are $2$ positive $28 \times 28$ matrices and an accepting state, fixed once and for all, such that emptiness with cutpoint $1/28$
   is undecidable when the only input is the starting distribution $\pi$.

All four statements hold also with the weak inequality $\ge \lambda$. In cases 2 and 4 a single probabilistic automaton, up to its starting
distribution, has an undecidable emptiness problem. This sharpens the classical undecidability of
[emptiness for probabilistic automata](../part-01/emptiness-problem-for-probabilistic-automata.md). The proofs encode a Post correspondence problem
with few word pairs by matrices whose product crosses the cutpoint exactly when the instance has a solution: a five-pair instance for cases 1
and 3, and an instance in which only one word varies for cases 2 and 4, where the varying pair is merged into the starting distribution;
cases 3 and 4 then reduce the number of letters to two.

## Depends on

- [Probabilistic automata and cut-point languages](../part-01/probabilistic-automata-and-cut-point-languages.md)
- [Decidability by multi-stack machines](../../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [The Post correspondence problem is undecidable for five pairs with a forced start and end](../../../../undecidable-problems/post-correspondence-problem/pcp-five-pairs-with-forced-start-and-end.md)
- [The Post correspondence problem is undecidable for Claus instances of size 7](../../../../undecidable-problems/post-correspondence-problem/pcp-is-undecidable-for-claus-instances-of-size-7.md)

## Sources

- G. Rote, "Probabilistic finite automaton emptiness is undecidable for a fixed automaton", in *50th International Symposium on Mathematical
  Foundations of Computer Science (MFCS 2025)*, LIPIcs 345, paper 86, 2025, doi:10.4230/LIPIcs.MFCS.2025.86, read in the publisher copy at
  <https://drops.dagstuhl.de/storage/00lipics/lipics-vol345-mfcs2025/LIPIcs.MFCS.2025.86/LIPIcs.MFCS.2025.86.pdf>: Theorem 1 in Section 1.2
  with Table 1, the formal problem definition in Section 1.1, Sections 2.8–2.10 (the five-pair instances of Neary and the seven-pair
  instances with one variable word, after Matiyasevich and Sénizergues and Halava, Harju and Hirvensalo, merged into the starting
  distribution), and Sections 3.1–3.4 (reduction to two matrices), in the numbering of that version.
