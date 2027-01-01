# The emptiness problem for probabilistic automata is undecidable

There is no algorithm that decides, given a [probabilistic automaton](probabilistic-automata-and-cut-point-languages.md) $\mathcal{A}$ whose transition probabilities are rational numbers, given as fractions of integers, whether some word $w$ has
$P_{\mathcal{A}}(w) > \lambda$, for any fixed cut-point $\lambda$ with $0 < \lambda < 1$; the same holds with $P_{\mathcal{A}}(w) \ge \lambda$ (Nasu and Honda). The first proofs
reduce the Post correspondence problem, and an independent proof reduces the halting problem for two-counter machines (Condon and Lipton).

## Depends on

- [Probabilistic automata and cut-point languages](probabilistic-automata-and-cut-point-languages.md)
- [Decidability by multi-stack machines](../../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [The Post correspondence problem is undecidable over the binary alphabet](../../../../undecidable-problems/post-correspondence-problem/not-tm2-decidable-pcp-bool.md)
- [The Post correspondence problem reduces to emptiness of probabilistic automata](../probabilistic-automata/pcp-reduces-to-emptiness-of-probabilistic-automata.md)
- [Gap amplification for probabilistic automata](../probabilistic-automata/gap-amplification-for-probabilistic-automata.md)
- [Decidability transfers along mapping reductions](../../../../computability/undecidable-properties-of-programs/halting-problem-and-rice-s-theorem/tm2-decidable-of-many-one-reducible.md)

## Expansion

A good expansion adds a page stating that adding a fresh initial state that is not accepting to a
probabilistic automaton whose start state is drawn from a starting distribution gives an automaton
with a single initial state that accepts each nonempty word with the same probability and the empty
word with probability $0$.

## Sources

- G. Rote, "Probabilistic finite automaton emptiness is undecidable for a fixed automaton", *50th International Symposium on Mathematical Foundations of Computer Science (MFCS 2025)*, LIPIcs 345, 2025, paper 86, doi:10.4230/LIPIcs.MFCS.2025.86; read in arXiv:2412.05198v1: Section 1.1, p. 2 (the emptiness problem, undecidable for every fixed cut-point in $(0, 1)$, with $>$ or $\ge$); Section 1.2, pp. 2–3 (where the paper credits the first proofs to Nasu and Honda and to Claus, and an independent proof to Condon and Lipton, and notes in footnote 1 that the first proof is often misattributed to Paz); Theorem 2, p. 4, and Section 5.1, p. 17 (the dichotomy of Theorem 7 for the instances of Theorem 2(a), for automata with one start state and one accepting state); Theorem 7, Section 5.1, pp. 16–17.
- G. Rote, "Probabilistic finite automaton emptiness is undecidable", technical report (unrefereed), arXiv:2405.03035v2, 2024, <https://arxiv.org/abs/2405.03035v2>: Section 2, Theorem 1 and the remark after it, p. 4 (every fixed cut-point $\lambda$ with $0 < \lambda < 1$, for automata with one deterministic start state and one accepting state); Section 1.1, p. 4 (where the report credits Theorem 1 essentially to Condon and Lipton).
- M. Nasu and N. Honda, "Mappings induced by PGSM-mappings and some recursively unsolvable problems of finite probabilistic automata", *Information and Control* 15(3), 1969, 250–273 (not read; unverified).
- A. Condon and R. J. Lipton, "On the complexity of space bounded interactive proofs", in *30th Annual Symposium on Foundations of Computer Science*, 1989, 462–467 (not read; unverified).
