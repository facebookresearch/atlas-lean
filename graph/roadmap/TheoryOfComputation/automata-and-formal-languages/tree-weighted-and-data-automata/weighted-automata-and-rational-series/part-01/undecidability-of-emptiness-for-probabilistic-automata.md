# The emptiness problem for probabilistic automata is undecidable

There is no algorithm that decides, given a [probabilistic automaton](probabilistic-automata-and-cut-point-languages.md) $\mathcal{A}$ whose transition probabilities are rational numbers, given as fractions of integers, whether some word $w$ has
$P_{\mathcal{A}}(w) > \lambda$, for any fixed cut-point $\lambda$ with $0 < \lambda < 1$; the same holds with $P_{\mathcal{A}}(w) \ge \lambda$ (Nasu and Honda; Paz). The first proofs
reduce the Post correspondence problem, and an independent proof reduces the halting problem for two-counter machines (Condon and Lipton).

## Depends on

- [Probabilistic automata and cut-point languages](probabilistic-automata-and-cut-point-languages.md)
- [Decidability by multi-stack machines](../../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [The Post correspondence problem is undecidable over the binary alphabet](../../../../undecidable-problems/post-correspondence-problem/not-tm2-decidable-pcp-bool.md)
- [The Post correspondence problem reduces to emptiness of probabilistic automata](../probabilistic-automata/pcp-reduces-to-emptiness-of-probabilistic-automata.md)
- [Gap amplification for probabilistic automata](../probabilistic-automata/gap-amplification-for-probabilistic-automata.md)
- [Decidability transfers along mapping reductions](../../../../computability/undecidable-properties-of-programs/halting-problem-and-rice-s-theorem/tm2-decidable-of-many-one-reducible.md)

## Proof sketch

Start from an instance of the Post correspondence problem over two letters. The reduction page
computes seven-state data $D_1, \dots, D_k$ and $\pi$ for which a nonempty index sequence passes
the test $> 1/7$ exactly when its dominoes form a solution, while the empty sequence always
passes. Add a fresh start state $q_0$ that is not accepting: on the letter $i$ it moves to old
state $t$ with probability $(\pi^{T} D_i)_t$, and the seven old states keep the rows of $D_i$.
This gives a probabilistic automaton $\mathcal{A}$ with a single initial state, the first old
state as its only accepting state and rational transition probabilities, for which
$P_{\mathcal{A}}(i_1 \cdots i_m) = \pi^{T} D_{i_1} \cdots D_{i_m} e_1$ when $m \ge 1$ and
$P_{\mathcal{A}}(\varepsilon) = 0$, so $L_{\mathcal{A}}(1/7)$ is nonempty exactly when the instance
has a solution. For the fixed cut-point $\lambda$, choose a rational $\lambda_B$ with
$0 < \lambda_B < \lambda$ and apply gap amplification to $\mathcal{A}$ with $\lambda_A = 1/7$.
If the instance has no solution, the resulting automaton $\mathcal{B}$ accepts every word with
probability at most $\lambda_B < \lambda$; otherwise $\mathcal{B}$ has value $1$ and so accepts some
word with probability above $\lambda$. The map from instances to $\mathcal{B}$ is computable, so
deciding whether some word has $P_{\mathcal{B}}(w) > \lambda$, or whether some word has
$P_{\mathcal{B}}(w) \ge \lambda$, would decide the Post correspondence problem over two letters.

## Sources

- G. Rote, "Probabilistic finite automaton emptiness is undecidable for a fixed automaton", *50th International Symposium on Mathematical Foundations of Computer Science (MFCS 2025)*, LIPIcs 345, 2025, paper 86, doi:10.4230/LIPIcs.MFCS.2025.86: Section 1.1 (the emptiness problem, undecidable for every fixed cut-point in $(0, 1)$, with $>$ or $\ge$), Section 1.2 (the history of the proofs, crediting Nasu and Honda, Claus, and Condon and Lipton, with the footnote on the attribution to Paz) and Section 1.4; read in arXiv:2412.05198v1, where Theorem 7 in Section 5.1, pp. 16–17, gives the gap amplification.
- G. Rote, "Probabilistic finite automaton emptiness is undecidable", technical report (unrefereed), arXiv:2405.03035v2, 2024, <https://arxiv.org/abs/2405.03035v2>: Section 2, Theorem 1 and the remark after it, p. 4 (every fixed cut-point $\lambda$ with $0 < \lambda < 1$, for automata with one deterministic start state and one accepting state, and with a strong separation between acceptance and rejection), and Section 5, pp. 15–19 (the proof via the Post correspondence problem, Propositions 1 and 2).
