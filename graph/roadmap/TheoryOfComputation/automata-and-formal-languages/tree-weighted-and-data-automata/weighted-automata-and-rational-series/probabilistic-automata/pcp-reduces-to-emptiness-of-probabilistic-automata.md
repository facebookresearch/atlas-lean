# The Post correspondence problem reduces to emptiness of probabilistic automata

There is an algorithm that, given an instance $(v_1, w_1), \dots, (v_k, w_k)$ of the
[Post correspondence problem](../../../../undecidable-problems/post-correspondence-problem/pcp.md)
whose words are over the alphabet $\{0, 1\}$, computes $7 \times 7$ matrices
$D_1, \dots, D_k$ with positive rational entries, each of whose rows and columns sums to $1$, and
a vector $\pi \in \mathbb{Q}^7$ with positive entries summing to $1$, such that for every finite
sequence $i_1, \dots, i_m$ of indices in $\{1, \dots, k\}$, the empty sequence ($m = 0$)
included,

$$
\pi^{T} D_{i_1} D_{i_2} \cdots D_{i_m} e_1 > \frac{1}{7}
\quad \text{if and only if} \quad
v_{i_1} v_{i_2} \cdots v_{i_m} = w_{i_1} w_{i_2} \cdots w_{i_m},
$$

where $e_1$ is the first unit vector. These are the data of a
[probabilistic automaton](../part-01/probabilistic-automata-and-cut-point-languages.md) with
seven states whose start state is drawn from the distribution $\pi$, with transition matrix $D_i$
for the letter $i$ and the first state as its only accepting state. In particular, a nonempty
sequence $i_1, \dots, i_m$ passes the test above exactly when the dominoes
$(v_{i_1}, w_{i_1}), \dots, (v_{i_m}, w_{i_m})$ form a
[solution](../../../../undecidable-problems/post-correspondence-problem/is-solution.md) of the
instance, while the empty sequence always passes it.

## Remarks

The source's claims beyond the statement above. For an instance
$(v_1, w_1), \dots, (v_k, w_k)$ over $\{0, 1\}$, Rote's technical report builds an automaton
with $15$ states, input alphabet $\{1, \dots, k\}$ and a fixed start state, all of whose
transition probabilities are binary fractions (rational numbers whose denominators are powers of
$2$), and takes the cut-point $1/4$. A word $a_1 a_2 \cdots a_m$ over $\{1, \dots, k\}$ is then
accepted with probability above $1/4$ exactly when $m \ge 1$ and the dominoes
$(v_{a_m}, w_{a_m}), \dots, (v_{a_1}, w_{a_1})$, taken in this order, form a solution
(Proposition 2, p. 19). The source is an unrefereed technical report.

## Depends on

- [Probabilistic automata and cut-point languages](../part-01/probabilistic-automata-and-cut-point-languages.md)
- [The Post correspondence problem](../../../../undecidable-problems/post-correspondence-problem/pcp.md)
- [PCP solution](../../../../undecidable-problems/post-correspondence-problem/is-solution.md)

## Proof depends on

None.

## Expansion

A good expansion adds a page stating the multiplicative law of the 6×6 matrices that encode pairs
of words in Section 2.1 of Rote's MFCS paper (its Lemma 3), a page stating the test that tells
equal pairs of words from unequal ones, and a page stating that the resulting rational-weighted
automaton becomes a probabilistic automaton with positive doubly stochastic matrices and a positive
starting distribution, with the test shifted to the cut-point $1/7$.

## Sources

- G. Rote, "Probabilistic finite automaton emptiness is undecidable for a fixed automaton", in
  *50th International Symposium on Mathematical Foundations of Computer Science (MFCS 2025)*,
  LIPIcs 345, paper 86, 2025, doi:10.4230/LIPIcs.MFCS.2025.86; read in arXiv:2412.05198v1:
  Sections 2.1 to 2.7, pp. 5–10, with Lemmas 3, 4 and 5 and equation (10), p. 10; Section 1.2,
  pp. 2–3 (where the paper credits the first reductions of the Post correspondence problem to Nasu
  and Honda and to Claus).
- G. Rote, "Probabilistic finite automaton emptiness is undecidable", technical report
  (unrefereed), arXiv:2405.03035v2, 2024, <https://arxiv.org/abs/2405.03035v2>, for the remark:
  Propositions 1 and 2, pp. 18–19, with Sections 5.1 to 5.4, pp. 16–19; Section 5, p. 15, and
  Section 5.5, p. 19 (where the report credits the construction to Nasu and Honda, as Claus
  presented it, and says that the count of states is worked out in the report).
