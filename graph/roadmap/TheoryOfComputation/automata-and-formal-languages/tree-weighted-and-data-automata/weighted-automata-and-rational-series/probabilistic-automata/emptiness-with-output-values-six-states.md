# Probabilistic automaton emptiness with output values is undecidable for six states

When the accepting states are replaced by output values in $[0, 1]$, emptiness of probabilistic automata is undecidable for every rational
cutpoint already for $6$ states, and stays undecidable when the transition matrices and the starting distribution are fixed and only the output values
are part of the input.

A [probabilistic automaton](../part-01/probabilistic-automata-and-cut-point-languages.md) *with output values* and $d$ states is given by stochastic
$d \times d$ transition matrices $M_1, \dots, M_k$ (nonnegative entries, each row summing to $1$) with rational entries, one per input letter, a
starting distribution $\pi$ with rational entries and an output vector $\eta \in [0, 1]^d$ with rational entries; all numbers are given as
fractions of integers. For a cutpoint $\lambda$, *emptiness* asks whether some sequence $i_1, \dots, i_m$ with $m \ge 0$ and $1 \le i_j \le k$
(the empty product being the identity matrix) satisfies

$$
\pi^{T} M_{i_1} M_{i_2} \cdots M_{i_m} \eta > \lambda .
$$

A matrix is *positive* if all its entries are positive, and a *deterministic start state* $q$ means that $\pi$ is the unit vector of $q$.

**Theorem (Rote).** For every rational cutpoint $0 < \lambda < 1$, emptiness of probabilistic automata with output values is undecidable in each of the
following cases.

1. The input is $4$ positive $6 \times 6$ matrices and an output vector $\eta \in [0, 1]^6$, with a deterministic start state fixed once and
   for all.
2. There are $5$ positive $6 \times 6$ matrices and a starting distribution $\pi$, fixed once and for all, such that emptiness is undecidable
   when the only input is the output vector $\eta \in [0, 1]^6$.

Both statements hold also with the weak inequality $\ge \lambda$. In case 2 a single probabilistic automaton, up to its output values, has an
undecidable emptiness problem. The proofs encode a Post correspondence problem by transposed column-stochastic matrices and merge the pair
that a solution must use at one end (in case 2, the pair with the varying word) into the output vector: a five-pair instance for case 1, and for case 2 an instance with seven pairs of
nonempty words in which only one word varies, obtained from a semi-Thue system with an undecidable individual word problem. The cutpoint is
then moved from $1/6$ to $\lambda$ by an affine change of the output values.

## Depends on

- [Probabilistic automata and cut-point languages](../part-01/probabilistic-automata-and-cut-point-languages.md)
- [Decidability by multi-stack machines](../../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [The Post correspondence problem is undecidable for five pairs with a forced start and end](../../../../undecidable-problems/post-correspondence-problem/pcp-five-pairs-with-forced-start-and-end.md)
- [A three-rule semi-Thue system has an undecidable individual word problem](../../../../undecidable-problems/string-rewriting-systems/a-three-rule-semi-thue-system-has-undecidable.md)

## Remarks

The source's claims beyond the statement above. Theorem 2 (Section 1.2): "For any cutpoint $\lambda$ in the interval
$0 < \lambda < 1$, the PFA Emptiness Problem with an output vector $f$ with entries $0 \le f_i \le 1$ is undecidable".

## Expansion

Case 2 rests on Theorem 8 of the full version of the source (arXiv:2412.05198v1, Appendix B), which turns a semi-Thue system with
$k$ rules and an undecidable individual word problem for a fixed target word into "a list of $2(k + 4) - 1$ nonempty words
$v_1, v_2, v_3, \dots, v_{k+4}$ and $w_2, w_3, \dots, w_{k+4}$ over the binary alphabet $\{a, b\}$" for which it is undecidable,
given a nonempty word $w_1 \in \{a, b\}^*$, whether the generalized Post correspondence problem with the pairs
$(v_1, w_1), \dots, (v_{k+4}, w_{k+4})$, whose solutions must start with the first pair, end with the second and use only the
others in between, has a solution. The words must be nonempty, as the six-state construction requires; the Claus instances of size
7 may contain an empty word. A good expansion adds and links a page for these instances, with $k = 3$ from the three-rule
semi-Thue system, once a source settles them: the published version states that the reduction "can be patched to yield seven pairs
of nonempty words" and refers to Appendix B of the full version, an unrefereed preprint, for the proof.

## Sources

- G. Rote, "Probabilistic finite automaton emptiness is undecidable for a fixed automaton", in *50th International Symposium on Mathematical
  Foundations of Computer Science (MFCS 2025)*, LIPIcs 345, paper 86, 2025, doi:10.4230/LIPIcs.MFCS.2025.86, read in the publisher copy at
  <https://drops.dagstuhl.de/storage/00lipics/lipics-vol345-mfcs2025/LIPIcs.MFCS.2025.86/LIPIcs.MFCS.2025.86.pdf>: Theorem 2 in Section 1.2
  with Table 1, the formal problem definition in Section 1.1, and Section 4 with Sections 4.1 (changing the cutpoint through the output
  vector) and 4.2 (fixed transition matrices), in the numbering of that version.
- G. Rote, the same paper, arXiv:2412.05198v1, <https://arxiv.org/abs/2412.05198v1>: Appendix B, Theorem 8 (from a semi-Thue system with
  $k$ rules to a generalized Post correspondence problem with $k + 4$ pairs of nonempty words over $\{a, b\}$ in which only the word $w_1$
  varies), to which Section 4.2 of the published version refers for the nonempty seven-pair instances.
