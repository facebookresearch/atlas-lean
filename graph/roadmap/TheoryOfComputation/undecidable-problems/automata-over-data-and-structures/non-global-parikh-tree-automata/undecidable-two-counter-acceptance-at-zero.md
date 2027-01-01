# Undecidable two-counter acceptance at zero

There is no algorithm that decides, given a [two-counter machine with zero tests](two-counter-machines-with-zero-tests.md)
$\mathcal M=(Q,q_0,Q_f,T)$ by finite data, whether

$$
\exists q_f\in Q_f\quad (q_0,0,0)\Rightarrow_{\mathcal M}^{*}(q_f,0,0).
$$

The input lists the finite control set $Q$, the initial control $q_0$, the final controls $Q_f$
and the transitions $T$. Each transition increments one counter, decrements a positive counter,
or tests a counter for zero without changing it. The other counter is unchanged. The run may
have length zero, and reaching a final control counts only when both counters are zero.

Here decidability means [decidability by a multi-stack machine](../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md).
Number the controls and encode the finite lists and transition triples by natural numbers
using primitive recursive encoding and decoding. Only valid machine descriptions are at issue.

## Depends on

- [Two-counter machines with zero tests and their acceptance](two-counter-machines-with-zero-tests.md)
- [Decidability by multi-stack machines](../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Two-counter machines are universal](../../../equivalence-of-models/counter-machines/two-counter-machines-are-universal.md), for halting from two zero counters.
- [Emptying two counters after reaching halt](emptying-two-counters-after-reaching-halt.md)
- [Decidability transfers along mapping reductions](../../../computability/undecidable-properties-of-programs/halting-problem-and-rice-s-theorem/tm2-decidable-of-many-one-reducible.md)
- [Mapping reductions are computed by multi-stack machines](../../../computability/undecidable-properties-of-programs/halting-problem-and-rice-s-theorem/many-one-reducible-iff-exists-tm2.md)

## Expansion

Specify the reduction on codes for the deterministic zero-start halting problem, distinguishing
its unrestricted counter values at halt from the required zero values at acceptance.

## Sources

- L. Herrmann and J. Osterholzer, *Non-Global Parikh Tree Automata*, in *Proceedings of the 14th International Workshop on Non-Classical Models of Automata and Applications (NCMA 2024)*, Electronic Proceedings in Theoretical Computer Science 407, 2024, pp. 100–117, doi:[10.4204/EPTCS.407.8](https://doi.org/10.4204/EPTCS.407.8), numbering of arXiv:2409.06973v1, Section 6, p. 113, model and acceptance condition, and Lemma 9, statement without proof (not read; unverified).

The undecidability result is derived here from the zero-start halting statement on the
[universality page](../../../equivalence-of-models/counter-machines/two-counter-machines-are-universal.md).
