# Undecidability of the full MSO+U theory of the natural-number order

**Theorem (Bojańczyk, Parys and Toruńczyk, Theorem 1.1).** Fix the unlabelled structure $(\mathbb N,\le)$. There is no algorithm that halts on every finite [MSO+U](monadic-second-order-logic-with-the-unbounding.md) sentence $\theta$ over $\{\le\}$ and decides whether $(\mathbb N,\le)\models\theta$. The input is a sentence, not a word, a machine run or an encoding of a variable structure. Ordinary set quantification is full; the unbounding quantifier ranges over finite witnesses of arbitrarily large size. The strict order in the paper's title and the non-strict order in its theorem are interdefinable here.

## Depends on

- [Monadic second-order logic with the unbounding quantifier](monadic-second-order-logic-with-the-unbounding.md)
- [Decidability by multi-stack machines](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [MSO+U encodes accepting runs of two-counter machines](mso-u-encodes-accepting-minsky-runs.md):
  the sentence computed from a machine.
- [Two-counter machines are universal](../../../../TheoryOfComputation/equivalence-of-models/counter-machines/two-counter-machines-are-universal.md):
  undecidability of halting from both counters at $0$.
- [Decidability transfers along mapping reductions](../../../../TheoryOfComputation/computability/undecidable-properties-of-programs/halting-problem-and-rice-s-theorem/tm2-decidable-of-many-one-reducible.md):
  the transfer of undecidability.

Its proof also uses the inputs listed under Expansion.

## Expansion

This node is still to be broken down. A good expansion states and links the steps that have no
page: for a machine with an accepting run, a word over $\{1,2,3,4\}$ whose tree sequence has
infinitely many trees and the four properties of the linked encoding; a computable translation of
each MSO+U sentence read on infinite words over $\{1,2,3,4\}$ into an MSO+U sentence over
$\{\le\}$ that holds in $(\mathbb N,\le)$ exactly when the first holds on some word; and the
undecidability of the existence of an accepting run for the machines of the linked encoding.

## Remarks

The source's claims beyond the statement above.

The proof needs no assumption beyond the axioms of ZFC (Section 1, Background, p. 21:2).

## Sources

- M. Bojańczyk, P. Parys and S. Toruńczyk, [*The MSO+U Theory of (N, <) Is Undecidable*](https://doi.org/10.4230/LIPIcs.STACS.2016.21), *STACS 2016*, article 21, Theorem 1.1 (p. 21:1); Lemmas 2.1–2.2 (pp. 21:3–4); Lemma 3.1 (p. 21:4), the machine convention (p. 21:5), and Lemma 3.2 with its reduction (pp. 21:6–7). See also the [arXiv version](https://arxiv.org/abs/1502.04578v2).
