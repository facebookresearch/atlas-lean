# Undecidability of the full MSO+U theory of the natural-number order

**Theorem (Bojańczyk, Parys and Toruńczyk, Theorem 1.1).** Fix the unlabelled structure $(\mathbb N,\le)$. There is no algorithm that halts on every finite [MSO+U](monadic-second-order-logic-with-the-unbounding.md) sentence $\theta$ over $\{\le\}$ and decides whether $(\mathbb N,\le)\models\theta$. The input is a sentence, not a word, a machine run or an encoding of a variable structure. Ordinary set quantification is full; the unbounding quantifier ranges over finite witnesses of arbitrarily large size. The strict order in the paper's title and the non-strict order in its theorem are interdefinable here.

The theorem uses no extra set-theoretic assumption. The earlier result under $V=L$ concerned the complete binary tree; it is not the premise for this reduction on words.

## Depends on

- [Monadic second-order logic with the unbounding quantifier](monadic-second-order-logic-with-the-unbounding.md)
- [Decidability by multi-stack machines](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Minsky machine runs are definable in MSO+U on infinite words](minsky-machine-runs-definable-in-mso-u.md)
- [Two-counter machines are universal](../../../../TheoryOfComputation/equivalence-of-models/counter-machines/two-counter-machines-are-universal.md)
- [Decidability transfers along mapping reductions](../../../../TheoryOfComputation/computability/halting-problem-and-rice-s-theorem/tm2-decidable-of-many-one-reducible.md)

## Proof sketch

The formula of the second page is satisfiable if and only if the machine has an accepting run, and its satisfiability on infinite words over $\{1, 2, 3, 4\}$ is the truth in $(\mathbb N, \le)$ of the sentence that quantifies existentially over sets coding the labels and then states the formula; so a decision procedure for the theory would decide whether a two-counter machine has an accepting run.

## Sources

- M. Bojańczyk, P. Parys and S. Toruńczyk, [*The MSO+U Theory of (N, <) Is Undecidable*](https://doi.org/10.4230/LIPIcs.STACS.2016.21), *STACS 2016*, article 21, Theorem 1.1 (p. 21:1); Lemmas 2.1–2.2 (pp. 21:3–4); Lemma 3.1 (p. 21:4), the machine convention (p. 21:5), and Lemma 3.2 with its reduction (pp. 21:6–7). See also the [arXiv version](https://arxiv.org/abs/1502.04578v2).
