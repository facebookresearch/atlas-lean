# MSO with the ultimately periodic quantifier is undecidable on ω-words

Satisfiability over $\omega$-words of monadic second-order logic extended by a quantifier over ultimately periodic sets is undecidable, answering a question of Bojańczyk and Colcombet.

**Theorem (Bojańczyk, Daviaud, Guillon, Penelle and Sreejith).** No algorithm decides, given a finite alphabet $\Sigma$ and an [MSO+P](mso-with-the-ultimately-periodic-quantifier.md) sentence over $\Sigma$, whether some $\omega$-word over $\Sigma$ satisfies it (Theorem 1.4 of the source).

## Depends on

- [Monadic second-order logic with the ultimately periodic quantifier](mso-with-the-ultimately-periodic-quantifier.md)
- [Decidability by multi-stack machines](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Undecidability of the full MSO+U theory of the natural-number order](the-mso-u-theory-of-the-natural-numbers-with.md): the undecidability that is transferred.
- [The unbounding quantifier and the unbounded gaps predicate are effectively equivalent](mso-u-and-u1-effective-equivalence.md): the translation from MSO+U to MSO+$\mathsf U_1$ transfers the undecidability.
- [Unbounded consecutive gaps are definable in MSO+P](unbounded-gaps-definable-in-mso-p.md): the definition used to turn sentences with the unbounded gaps predicate into MSO+P sentences.

## Remarks

The source's claims beyond the statement above. Without the quantifier $\mathsf P$, satisfiability over $\omega$-words is decidable, by Büchi's theorem (p. 12:1); see [Decidability of S1S](../../../../TheoryOfComputation/omega-automata-and-games/monadic-logic-on-infinite-words/decidability-of-s1s.md).

## Sources

- M. Bojańczyk, L. Daviaud, B. Guillon, V. Penelle and A. V. Sreejith, *Undecidability of a weak version of MSO+U*, Logical Methods in Computer Science 16(1), 2020, paper 12, [doi:10.23638/LMCS-16(1:12)2020](https://doi.org/10.23638/LMCS-16(1:12)2020); read as [arXiv:1807.08506v5](https://arxiv.org/abs/1807.08506v5): Theorem 1.4, p. 12:3, and its proof in Section 4, p. 12:13, from Theorem 1.3, p. 12:2.
