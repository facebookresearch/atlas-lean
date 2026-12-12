# One blind counter recognizes padding errors

Let $\mathcal L$ be the padding-error language over $\Gamma=\Sigma\cup\{A,B,0\}$ for a finite alphabet $\Sigma$ and three fresh letters. There is a nondeterministic real-time Büchi automaton with **one** blind counter whose language is exactly $\mathcal L$.

## Proof idea

The proof treats the bad initial prefix as a regular condition. A one-blind-counter automaton recognizes the finite-factor condition comparing the lengths of two adjacent zero blocks. The class of languages of these nondeterministic automata is effectively closed under finite union.

## Depends on

- [Real-time Büchi automata with blind counters](real-time-buchi-blind-counter-automata.md)
- [The padding-error language](padding-error-language.md)

## Proof depends on

- [Effective union of blind-counter Büchi languages](effective-union-of-blind-counter-languages.md)

## Sources

- O. Finkel and M. Skrzypczak, “On the Expressive Power of Non-deterministic and Unambiguous Petri Nets over Infinite Words,” *Fundamenta Informaticae* 183(3–4), 243–291 (2021), [journal](https://doi.org/10.3233/FI-2021-2088), [arXiv:2107.04025v2](https://arxiv.org/abs/2107.04025v2), Lemma 4.4 and its proof.
