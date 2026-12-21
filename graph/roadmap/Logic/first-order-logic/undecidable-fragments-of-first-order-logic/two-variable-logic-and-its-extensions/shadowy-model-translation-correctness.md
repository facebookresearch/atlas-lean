# The translation preserves satisfiability on shadowy words

For the fixed markers $W,S$, there is a guard sentence $\Psi$ in the target logic of $T_\Psi$ whose models among nonempty finite words are exactly the shadowy words. The same guard works for every $\mathrm{LTL}_{\mathbf F,\mathrm{PM}}$ formula $\varphi$: there is a shadowy word in which $\varphi$ holds at position $0$ if and only if $T_\Psi(\varphi)$ has a model among nonempty finite words, with no separate shadowiness restriction on the first-order model.

## Depends on

- [Shadowy words](shadowy-word.md)
- [Translation of past-majority LTL into two-variable majority logic](past-majority-to-two-variable-translation.md)

## Proof depends on

- [A two-variable majority sentence defines shadowy words](shadowy-words-definable-with-majority.md)

## Sources

- Bartosz Bednarczyk and Jakub Michaliszyn, “Most of” leads to undecidability: Failure of adding frequencies to LTL, FoSSaCS (2021), doi:10.1007/978-3-030-71995-1_5; arXiv:2007.01233v4, Section 6.3, Lemma 6.2.
