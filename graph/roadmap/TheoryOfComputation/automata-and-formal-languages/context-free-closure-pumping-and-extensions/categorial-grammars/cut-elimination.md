# Cut elimination for the Lambek calculus

In the associative, noncommutative Lambek calculus $L$ with nonempty antecedents, every derivable sequent has a derivation that does not use the cut rule.

## Depends on

- [Types of the Lambek calculus](../../../np-completeness/strings-and-puzzles/lambek-calculus-derivability/ltype.md)
- [Derivability in the Lambek calculus](../../../np-completeness/strings-and-puzzles/lambek-calculus-derivability/derivable.md)

## Proof depends on

- [Derivability in the Lambek calculus](../../../np-completeness/strings-and-puzzles/lambek-calculus-derivability/derivable.md)

## Proof sketch

Cut is eliminated by induction on its complexity. A cut with an identity premise is removed; a cut whose cut formula is not principal is permuted above the last logical inference; and a principal cut is replaced by cuts on the immediate subformulas of its cut formula. Repeating these reductions removes every cut.

## Sources

- M. Moortgat, "Categorial type logics", in J. van Benthem and A. ter Meulen (eds.), *Handbook of Logic and Language*, Elsevier and MIT Press, 1997, Chapter 2, 93–177, [doi:10.1016/B978-044481714-3/50005-9](https://doi.org/10.1016/B978-044481714-3/50005-9). Section 2.2, Proposition 2.14 and the cut-elimination algorithm immediately following it.
- J. Lambek, "The mathematics of sentence structure", *The American Mathematical Monthly* 65(3) (1958), 154–170, [doi:10.2307/2310058](https://doi.org/10.2307/2310058).
- M. Pentus, "Lambek grammars are context free", in *Proceedings of the Eighth Annual IEEE Symposium on Logic in Computer Science (LICS 1993)*, IEEE, 1993, 429–433, [doi:10.1109/LICS.1993.287565](https://doi.org/10.1109/LICS.1993.287565). Section 1.1, p. 429.
