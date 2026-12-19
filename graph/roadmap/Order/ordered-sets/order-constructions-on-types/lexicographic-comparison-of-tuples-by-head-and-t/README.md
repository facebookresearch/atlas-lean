# Lexicographic comparison of tuples by head and tail

Give each fibre of a tuple of length $n+1$ a binary relation. Two tuples formed by prepending heads to tails compare lexicographically exactly when their heads are related, or their heads are equal and their tails compare lexicographically, using index order and the corresponding fibre relations.

## Idea

This formulation also covers a reflexive relation on a fibre: the first alternative need not imply unequal heads.

## Statements

- [Lexicographic comparison of tuples by head and tail (`Fin.pi_lex_lt_cons_cons`)](lexicographic-comparison-of-tuples-by-head-and-t.md).
