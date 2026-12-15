# Clause complexity of tribes

Split the Boolean variables into $s$ blocks of $w$
variables and accept when at least one block consists entirely of ones. Exactly $w^s$ clauses
are necessary and sufficient in conjunctive normal form, allowing either literal polarity.
Here a clause is specified by a set of signed positions and holds when any one of them holds.

## Sources

- R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1), May 2021 edition, Exercise 4.14, p. 109, asks for the lower bound $w^s$ on CNF size for the tribes function of §4.2, p. 96. The lower-bound proof and a matching construction establishing exact size are given here.
