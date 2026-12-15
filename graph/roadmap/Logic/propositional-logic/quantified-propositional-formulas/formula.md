# Quantified propositional formulas

`Formula n` has variables indexed by `Fin n`, falsum,
implication, conjunction, disjunction, and universal and existential quantification over
propositional variables. Each quantifier takes a body in `Formula (n + 1)` and binds index zero.
In particular `Formula 0` consists of closed formulas.

## Sources

- Sørensen and Urzyczyn, *Lectures on the Curry-Howard Isomorphism*, §12.1, pp. 191–192 (May 1998 lecture notes).
