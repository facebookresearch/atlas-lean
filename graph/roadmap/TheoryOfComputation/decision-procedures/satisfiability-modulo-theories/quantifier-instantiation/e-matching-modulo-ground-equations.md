# E-matching modulo ground equations

Let $E$ be a set of equations between ground terms, $t$ a ground term and $p$ a term that may contain variables. The *E-matching problem* asks for the ground substitutions $\beta$ on the variables of $p$ that satisfy

$$
E \models t = \beta(p).
$$

Here $\beta(p)$ replaces the variables of $p$ by their images, and the entailment means that every interpretation satisfying $E$ equates the two ground terms. The answers are taken modulo $E$: two substitutions are identified when, for each variable $x$ of $p$, their images of $x$ are congruent modulo $E$.

## Depends on

- [Instantiation patterns and ground substitutions](instantiation-patterns.md)
- [Equational consequence and E-algebras](../../../../Logic/first-order-logic/equational-logic/equational-consequence-and-e-algebras.md)

## Sources

- L. de Moura and N. Bjørner, [“Efficient E-matching for SMT Solvers”](https://leodemoura.github.io/files/ematching.pdf), CADE-21, LNCS 4603, 2007, pp. 183–198, §1 (the input, output and equivalence of substitutions in the E-matching problem) and §2 (ground substitutions).
