# Polynomial evaluation of a division-free formula

Let $F$ be a field, $X$ a finite set of indeterminates and $T$ a division-free arithmetic formula over $F$ in $X$. Its value $P(T)$ is the output of the tree regarded as an arithmetic circuit with values in the polynomial ring $F[X]$ and with the root as its sole output.

A leaf labelled by $x\in X$ supplies the indeterminate $x$; a leaf labelled by $c\in F$ supplies the constant polynomial $c$. At a gate with left and right subtrees $U,V$, use the circuit evaluation rule

$$
P(U\circ V)=P(U)\circ P(V),
\qquad \circ\in\{+,-,\times\}.
$$

Each subtree occurrence supplies its own operand. The value is a formal polynomial, not a function obtained by substituting field elements for the variables.

## Depends on

- [Arithmetic formula trees](arithmetic-formula-trees.md)
- [Field](../../../Algebra/rings-and-fields/field.md)
- [Multivariate polynomials](../../../Algebra/polynomials/multivariate-polynomials-and-their-coefficients/polynomial-coefficient-tests/polynomials-with-an-arbitrary-variable-set.md)
- [Arithmetic circuit](../arithmetic-circuits/arithmetic-circuit.md)
- [Gate evaluation](../arithmetic-circuits/evaluate-2.md)
- [Circuit evaluation](../arithmetic-circuits/evaluate-3.md)

## Sources

- P. Chatterjee, M. Kumar, A. She and B. L. Volk, [*Quadratic Lower Bounds for Algebraic Branching Programs and Formulas*](https://benleevo.lk/pdf/abp-lower-bound.pdf), Computational Complexity (2022), authors' copy, opening paragraphs of §§1 and 1.3, for polynomial computation and formulas as tree circuits.
- N. Kayal and R. Saptharishi, [*A selection of lower bounds for arithmetic circuits*](https://www.tcs.tifr.res.in/~ramprasad/assets/pubs/lowerbounds_birk.pdf), in *Perspectives in Computational Complexity* (2014), authors' copy, §1, pp. 1–2, for polynomial computation by addition, subtraction and multiplication.
- L. Alcock et al., [*Arithmetic Expression Construction*](https://erikdemaine.org/papers/ArithmeticGames_ISAAC2020/paper.pdf), ISAAC 2020, authors' copy, §§1–1.2, lines 29–33, Figure 1 and lines 95–98, for the gate and subtree evaluation convention.
