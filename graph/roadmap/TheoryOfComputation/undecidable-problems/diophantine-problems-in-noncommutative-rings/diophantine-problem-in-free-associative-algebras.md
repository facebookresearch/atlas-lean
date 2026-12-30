# The Diophantine problem in a free associative algebra on a nonempty set over any field is undecidable

Fix a field $K$ and a nonempty finite or countably infinite alphabet $A$. Let $K_0$ be the smallest subfield of $K$. No algorithm decides whether a single equation with coefficients in $K_0\langle A\rangle$ has a solution in $K\langle A\rangle$.

Here $K\langle A\rangle$ is the free associative algebra with identity on $A$ over $K$. An input specifies finitely many unknowns $X=\{x_1,\ldots,x_n\}$ disjoint from $A$ and a polynomial

$$
P\in K_0\langle A\sqcup X\rangle.
$$

Number the letters by an initial segment of the natural numbers or by all the natural numbers, and use the usual computable presentation of the prime subfield $K_0$. Give $P$ as a finite sum of words with coefficients in $K_0$. Letters of $A$ can occur between unknowns in a word.

The question is whether there are $u_1,\ldots,u_n\in K\langle A\rangle$ such that $P$ becomes zero when each $x_i$ is replaced by $u_i$, each letter of $A$ stays fixed and each coefficient is viewed in $K$. With no unknowns this just tests the constant expression for zero. Neither the number of unknowns nor the lengths of the words are bounded across inputs.

## Depends on

- [Finite set](../../../SetTheory/finite-sets/finite-set.md)
- [Ring with identity](../../../Algebra/rings-and-fields/ring-with-identity.md)
- [Field](../../../Algebra/rings-and-fields/field.md)
- [Subfield](../../../Algebra/rings-and-fields/subfield.md)
- [The smallest subfield of a field](../../../FieldTheory/extensions-and-closure/algebraic-extensions-and-degree/smallest-subfield-of-a-field.md)
- [Computable presentation of a ring](../diophantine-sets-and-hilbert-s-tenth-problem/computable-presentation.md)
- [Free associative algebra](free-associative-algebra.md)
- [Word expansion of elements of a free associative algebra](free-algebra-word-expansion.md)
- [Substitution in a free associative algebra](free-algebra-substitution.md)
- [Decidability by multi-stack machines](../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Hilbert's tenth problem for non-Archimedean entire functions, including polynomial rings for the trivial absolute value](../../../NumberTheory/function-fields/hilbert-s-tenth-problem-for-non-archimedean-functions/h10-for-non-archimedean-entire-functions.md)
- [Polynomials in one variable](../../../Algebra/polynomials/univariate-polynomial-arithmetic/polynomial-ring.md)
- [Evaluation of a univariate polynomial in an algebra](univariate-polynomial-substitution.md)
- [Restricting solutions to the letters of an equation](restricting-free-algebra-solutions.md)
- [Combining equations in a free associative algebra](combining-free-algebra-equations.md)
- [Mapping reductions are computed by multi-stack machines](../../computability/undecidable-properties-of-programs/halting-problem-and-rice-s-theorem/many-one-reducible-iff-exists-tm2.md)
- [Decidability transfers along mapping reductions](../../computability/undecidable-properties-of-programs/halting-problem-and-rice-s-theorem/tm2-decidable-of-many-one-reducible.md)

## Sources

- Olga Kharlampovich and Alexei Myasnikov, *Equations in Algebras*, International Journal of Algebra and Computation 28 (2018), 1517–1533, read as [arXiv:1606.03617v2](https://arxiv.org/abs/1606.03617v2): §1, p. 2 (equations, solutions, nonempty alphabet and prime subfield), §4, Lemma 6 and Theorem 5, pp. 10–11 (single equations and undecidability), and §6.1, pp. 14–15 (finite or countable alphabet, word representation and retraction in the proof of Theorem 10).
- Natalia Garcia-Fritz and Hector Pasten, *Uniform positive existential interpretation of the integers in rings of entire functions of positive characteristic*, Journal of Number Theory 156 (2015), 368–393, read as [arXiv:1411.7109v1](https://arxiv.org/abs/1411.7109v1): §1, pp. 2–3, the trivial absolute value, Problem 1.1 and Theorem 1.1 (polynomial-ring prerequisite with only $0,1,t$ named).
