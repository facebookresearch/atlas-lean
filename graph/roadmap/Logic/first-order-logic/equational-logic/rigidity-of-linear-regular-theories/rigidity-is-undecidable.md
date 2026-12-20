# Rigidity of finitely axiomatized linear-regular theories is undecidable

Consider the [equational theories](linear-regular-equational-theories.md) $T = (L, A)$ in which the language $L$ is finite and $A$ is a finite set of [linear-regular equations in context](linear-regular-terms-and-equations.md) over $L$. Whether such a theory is [rigid](rigid-equational-theories.md) is undecidable: the set of codes of the pairs $(L, A)$ whose theory is rigid is not [decidable by a multi-stack machine](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md).

The page assumes that the function symbols of $L$ are drawn from a fixed set $\{f_{k,j} : k, j \in \mathbb{N}\}$, where $f_{k,j}$ has arity $k$, that the variables are $x_1, x_2, \dots$, and that the pairs $(L, A)$ are coded by natural numbers through a coding computable in both directions: the code of a pair is computable from the pair, and from a number one can compute whether it codes such a pair and, if it does, the pair.

## Remarks

The source's claims beyond the statement above. The source proves Theorem 3.1 by reducing the word problem for monoids, whose undecidability it cites from Markov [M] and Post [P], to rigidity (p. 3). It defines neither a coding of theories nor undecidability; the page adds the set of function symbols, the coding and the reading of undecidability above.

## Depends on

- [Linear-regular equational theories](linear-regular-equational-theories.md)
- [Linear-regular terms and equations](linear-regular-terms-and-equations.md)
- [Rigid equational theories](rigid-equational-theories.md)
- [Equational calculus](../equational-calculus.md)
- [Decidability by multi-stack machines](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [The equational theory of an instance of the word problem for monoids](theory-of-a-word-problem-instance.md)
- [The theory of an instance of the word problem is rigid exactly when the instance fails](theory-of-an-instance-is-rigid-iff-the-instance-fails.md)
- [The uniform word problem for Thue systems is undecidable](../../../../TheoryOfComputation/undecidable-problems/post-correspondence-problem/exists-not-tm2-decidable-thue-wp.md)
- [Mapping reductions are computed by multi-stack machines](../../../../TheoryOfComputation/computability/undecidable-properties-of-programs/halting-problem-and-rice-s-theorem/many-one-reducible-iff-exists-tm2.md)
- [Decidability transfers along mapping reductions](../../../../TheoryOfComputation/computability/undecidable-properties-of-programs/halting-problem-and-rice-s-theorem/tm2-decidable-of-many-one-reducible.md)
- [Decidability by multi-stack machines is closed under complement](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/not.md)

## Sources

- M. Bojańczyk, S. Szawiel and M. Zawadowski, "Rigidity is undecidable", *Mathematical Structures in Computer Science* 24(6), 2014, article e240605, doi:10.1017/S096012951300087X; read as [arXiv:1204.4906v1](https://arxiv.org/abs/1204.4906v1), the authors' preprint of 22 April 2012, with its own page numbers, as the published version could not be read: Section 3, pp. 2–3 (the main result), and Theorem 3.1 with its proof, pp. 3–4.
