# Krull intersection for torsion-free modules over a domain

Let $A$ be a Noetherian integral domain and $I\subsetneq A$ a proper ideal.
Suppose that $M$ is a finitely generated torsion-free $A$-module, so multiplication by
each nonzero element of $A$ is injective on $M$. Then

$$
\bigcap_{n\geq0} I^n M=0.
$$

## Sources

- Allen Altman and Steven Kleiman, *A Term of Commutative Algebra*, [September 1, 2013 version](https://web.mit.edu/18.705/www/13Ed.pdf), Exercise 22.4(b), p. 131, and the conclusion (2) in its solution, p. 232.
- Formal statement: [Ideal.iInf_pow_smul_eq_bot_of_isTorsionFree](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Filtration.lean#L450 "Ideal.iInf_pow_smul_eq_bot_of_isTorsionFree").
