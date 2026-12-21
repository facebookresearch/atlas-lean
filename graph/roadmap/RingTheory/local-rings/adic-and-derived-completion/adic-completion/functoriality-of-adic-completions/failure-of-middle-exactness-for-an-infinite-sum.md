# Failure of middle exactness for a direct sum of cyclic groups

Fix a prime integer $p$. Form the direct sums of abelian groups

$$
A=\bigoplus_{n\ge1}\mathbb Z/p\mathbb Z,
\qquad B=\bigoplus_{n\ge1}\mathbb Z/p^n\mathbb Z.
$$

Let $i:A\to B$ send the class of $1$ in the $n$th summand to the class of $p^{n-1}$ in the $n$th summand of $B$, and let $q:B\to B/i(A)$ be the quotient map. With the intrinsic $p$-adic completion on each group, the pair $\widehat A\xrightarrow{\widehat i}\widehat B\xrightarrow{\widehat q}\widehat{B/i(A)}$ is not exact at $\widehat B$.

## Depends on

- [Prime number](../../../../../NumberTheory/primes-primality/prime-number.md)
- [Quotient ring of a commutative ring by an ideal](../../../../commutative-rings/ideals-and-ideal-operations/quotient-ring.md)
- [Quotient module](../../../../../Algebra/modules/quotient-module.md)
- [Exact pair of maps and exact sequences of groups](../../../../../Algebra/modules/exact-sequence-groups.md)
- [Module over a semiring](../../../../../Algebra/modules/module.md)
- [Linear map](../../../../../Algebra/modules/linear-map.md)
- [The adic completion of a module as compatible residues](completed-module-as-compatible-residues.md)
- [The map on completions induced by a linear map](completion-of-a-linear-map.md)

## Proof depends on

- [The adic completion of a module as compatible residues](completed-module-as-compatible-residues.md)
- [Quotient module](../../../../../Algebra/modules/quotient-module.md)
- [Range of a linear map as a subspace of its target](../../../../../Algebra/modules/range-linear-map.md)

## Expansion

The construction uses the indexed direct sum of modules (Altman–Kleiman, (4.15)). The proof compares its intrinsic completion with the completion for the filtration induced from the ambient group, using the infinite product calculation in the solution to (22.19)(1)–(3), p. 235.

The last step also needs left exactness of inverse limits to identify the kernel with the image of the induced-filtration completion (Altman–Kleiman, (22.7.1), p. 132), and the distinction between the countable direct sum and the uncountable product in the solution to (22.19)(3), p. 235.

- Prove that the intrinsic $p$-adic completion of $A$ is $A$ itself (Altman and Kleiman, 2013, solution to Exercise (22.19)(1), p. 235).
- Prove that the completion of $A$ for the filtration $A_k=i^{-1}(p^kB)$ induced from the $p$-adic filtration of $B$ is $\prod_{n\ge1}\mathbb Z/p\mathbb Z$ (Altman and Kleiman, 2013, solution to Exercise (22.19)(2), p. 235, with Proposition (22.8), p. 132, and (22.5), p. 131).
- Prove that the completions form an exact sequence $0\to\prod_{n\ge1}\mathbb Z/p\mathbb Z\to\widehat B\xrightarrow{\widehat q}\widehat{B/i(A)}$, the first term completed for the induced filtration (Altman and Kleiman, 2013, solution to Exercise (22.19)(3), p. 235, with Lemma (22.7), (22.7.1), p. 132).
- Prove that $A$ is countable (stated without proof in Altman and Kleiman, 2013, solution to Exercise (22.19)(3), p. 235).
- Prove that $\prod_{n\ge1}\mathbb Z/p\mathbb Z$ is uncountable (stated without proof in Altman and Kleiman, 2013, solution to Exercise (22.19)(3), p. 235).

## Sources

- A. Altman and S. Kleiman, [*A Term of Commutative Algebra*](https://web.mit.edu/18.705/www/13Ed.pdf), 1 September 2013, Exercise (22.19)(1)–(3), pp. 134–135, and solution p. 235, for the indicated groups, maps and failure of exactness.
