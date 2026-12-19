# Finite-quotient test for semigroup quasi-identities

**Lemma (Sapir, proof of Theorem 5.1, non-periodic case).** Let $\mathcal V$ be a semigroup variety, let $X$ be a finite set of variables, and let $L$ be a finite conjunction of equations between nonempty words in $X$. Let $E$ be the semigroup presented on $X$ inside $\mathcal V$ by the relations in $L$. Suppose $E$ is residually finite, meaning that any two distinct elements have distinct images in some finite quotient of $E$. Then for any nonempty words $W,W'$ in $X$, the universally quantified implication $L\Rightarrow W=W'$ holds in every finite member of $\mathcal V$ if and only if $W$ and $W'$ represent the same element of $E$.

An assignment satisfying $L$ in a member of $\mathcal V$ induces a homomorphism from $E$, so equality in $E$ survives every such assignment. If the words represent distinct elements, a finite quotient separating them still satisfies the relations on the images of the generators. This quotient is a finite member of $\mathcal V$ in which those images falsify the implication.

## Depends on

- [Semigroup presentations and the word problem](../decision-problems-in-semigroups/semigroup-presentations-and-the-word-problem.md)
- [Semigroup varieties, isoterms and Zimin words](semigroup-varieties-isoterms-and-zimin-words.md)

## Sources

- Mark Sapir, “Minsky Machines and Algorithmic Problems,” in *Fields of Logic and Computation II*, Lecture Notes in Computer Science 9300, Springer, 2015, pp. 273–292, doi:[10.1007/978-3-319-23534-9_17](https://doi.org/10.1007/978-3-319-23534-9_17). Section 5, proof of Theorem 5.1, implication (2) to (1), non-periodic case, p. 9 of [arXiv:1504.07736v1](https://arxiv.org/abs/1504.07736v1).
