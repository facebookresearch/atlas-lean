# Functional constraints for programming Sudoku

The functional-equation language distinguishes a property expressed by equations on the given functions from one expressed using auxiliary functions. The library in §6.1 of Greenfeld and Tao treats subgroup periodicity, pointwise linear relations, alternating sign-valued functions, constraints on tuples of signs, and permutations repeated periodically. For example, if $G$ is finitely generated abelian, $e\in G$ has order two and $L>2$, the condition on $\alpha:G\to\mathbb Z/L\mathbb Z$ that it takes values in $\{-1,1\}$ and satisfies $\alpha(x+e)=-\alpha(x)$ is expressed by

$$
\{\alpha(x+e)\}\uplus\{\alpha(x)\}=\{-1,1\}\qquad (x\in G).
$$

## Depends on

- [Weak expressibility by functional equations with subsets](weak-expressibility-by-functional-equations.md)

## Proof depends on

None.

## Expansion

Separate the individual constraint lemmas from the rules for combining them. In particular, Lemma 6.12 gives *weak* expressibility for the symmetric Boolean-tuple constraint under its size hypotheses, whereas Lemma 6.13 gives constructive expressibility for the periodized-permutation condition. Lemma 6.6 treats lifts, conjunctions and existential quantification, and specifies when the constructions are effective.

## Sources

- Rachel Greenfeld and Terence Tao, [*Undecidability of translational monotilings*](https://doi.org/10.4171/JEMS/1673), *Journal of the European Mathematical Society*, published online 2025. [arXiv:2309.09504v2](https://arxiv.org/abs/2309.09504v2), Definition 6.5, Lemma 6.6 and §6.1, in particular Definition 6.10 and Lemmas 6.11–6.13.
