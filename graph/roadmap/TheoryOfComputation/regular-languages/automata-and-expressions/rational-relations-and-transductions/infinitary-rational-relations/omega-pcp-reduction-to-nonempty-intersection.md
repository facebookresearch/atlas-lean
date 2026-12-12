# The infinite PCP in a regular ω-language 1-reduces to nonempty intersection

There is an injective computable function $\Psi:\mathbb N\to\mathbb N^2$ such that, for every instance $I$ of the infinite Post correspondence problem in a regular $\omega$-language, $\Psi(\bar I)$ is the pair of indices of the two Büchi transducers described below. Here $\bar I$ denotes the index of $I$.

Write $I=((x_1,\ldots,x_n),(y_1,\ldots,y_n),\mathcal A)$, where the $x_i,y_i$ are nonempty words over a finite alphabet $\Gamma$ and $\mathcal A$ is a Büchi automaton over $\{1,\ldots,n\}$ with accepted language $L(\mathcal A)$. The two transducers’ relations consist, respectively, of the pairs

$$
(i_1i_2\cdots,\;x_{i_1}x_{i_2}\cdots)
\qquad\text{and}\qquad
(i_1i_2\cdots,\;y_{i_1}y_{i_2}\cdots)
$$

as $i_1i_2\cdots$ ranges over $L(\mathcal A)$. The relations intersect if and only if $I$ has a solution: some sequence in $L(\mathcal A)$ gives the same infinite concatenation in both lists.

## Depends on

- [The infinite PCP in a regular ω-language: instances and solutions](../../../../undecidable-problems/post-correspondence-problem/infinite-pcp-in-a-regular-omega-language-is.md)
- [Büchi acceptance for infinite words](../../../../omega-automata-and-games/emptiness-of-b-chi-automata/mem-language-iff.md)
- [Infinitary rational relations recognized by Büchi transducers](infinitary-rational-relations-and-omega-rational.md)
- [1-reductions](../../../../degrees-and-hierarchies/analytical-hierarchy/analytical-hierarchy.md)

## Proof depends on

None.

## Sources

- Olivier Finkel, “Three applications to rational relations of the high undecidability of the infinite Post correspondence problem in a regular ω-language”, *International Journal of Foundations of Computer Science* 23(7) (2012), 1481–1497, [doi:10.1142/S0129054112400606](https://doi.org/10.1142/S0129054112400606). [arXiv:1107.5886v1](https://arxiv.org/abs/1107.5886v1), §3, p. 7 (instances, indices and solutions), and the second reduction in the proof of Theorem 4.2, pp. 10–11.
