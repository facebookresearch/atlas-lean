# Character constraints with formula-wide position validity

Fix a finite alphabet $\Sigma$. A character term $x[u]$ uses a string variable or constant word $x$ over $\Sigma$, and a natural-valued integer variable or positive integer constant $u$. It denotes the letter of $x$ at position $u$, counted from $1$. A character constraint is a Boolean combination of atoms $x[u]=y[v]$.

An assignment $\iota$ can satisfy a formula containing character terms only if every occurrence of a character term $x[u]$ in the formula has a valid position:

$$
1\le \iota(u)\le |\iota(x)|.
$$

Constants evaluate to themselves. The guard applies even to a term under negation or in a disjunct that is not used to make the formula true. If any term fails the guard, the assignment does not satisfy the formula. If all positions are valid, evaluate each equality by comparing the two letters and evaluate the Boolean connectives as usual.

This differs from Chen et al.'s replaceAll convention: an invalid position makes its *atom* false there, rather than making the whole formula unsatisfied regardless of its Boolean connectives.

## Depends on

None.

## Proof depends on

None.

## Sources

- A. W. Lin and P. Barceló, [POPL 2016](https://doi.org/10.1145/2837614.2837641), [full version arXiv:1511.01633v1](https://arxiv.org/abs/1511.01633v1), §2 (one-based word indices), §5 Definition 6, and the assignment and position-validity paragraphs after Definition 7.
- T. Chen, Y. Chen, M. Hague, A. W. Lin and Z. Wu, [PACMPL 2 (POPL), Article 3, 2018](https://doi.org/10.1145/3158091), [full version arXiv:1711.03363v1](https://arxiv.org/abs/1711.03363v1), Definition 9.2 (comparison convention only).
