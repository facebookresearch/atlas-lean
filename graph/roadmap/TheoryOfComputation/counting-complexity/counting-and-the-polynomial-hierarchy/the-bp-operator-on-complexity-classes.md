# The BP operator on complexity classes

Let $\mathcal{C}$ be a class of languages over $\{0,1\}$. For words $x$ and $r$, let $\langle x, r\rangle$ denote the [canonical binary encoding of the pair](../../np-completeness/cook-levin/conversions-between-bit-string-encodings/from-the-canonical-pair-encoding-to-the-w-y-form/bit-encode-pair-eq.md). The definition refers to this fixed encoding.

A language $L$ is in $\mathsf{BP}\cdot\mathcal{C}$ if there are a language $A \in \mathcal{C}$ and a polynomial $p$ with natural-number coefficients such that for every $x$

$$
\Pr_{r \in \{0,1\}^{p(|x|)}}\bigl[\langle x, r\rangle \in A \iff x \in L\bigr] \ge \frac{2}{3},
$$

where $r$ is uniform. In terms of counting, for every $x$ the answer of $A$ on $\langle x, r\rangle$ agrees with the answer of $L$ on $x$ for at least two thirds of the $2^{p(|x|)}$ words $r$ of length $p(|x|)$; for $p(|x|) = 0$ the only word is the empty one.

## Sources

- S. Toda, "PP is as hard as the polynomial-time hierarchy", *SIAM Journal on Computing* 20(5):865–877, 1991
- S. Arora and B. Barak, *Computational Complexity: A Modern Approach*, Cambridge University Press, 2009; Section 9.3 of the January 2007 draft, <https://theory.cs.princeton.edu/complexity/book.pdf#page=195>.
