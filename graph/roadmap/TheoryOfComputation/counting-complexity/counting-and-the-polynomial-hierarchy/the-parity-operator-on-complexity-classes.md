# The parity operator on complexity classes

Let $\mathcal{C}$ be a class of languages over $\{0,1\}$. For words $x$ and $w$, let $\langle x, w\rangle$ denote the [canonical binary encoding of the pair](../../np-completeness/cook-levin/conversions-between-bit-string-encodings/from-the-canonical-pair-encoding-to-the-w-y-form/bit-encode-pair-eq.md). The definition refers to this fixed encoding.

A language $L$ is in $\oplus\cdot\mathcal{C}$ if there are a language $A \in \mathcal{C}$ and a polynomial $p$ with natural-number coefficients such that for every $x$

$$
x \in L \iff \#\bigl\{w \in \{0,1\}^{p(|x|)} : \langle x, w\rangle \in A\bigr\} \text{ is odd.}
$$

When $p(|x|) = 0$ there is exactly one word $w$, the empty one, so the number is odd precisely when the encoding of $x$ paired with the empty word is in $A$.

For $\mathcal{C} = \mathsf{P}$ the class $\oplus\cdot\mathsf{P}$ is written $\oplus\mathsf{P}$.

## Sources

- S. Toda, "PP is as hard as the polynomial-time hierarchy", *SIAM Journal on Computing* 20(5):865–877, 1991
- S. Arora and B. Barak, *Computational Complexity: A Modern Approach*, Cambridge University Press, 2009; Section 9.3 of the January 2007 draft, <https://theory.cs.princeton.edu/complexity/book.pdf#page=195>.
