# Encoding from exact rational cumulative endpoints

For a binary word $x$ of length $d$, let its adjacent cumulative probabilities be $a/N$ and
$(a+m)/N$, with natural $a,m,N$, $N>0$, and $a+m\le N$. Given these integers, test the light
condition $2^d m\le N$ by bounded doubling. A light word becomes $0x$. A heavy word becomes a
one tag followed by the dyadic cell whose midpoint first splits the interval strictly. The
second component counts integer comparisons after the endpoints have been supplied.

## Sources

- Sanjeev Arora and Boaz Barak, *Computational Complexity: A Modern Approach*, 8 January 2007 web draft, §15.2, Lemma 15.9, p. 275, <https://theory.cs.princeton.edu/complexity/book.pdf>. For a polynomial-time computable distribution the text gives an injective code of length at most $|x|+1$ with each output mass at most $2^{1-|y|}$. The exact integer-endpoint bisection algorithm and the count of comparisons after receiving those endpoints are defined here.
