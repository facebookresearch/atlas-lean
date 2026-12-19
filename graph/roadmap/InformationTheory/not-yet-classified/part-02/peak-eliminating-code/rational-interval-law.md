# Peak elimination for a binary-word law with exact rational cumulative intervals

Let $P$ be any probability mass function on finite binary words. For each word $x$ let its
interval have endpoints $a_x/N_x$ and $(a_x+m_x)/N_x$ in $[0,1]$, with nonnegative integer
numerators, positive denominator, and width equal to the atom probability. Suppose intervals
occur without interior overlap in lexicographic order. Encoding from those integers gives an
injection $g$ on all words, with $|g(x)|\le |x|+1$ and output mass at any $y$ at most
$2/2^{|y|}$. After obtaining the endpoints, at most $3|x|+1$ integer comparisons are needed;
endpoint computation is additional. The ticket-list implementation computes those endpoints
and counts its comparisons. No time bound is presumed for an arbitrary presentation of $P$.

## Sources

- Sanjeev Arora and Boaz Barak, *Computational Complexity: A Modern Approach*, 8 January 2007 web draft, §15.2, Lemma 15.9, p. 275, <https://theory.cs.princeton.edu/complexity/book.pdf>. For a polynomial-time computable distribution the text gives an injective code of length at most $|x|+1$ with each output mass at most $2^{1-|y|}$. The arbitrary-PMF version under supplied exact ordered rational endpoints and the $3|x|+1$ post-acquisition comparison bound are proved here. The source's polynomial running time is not asserted without endpoint access costs.
