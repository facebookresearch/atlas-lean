# Peak-eliminating binary code with a comparison count

Let $T$ be an explicit list of binary words, with repetitions allowed, and $x$ any binary word.
Scan $T$ in lexicographic comparison with $x$ to obtain the counts $a$ below $x$ and $m$ equal
to $x$. Write $N=|T|$ and $d=|x|$. If $2^d m\le N$, return $0x$. Otherwise start with the unit
cell and bisect while the interval $[a/N,(a+m)/N]$ fits in one half. Stop at an interior
midpoint and return $1$ followed by the path of left and right choices. At equality use the
containing half; no binary expansion of an endpoint is chosen. For $N=0$ all words are light.
The second result counts word comparisons in the scan and integer comparisons in the threshold
and midpoint tests, not comparisons performed internally by a word comparison.

## Sources

- Sanjeev Arora and Boaz Barak, *Computational Complexity: A Modern Approach*, 8 January 2007 web draft, §15.2, Lemma 15.9, p. 275, <https://theory.cs.princeton.edu/complexity/book.pdf>. For a polynomial-time computable distribution the text gives an injective code of length at most $|x|+1$ with each output mass at most $2^{1-|y|}$. The ticket-list model, repeated tickets, strict interior separator and operational count are specified here.
