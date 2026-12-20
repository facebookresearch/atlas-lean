# Every output atom of the coded distribution is small

Draw one position uniformly from a nonempty finite list $T$ of binary words, allowing repeated
words. Apply the peak-eliminating code to that word. For every finite binary string $y$, the
probability of obtaining $y$ is at most $2/2^{|y|}$, including when no word maps to $y$. The
probability is its multiplicity in the transformed ticket list divided by the original size.

## Sources

- Sanjeev Arora and Boaz Barak, *Computational Complexity: A Modern Approach*, 8 January 2007 web draft, §15.2, Lemma 15.9, p. 275, <https://theory.cs.princeton.edu/complexity/book.pdf>. For a polynomial-time computable distribution the text gives an injective code of length at most $|x|+1$ with each output mass at most $2^{1-|y|}$. The output-mass inequality is proved here for the uniform ticket experiment with possible repeated words.
