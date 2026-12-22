# Bitstring injection obtained by eliminating large atoms

For an explicit list of equally weighted binary-word tickets $T$, keep the word component
of the peak-elimination algorithm. Light words (including absent ones) receive a zero tag;
heavy words receive a one tag and a dyadic cell name. The domain consists of all binary words,
including the empty word, not just entries of $T$.

## Sources

- Sanjeev Arora and Boaz Barak, *Computational Complexity: A Modern Approach*, 8 January 2007 web draft, §15.2, Lemma 15.9, p. 275, <https://theory.cs.princeton.edu/complexity/book.pdf>. For a polynomial-time computable distribution the text gives an injective code of length at most $|x|+1$ with each output mass at most $2^{1-|y|}$. The executable code on all finite words induced by an explicit finite ticket table is defined here.
