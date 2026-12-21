# Two forbidden removals

In normal-play one-heap all-but Nim, exclude exactly two
positive sizes $a\lt b$. With $k=3$ if $b=2a$ and $k=2$ otherwise, every heap $n$ has nim-value
$(n\bmod a)+a\lfloor n/(ka)\rfloor$. In particular the arithmetic shift from the first heap
is $+a$ per block of length $3a$ in the double case and $2a$ in every other case.

## Sources

- A. Siegel, *Finite Excluded Subtraction Sets and Infinite Modular Nim* (2005), as stated in K. Suetsugu, Appendix A, Theorem A.2 of U. Larsson and I. Saha, [*A brief conversation about subtraction games*](https://arxiv.org/html/2405.20054v2), arXiv:2405.20054v2 (11 August 2024), two-element case.
