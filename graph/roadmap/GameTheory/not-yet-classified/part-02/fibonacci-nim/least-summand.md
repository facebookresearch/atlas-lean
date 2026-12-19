# Least Zeckendorf summand

For $n>0$, return the Fibonacci number indexed last in the
canonical descending list of nonconsecutive indices of $n$. At $n=0$ this natural-valued
function returns zero; the game theorems treat the terminal position separately, not as a
heap with a finite winning threshold.

## Sources

- U. Larsson and S. Rubinstein-Salzedo, [*Grundy values of Fibonacci nim*](https://arxiv.org/pdf/1410.0332v2), arXiv:1410.0332v2 (19 May 2015), §3, p. 3, for $z_1$ at positive heaps; the paper uses infinity for a missing summand, whereas the zero default here is not used to test the empty heap.
