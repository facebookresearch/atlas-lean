# Exponent scan

Given $2t$ field samples $s$, a ratio $α$ and a natural upper bound
$n$ for the exponents, keep exactly the $e\lt n$ for which the computed annihilator vanishes at
$α^e$. Field equality is decidable; this scan does not require a discrete logarithm.

## Sources

- V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025, §12.4, Exercise 12.2(2)(e), pp. 262–263 asks how to recover the exponents. Here they are found by scanning $e<n$ for roots of the monic Hankel annihilator at $\alpha^e$; this is not a complexity bound in the sparsity.
