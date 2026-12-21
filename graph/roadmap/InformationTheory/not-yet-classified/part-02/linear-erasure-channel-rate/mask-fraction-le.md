# Uniform check-matrix failure bound for one mask

Fix $s$ erased positions $S$ of a
length-$n$ word over a finite field of order $q$. For uniform $h\times n$ check matrices, the
probability of ambiguous completion is at most $\min(1,(q^s-1)/q^h)$. This count includes
matrices with dependent rows; $q^s-1$ omits the zero difference.

## Sources

- V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025, §6.5, Exercise 6.7(2), pp. 129–130, asks for a fixed-mask bound under uniform $k$-row generators. The displayed $\min(1,(q^s-1)/q^h)$ is derived here for uniform $h$-row parity checks, allowing dependent rows.
