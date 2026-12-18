# Square-root-degree parity agreement with zero-one output

On a subset $G$ of the $n$-dimensional sign cube over the three-element field, suppose $q$ has
total degree at most $\lfloor\sqrt n\rfloor$ and takes value zero on even inputs in $G$ and one
on odd inputs in $G$. Here even means that the product of the sign coordinates is one. Every
three-valued table on $G$ has a square-free polynomial representative there with total degree
at most $\lfloor n/2\rfloor+\lfloor\sqrt n\rfloor$. This includes $n=0$.

## Sources

- Sanjeev Arora and Boaz Barak, [*Computational Complexity: A Modern Approach*](https://theory.cs.princeton.edu/complexity/book.pdf), 8 January 2007 draft, §13.2, Lemma 13.6 and equation (2), p. 241. The source gives degree $n/2+\sqrt n$ for functions on the agreement set. Here the integral bound shown above follows from the balanced cutoff, and the conversion from Boolean parity to its sign is explicit.
