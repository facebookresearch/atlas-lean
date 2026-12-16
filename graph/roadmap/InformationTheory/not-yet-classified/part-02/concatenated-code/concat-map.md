# Blockwise linear encoder

For a length-$N$ outer code $A$ over an extension $E/F$
and an $F$-linear bijection $e$ from $E$ to a length-$n$ inner code, the output at $(i,j)$
on input $x\in A$ is $e(x_i)_j$.

## Sources

- V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025, §10.1, p. 189, defines concatenation by applying the inner encoder to each outer symbol under an alphabet/message bijection. Here the block encoder is an $F$-linear map using a field extension and a linear bijection onto the inner code.
