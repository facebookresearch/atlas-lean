# Exact mask mixture of the channel error

For a finite field, a uniform $h$-row check
matrix and iid erasure probability $p\in[0,1]$, the average zero-word decoding error is the
sum over all Boolean masks of the mask probability times its exact ambiguous-matrix fraction.
A mask with $s$ erased positions has mass $p^s(1-p)^{n-s}$, written as the product over bits.
The mask and check matrix are independent; repeated field symbols are not erasures.

## Sources

- V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025, §6.5, Exercise 6.7(2)–(3), pp. 129–130, asks to average generator-matrix failure under independent erasures. Here conditioning gives an exact mask mixture for the different parity-check ensemble.
