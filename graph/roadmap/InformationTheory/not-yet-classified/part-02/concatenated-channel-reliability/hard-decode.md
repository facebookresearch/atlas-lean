# Hard-decision decoding

Given $N$ received blocks in $Y$, apply the inner decoder
$Y \to A$ separately to each block. Feed the resulting word of $N$ symbol estimates in $A$
to the outer decoder, whose output is a message in $M$.

## Sources

- V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025, §15.1, Algorithm 15.1.1, p. 305: decode each received inner block, then apply the outer decoder. Here the composition is defined for arbitrary received-block, symbol and message types.
