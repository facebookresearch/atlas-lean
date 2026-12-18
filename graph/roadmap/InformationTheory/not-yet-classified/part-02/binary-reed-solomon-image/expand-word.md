# Flattened binary expansion

For any alphabet $A$, encode its symbols as $t$ bits
using a map $e$. Concatenate the blocks of a length-$N$ word, in symbol-major order, to get
one word indexed by the $tN$ bit positions.

## Sources

- V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025, §2.7, Exercise 2.18(1)–(2), pp. 47–48; The exercise asks for binary codes from alphabets of size 2^t. Here flattening is defined for any symbol-to-bit-block map; the definition alone does not guarantee distance preservation.
