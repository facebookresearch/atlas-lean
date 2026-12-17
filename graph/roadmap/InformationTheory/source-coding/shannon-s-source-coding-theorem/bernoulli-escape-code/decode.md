# Total decoder with a raw escape branch

Fix the length $n$ and threshold $r$. Read the tag, check the corresponding payload width,
and recover the raw word or the indexed dictionary entry. If a width or index is invalid,
return the all-false word; the inverse theorem concerns all encoded inputs, not malformed lists.

## Sources

- V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025, §6.5, Exercise 6.10(1), p. 130, asks for decoding of every encoded input. The width checks and default on malformed payloads are conventions of this decoder.
