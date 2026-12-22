# Binary linear encoder with two serial polynomial evaluations

Over binary extension
fields $H,F$, take evaluation lists $x$ of length $N$ over $H$ and $y$ of length $n$ over
$F$. The $K$ outer coefficients belong to $H$. A binary linear equivalence $e:H≃F^k$
regroups each outer evaluation into $k$ middle coefficients. After middle evaluation apply
one fixed binary linear encoder $g:F→\mathbb F_2^l$ at every position. The result is one
binary word indexed by $Nnl$ triples, with no position-dependent choice of inner code.

## Sources

- V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025, §10.5, Exercise 10.11, p. 197, asks for two RS layers followed by one selected inner code. Here a binary linear map regroups each outer symbol into all the coefficients of its middle polynomial and the same inner encoder is used everywhere.
