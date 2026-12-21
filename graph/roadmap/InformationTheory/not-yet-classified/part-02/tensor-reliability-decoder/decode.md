# Tensor decoder with shared column erasures

Let $R,C$ be decidable row and column codes of lengths $n,m$ over an alphabet with decidable
equality. Given a column decoder $D$, a row errors-and-erasures decoder $U$, and a natural
column-distance parameter $d$, decode each column of the received array once. Give an invalid
output penalty $d$; otherwise use the smaller of $d$ and twice its distance to the input.
For each integer $0\le t\lt d$, erase columns of penalty greater than $t$ in every row, and apply
$U$ to those rows. Among the resulting arrays satisfying both constituent codes, return one
of least cell Hamming distance to the received array. Return `none` if none passes.

## Sources

- V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025, §14.4, Exercise 14.1(1), p. 298, asks for efficient decoding of binary linear tensor codes below half the product distance; the common-threshold decoder over a general alphabet is defined here.
