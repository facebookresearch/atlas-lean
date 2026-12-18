# One shared threshold recovers the entire tensor inside half the product distance

Consider row and column codes $R,C$ of lengths $n,m$ on an alphabet with decidable equality;
assume code membership is decidable. Distinct row codewords differ in at least $d_1$ positions
and distinct column codewords in at least $d_2$, for natural $d_1,d_2$. The column decoder $D$
returns the transmitted column whenever twice its Hamming error count is less than $d_2$.
The row decoder $U$ returns the transmitted row whenever twice its unerased errors plus its
erasures is less than $d_1$. For any transmitted array $x$ meeting both codes and received
array $y$ with $2d_H(y,x)\lt d_1d_2$, threshold decoding returns $x$. Distances count cells;
linearity is unnecessary.

## Sources

- V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025, §14.4, Exercise 14.1(1), p. 298, asks for efficient decoding of binary linear tensor codes below half the product distance; correctness for arbitrary codes with the stated component decoders is proved here; efficiency is not asserted.
