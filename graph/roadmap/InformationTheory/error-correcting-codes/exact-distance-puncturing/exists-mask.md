# A mask realizing any strict distance loss

Given a finite code with attained minimum
$d$ on a finite set of coordinates with decidable equality, over an alphabet with decidable
equality, choose any natural $s\lt d$. There exists a mask of exactly $s$ coordinates such that
deleting it preserves the number of codewords and gives minimum distance $\max\{d-s,0\}$.

## Sources

- V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025, §1.9, Exercise 1.7(1), p. 24. The exercise asks for one removal. Here, for every s<d, a mask of s coordinates is proved to preserve size and give exact attained distance d−s.
