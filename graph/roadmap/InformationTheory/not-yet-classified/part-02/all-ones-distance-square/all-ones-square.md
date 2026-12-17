# Binary matrix code for the all-ones target

Given a binary linear code $C$ on coordinates
$\iota$, take matrices indexed by $\iota\times\iota$. A matrix belongs to this code if its
$(i,j)$ entry is $u_j+v_j(i)$ for one word $u\in C$ and a family of words $v_j\in C$, one for
each column $j$. All additions are in the two-element field. This is a linear image of
$C\times C^{\iota}$, so the decomposition of a codeword need not be unique.

## Sources

- V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025, §23.3, proof of Theorem 23.3.4, pp. 439–440 (matrix construction).
