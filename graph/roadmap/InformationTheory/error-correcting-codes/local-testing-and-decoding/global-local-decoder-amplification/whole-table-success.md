# Whole-table amplification

Let $I$ be a finite nonempty coordinate set, $A$ a finite
nonempty alphabet with decidable equality, and $R$ a finite set of seeds. For each coordinate
$i$, suppose a local procedure agrees with the prescribed table $c$ on at least two thirds of
$R$ by count. Form tuples of length $t=12\lceil\log_2(3|I|)\rceil$ and use the same tuple
at each coordinate. On at least two thirds of all tuples, the most frequent symbol at every
coordinate equals its entry in $c$. For nonempty $R$ this is the success probability under
independent uniform draws. The count inequality also holds for an empty seed space.

## Sources

- V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025, §13.1, Algorithm 13.1.1 and proof of Theorem 13.1.6, pp. 275–277. The Reed–Muller algorithm uses O(m log q) repetitions and a union bound. Here 12⌈log₂(3|I|)⌉ repetitions of a shared seed tuple suffice for arbitrary finite coordinates and alphabet.
