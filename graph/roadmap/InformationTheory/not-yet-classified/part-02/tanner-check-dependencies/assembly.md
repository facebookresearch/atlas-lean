# Assembly of local dual words at the shared variables

For a finite check set, finite port sets and decidable variable equality, let $C_j$ be the
local linear code over a field $F$ at check $j$, and $p_j(i)$ the variable read at port $i$.
Given one dual word $a_j$ per check, add its $i$th coefficient to the global entry at $p_j(i)$.
Repeated occurrences add, including cancellation in the field. The kernel is the space of
dependencies among these lifted local dual words; no local basis choices are required.

## Sources

- V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025, §11.4, proof of Lemma 11.4.3, p. 216: the binary design bound counts local constraints and allows dependence. This explicit linear assembly is defined here.
