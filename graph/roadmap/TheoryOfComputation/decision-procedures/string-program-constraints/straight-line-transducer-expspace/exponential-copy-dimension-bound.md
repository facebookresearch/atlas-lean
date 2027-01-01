# Exponential bound on the copy dimension

The dimension of an explicitly written straight-line string constraint is at most exponential in its size, even if the same operand occurs several times on the right of an assignment. The bound measures the syntactic number of copies before any word is assigned to them.

There is a polynomial $p$ such that every straight-line constraint $\varphi$ over a finite alphabet, with explicitly written concatenations and transducer assignments, has copy dimension $D(\varphi)\le 2^{p(|\varphi|)}$. Here $|\varphi|$ is the size of the written constraint, including its automata and transducers, and $D(\varphi)$ is the maximum of the copy counts over its variables, or $0$ if it has none. In input-before-output order a source starts with one copy, a transduction inherits its input count, and a concatenation adds the counts for all written operand occurrences. In particular, doubling the previous variable by a concatenation doubles its copy count. Neither the size of any assigned word nor the choice of an accepting run enters the count.

## Depends on

- [Copy counts and dimension of a straight-line constraint](copy-counts-and-dimension.md)

## Proof depends on

None.

## Sources

- A. W. Lin and P. Barceló, “String solving with word equations and transducers: towards a logic for analysing mutation XSS”, POPL 2016, pp. 123–136, doi:[10.1145/2837614.2837641](https://doi.org/10.1145/2837614.2837641), [full version arXiv:1511.01633v1](https://arxiv.org/abs/1511.01633v1): Section 4.2.1, Steps 2–3 (the recurrence and growth from repeated operands); Section 4.2.2 (the bound on the dimension in the proof of Theorem 6).
