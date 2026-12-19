# Qudit shift matrix

Let $F$ be a field with decidable equality, and fix $a\in F$. The **shift matrix** has
rows and columns indexed by $F$. Its entry in row $y$, column $x$ is $1$ if $y=x+a$,
and $0$ otherwise, with complex coefficients. Thus in the finite-field setting its action
on the indexed basis sends $|x\rangle$ to $|x+a\rangle$. The entrywise definition does not
require $F$ to be finite.

## Related topics

- [Qudit clock matrix](qudit-clock-matrix.md)
- [Unphased tensor-product Pauli matrix](qudit-tensor-pauli-matrix.md)

## Sources

- A. Ketkar, A. Klappenecker, S. Kumar and P. K. Sarvepalli, [Nonbinary stabilizer codes over finite fields](https://arxiv.org/abs/quant-ph/0508070v2), *IEEE Trans. Inform. Theory* 52 (2006), 4892–4914, §II (arXiv §2, “Error Bases”), definition of $X(a)$ on a finite field.
