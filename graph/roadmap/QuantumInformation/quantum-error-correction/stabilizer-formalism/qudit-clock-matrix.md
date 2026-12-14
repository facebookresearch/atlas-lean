# Qudit clock matrix

Let $F$ be a field with decidable equality, let $p$ be a nonnegative integer, and give $F$
an algebra structure over $\mathbb{Z}/p\mathbb{Z}$ (over $\mathbb{Z}$ for $p=0$). Write
$\operatorname{tr}$ for the algebra trace and $\omega_p=\exp(2\pi i/p)$. For $b\in F$,
the **clock matrix** has complex entries and rows and columns indexed by $F$. It is
diagonal; its entry at $(x,x)$ is $\omega_p^{\operatorname{val}(\operatorname{tr}(bx))}$.
For positive $p$, $\operatorname{val}$ is the least nonnegative representative of a residue.
For $p=0$, division by zero in the definition of $\omega_p$ gives $\omega_0=1$, so the
matrix is the identity regardless of the exponent.

In the finite-field application $p$ is the prime characteristic, $\operatorname{tr}$ is
the field trace to the prime field, and the basis vector $|x\rangle$ is multiplied by its
diagonal entry. The matrix definition itself does not assume primality or finiteness.

## Related topics

- [Qudit shift matrix](qudit-shift-matrix.md)
- [Unphased tensor-product Pauli matrix](qudit-tensor-pauli-matrix.md)

## Sources

- A. Ketkar, A. Klappenecker, S. Kumar and P. K. Sarvepalli, [Nonbinary stabilizer codes over finite fields](https://arxiv.org/abs/quant-ph/0508070v2), *IEEE Trans. Inform. Theory* 52 (2006), 4892–4914, §II (arXiv §2, “Error Bases”), definition of $Z(b)$ using the trace to the prime field. The more general parameters and zero convention specify the Lean matrix.
