# Unphased tensor-product Pauli matrix

Let $F$ be a finite field with decidable equality, let $p$ be a nonnegative integer, and
give $F$ an algebra structure over $\mathbb{Z}/p\mathbb{Z}$ (over $\mathbb{Z}$ if $p=0$).
For a nonnegative integer $n$, take two $n$-tuples $\mathbf a,\mathbf b$ of elements of $F$.
Use the [shift matrix](qudit-shift-matrix.md) $X(a_i)$ and the
[clock matrix](qudit-clock-matrix.md) $Z_p(b_i)$. The **unphased Pauli matrix** has rows
$\mathbf y$ and columns $\mathbf x$ indexed by $n$-tuples from $F$, and entries

$$
P_p(\mathbf a,\mathbf b)_{\mathbf y,\mathbf x}
=\prod_{i=1}^n\bigl(X(a_i)Z_p(b_i)\bigr)_{y_i,x_i}.
$$

This is the tensor product of the single-site matrices in the indicated order, with
shift to the left of clock in each matrix product. For $n=0$ the single entry is the
empty product $1$. There is no separate scalar phase parameter. In the source's setting,
$p$ is the prime characteristic; the matrix definition uses the specified algebra and
does not separately require $p$ to be prime.

## Related topics

- [Finite-field error group with scalar phases](qudit-pauli-operators-over-a-finite-field.md)
- [Qubit Pauli operators as qudit Pauli operators](pauli-group-to-matrix-eq-qudit-pauli.md)
- [Wanted nice-error-basis theorem](qudit-pauli-nice-error-basis.md)
- [Wanted commutation theorem for the phased operators](qudit-pauli-commute-iff.md)

## Sources

- A. Ketkar, A. Klappenecker, S. Kumar and P. K. Sarvepalli, [Nonbinary stabilizer codes over finite fields](https://arxiv.org/abs/quant-ph/0508070v2), *IEEE Trans. Inform. Theory* 52 (2006), 4892–4914, §II (arXiv §2), the tensor-product notation before Corollary 4.
