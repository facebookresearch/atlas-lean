# Generating degree bound independent of the number of matrices

Let $K$ be a field of characteristic zero and $n,m\ge1$ integers. Let $R(n,m)$ be the ring of polynomial invariants of $m$ matrices $X_i$ of size $n\times n$ over $K$ under the simultaneous substitutions $X_i\mapsto AX_iB^{-1}$ for $A,B\in\mathrm{SL}_n(K)$. Write $\beta(n,m)$ for the least nonnegative degree bound on homogeneous generators of $R(n,m)$ as a $K$-algebra, using total degree in the matrix entries.

Then

$$\beta(n,m)\le n^6.$$

## Depends on

- [Characteristic of a field](../../../../FieldTheory/extensions-and-closure/algebraic-extensions-and-degree/characteristic-and-prime-subfield.md)
- [Least generating degree for matrix semi-invariants](least-generating-degree.md)

## Proof depends on

- [Generating degree bound depending on the number of matrices](generating-degree-with-tuple-length.md), applied to $n^2$ matrices.
- The transfer to arbitrary tuple length uses Weyl’s polarization theorem in the form recalled by Derksen and Makam between Theorem 1.2 and Corollary 1.3 (p. 46).

## Expansion

Formalize the transfer of a generating degree bound from $n^2$ copies of the matrix space to any number of copies in characteristic zero. For fewer copies track restriction by setting surplus matrices to zero; for more copies track preservation of total degree under polarization. This is a statement about algebra generators, not just their common zeros.

## Sources

- Harm Derksen and Visu Makam, [*Polynomial degree bounds for matrix semi-invariants*](https://doi.org/10.1016/j.aim.2017.01.018), *Advances in Mathematics* **310** (2017), 44–63, [journal copy on Derksen’s website](https://hderksen.sites.northeastern.edu/files/2020/12/A.I.a.54.pdf), §1.1, Definition 1.1, p. 45; Theorem 1.2, the intervening polarization argument and Corollary 1.3, p. 46.
- Harm Derksen and Visu Makam, [*Polynomial degree bounds for matrix semi-invariants*](https://arxiv.org/pdf/1512.03393v1), arXiv:1512.03393v1 (10 December 2015), §1.1, pp. 1–2, in particular Corollary 1.3 on p. 2.
