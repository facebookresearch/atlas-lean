# Sum of element orders of a dihedral group

For $n\ge1$ let $C_n$ be the cyclic group of order $n$ and $D_n$ the dihedral group of order $2n$. Then

$$
\psi(D_n)=\psi(C_n)+2n .
$$

If $p$ is an odd prime, this gives

$$
\psi(D_p)=p^2+p+1,\qquad\sigma(D_p)=\frac{p^2+p+1}{4p^2}\le\frac{13}{36},
$$

with equality only for $p=3$, that is, for $D_3\cong S_3$ with $\psi(S_3)=13$.

## Expansion

The formulas are derived here. A good expansion adds the Lean proof: the $n$ rotations form a cyclic group of order $n$, and each of the $n$ reflections has order $2$.

## Depends on

- [Sum of element orders](../sum-of-element-orders.md)
- [Normalization by the square of the group order](../square-normalized-sum.md)
- [Dihedral group](../../../group-basics/products-and-standard-examples/dihedral-group.md)

## Proof depends on

- [Cyclic prime-power formula](../cyclic-prime-power-formula.md)

## Sources

- J. S. Milne, *Group Theory*, version 4.01 (2025), <https://www.jmilne.org/math/CourseNotes/GT.pdf>, Example 1.17, for the dihedral groups. The formulas are derived here.
- M. Tărnăuceanu, *Detecting structural properties of finite groups by the sum of element orders*, [arXiv:1904.03340](https://arxiv.org/abs/1904.03340), introduction, for the function $\sigma$, denoted $\psi''$ there (not read; unverified).
