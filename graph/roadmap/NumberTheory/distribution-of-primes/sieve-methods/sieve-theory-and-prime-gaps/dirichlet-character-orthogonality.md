# Orthogonality of Dirichlet characters at a unit

Let $q$ be a positive integer and let $e$ be the exponent of the unit group
$U=(\mathbb Z/q\mathbb Z)^\times$. Let $R$ be an integral domain containing a
primitive $e$th root of unity, and suppose that the group of $e$th roots of
unity in $R$ is cyclic.

For $a\in U$ and any $b\in\mathbb Z/q\mathbb Z$,

$$
\sum_{\chi}\chi(a^{-1})\chi(b)=
\begin{cases}
\varphi(q)\,1_R & \text{if }a=b,\\
0 & \text{if }a\ne b.
\end{cases}
$$

Here $\varphi(q)=|U|$ and the sum runs over all Dirichlet characters modulo
$q$ with values in $R$, that is, homomorphisms $U\to R^\times$ extended by
zero on nonunits. The case $q=1$ includes just the trivial character.

## Sources

- The Mathlib community, *Mathlib* at revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, `Mathlib.NumberTheory.DirichletCharacter.Orthogonality`, `DirichletCharacter.sum_char_inv_mul_char_eq`.
