# The Hilbert function and the length of a Sally component

Let $(A,\mathfrak m)$ be a Cohen–Macaulay local ring of positive dimension $d$ with infinite residue field $k=A/\mathfrak m$. Let $I$ be an $\mathfrak m$-primary ideal and $Q=(a_1,\ldots,a_d)$ a minimal reduction of $I$. Write $T=A[Qt]\subseteq R=A[It]$ for the Rees algebras in an indeterminate $t$, and $S=IR/IT$ for the graded Sally module. Let $\ell$ denote module length over the indicated ring. Use the Hilbert coefficients $e_i=e_i(I)$ in the signed binomial expansion of the eventual polynomial for $n\mapsto\ell_A(A/I^{n+1})$. For every integer $n\ge 0$,

$$
\ell_A(A/I^{n+1})=e_0\binom{n+d}{d}
-\bigl(e_0-\ell_A(A/I)\bigr)\binom{n+d-1}{d-1}-\ell_A(S_n).
$$

## Depends on

- [Cohen–Macaulay local ring](../../../local-rings/depth-and-regular-sequences/cohen-macaulay-local-ring.md)
- [Residue field of a local ring](../../../local-rings/local-rings-and-residue-fields/residue-field-local-ring.md)
- [Primary ideals and their specified radicals](../../../noetherian-and-artinian-rings/primary-decomposition/primary-ideal.md)
- [Reduction of an ideal](../reduction.md)
- [The graded Sally module of an ideal relative to a reduction](sally-module.md)
- [Hilbert coefficients in the signed binomial basis](signed-hilbert-coefficients.md)
- [Length of a module](../../../local-rings/graduate-commutative-algebra/filtrations-and-hilbert-functions/module-length.md)
- [Hilbert–Samuel function of a module over a Noetherian local ring](../../../local-rings/graduate-commutative-algebra/filtrations-and-hilbert-functions/hilbert-samuel-function.md)

## Proof depends on

- [Homogeneous components of the Sally module](homogeneous-pieces.md)
- [Additivity of length in a short exact sequence](../../../local-rings/length-of-modules/length-in-a-short-exact-sequence.md)
- [System of parameters of a Noetherian local ring](../../../local-rings/graduate-commutative-algebra/filtrations-and-hilbert-functions/system-of-parameters.md)
- [Hilbert–Samuel multiplicity](../../../local-rings/graduate-commutative-algebra/filtrations-and-hilbert-functions/hilbert-samuel-multiplicity.md)

## Expansion

Compute $\ell_A(A/Q^n)$ and $\ell_A(Q^n/IQ^n)$ using the regular sequence generating $Q$ and the equality $e_0=\ell_A(A/Q)$. Identify the kernels of the quotient maps out of $A/IQ^n$ to $A/I^{n+1}$ and $A/Q^n$, also when $n=0$.

## Sources

- Kazuho Ozeki, [*On the structure of Sally modules of rank one*](https://ring-theory-japan.com/ring/oldmeeting/2009/report2009/10Ozeki58-66.pdf), 2009 survey, setup on pp. 58 and 60; Proposition 3(2), p. 60, for all nonnegative indices.
- Shiro Goto, Koji Nishida and Kazuho Ozeki, [*The structure of Sally modules of rank one*](https://arxiv.org/pdf/0710.1178v1), arXiv:0710.1178v1, Proposition 2.2(2), p. 5.
- Shiro Goto, Koji Nishida and Kazuho Ozeki, [*Sally modules of rank one*](https://arxiv.org/pdf/0708.3426v1), arXiv:0708.3426v1, Proposition 2.2(2), pp. 6–7, the two exact sequences and the counts.
