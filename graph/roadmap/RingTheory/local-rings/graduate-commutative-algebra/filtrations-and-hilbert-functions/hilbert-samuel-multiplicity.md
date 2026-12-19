# Hilbert–Samuel multiplicity

Let $(R, \mathfrak m)$ be a Noetherian local ring of Krull dimension $d$, $I$ an
$\mathfrak m$-primary ideal and $M$ a finitely generated $R$-module. The *multiplicity* of $M$
with respect to $I$ is

$$
e(I; M) = \lim_{n \to \infty} \frac{d!\, \ell_R(M/I^n M)}{n^d},
$$

which exists because $n \mapsto \ell_R(M/I^nM)$ agrees for large $n$ with a polynomial
([The Hilbert–Samuel function is eventually polynomial](hilbert-samuel-polynomial.md)) whose
degree is $\dim M \le d$.
One writes $e(I) = e(I; R)$ and calls $e(R) = e(\mathfrak m)$ the multiplicity of $R$.

## Depends on

- [Length of a module](module-length.md)
- [The Hilbert–Samuel function is eventually polynomial](hilbert-samuel-polynomial.md)
- [Krull dimension of a commutative semiring](../../krull-dimension/krull-dimension.md)
- [Finitely generated module](../../../modules/finitely-generated-module.md)
- [Local ring](../../local-rings-and-residue-fields/local-ring.md)
- [Noetherian ring](../../../noetherian-and-artinian-rings/noetherian-ring.md)

## Proof depends on

None.

## Remarks

- $e(I; M)$ is a nonnegative integer, and $e(I; M) = 0$ exactly when $\dim M < \dim R$.
- $e(R) = \ell_R(R)$ when $R$ is Artinian, and $e(R) = 1$ when $R$ is regular; the ring $k[x, y]/(x^2, xy)$
  localized at $(x, y)$ has multiplicity $1$ without being regular.

## Sources

- C. Huneke, *Commutative Algebra III*, lecture notes taken by A. Banerjee, A. De Stefani and B. Stone, University of Kansas, 2011, Chapter 1 (Hilbert Functions and Multiplicities), Section 2 (Multiplicities), <https://home.adelphi.edu/~bstone/commalg-notes/commalg-3/algebra-notes-iii.pdf>, Definition, Remarks 9, 14 and 15, Example 9, and Theorem 7
  for the degree.
