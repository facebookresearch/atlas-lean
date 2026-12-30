# Spectral formula for a reversible rate matrix

Let $Q$ be a real rate matrix on a finite nonempty set: its off-diagonal
entries are nonnegative and its row sums are zero. Let $\pi$ be a strictly
positive probability vector in [detailed balance](is-detailed-balance.md)
with $Q$. Put $D=\operatorname{diag}(\pi)$.
Then $S=D^{1/2}QD^{-1/2}$ is real symmetric. There is a real orthogonal
$U$ and a real diagonal $\Lambda$ with $S=U\Lambda U^\top$, and the
[transition function](../the-transition-semigroup-of-a-finite-continuous/ctmc-transition.md) satisfies

$$e^{tQ}=D^{-1/2}Ue^{t\Lambda}U^\top D^{1/2}\qquad(t\ge0).$$

All eigenvalues are nonpositive. No irreducibility is required; the zero
eigenvalue need not be simple. At $t=0$ the formula is the identity.
For the four-state Jukes–Cantor matrix with off-diagonal rate $\alpha\ge0$,
it gives $P_{ii}(t)=1/4+3e^{-4\alpha t}/4$ and
$P_{ij}(t)=(1-e^{-4\alpha t})/4$ for $i\ne j$.
For $\alpha=0$ all four eigenvalues are zero.

## Depends on

- [Rate matrix](../rate-matrices-of-finite-continuous-time-markov-c/is-rate-matrix.md)
- [Detailed balance](is-detailed-balance.md)
- [Finite transition function](../the-transition-semigroup-of-a-finite-continuous/ctmc-transition.md)

## Proof depends on

- [Uniformization of a rate matrix](../rate-matrices-of-finite-continuous-time-markov-c/add-smul-one-nonneg.md)
- [Rate matrix annihilates the constant vector](../rate-matrices-of-finite-continuous-time-markov-c/mul-vec-one.md)
- [Spectral representation of a reversible transition matrix](../../mixing-times-and-card-shuffling/mixing-time-bounds/spectral-bounds-on-mixing-times/spectral-representation-of-a-reversible-transition-matrix.md)
- [Spectral theorem for Hermitian matrices](../../../../LinearAlgebra/eigenvalues-and-canonical-forms/canonical-and-normal-forms-of-matrices/spectral-theorem-for-hermitian-matrices.md)
- [Intertwining passes to the exponential](../../../../LinearAlgebra/determinants-and-matrix-identities/matrix-exponential/exp-mul-eq-mul-exp-of-mul-eq.md)
- [The form of a reversible generator is $-\langle f, Qg \rangle_m$](../../dirichlet-forms/form-eq-neg-sum-mul-mul-vec.md)
- [The form of a sub-Markovian generator is nonnegative](../../dirichlet-forms/form-self-nonneg.md)
- [The Jukes–Cantor transition matrix is the matrix exponential of the rate matrix](../../../../Biology/phylogenetics/substitution-models/jukes-cantor-model/jc-prob-eq-exp.md)

## Background

- [GTR rate matrices](../../../../Biology/phylogenetics/substitution-models/time-reversible-nucleotide-substitution-models/is-rate-matrix-gtr-rate.md)

## Expansion

The missing intermediate results, each to become a page of its own:

1. The case $Q=0$: the formula holds with $U=I$ and $\Lambda=0$.
2. Uniformization: for $Q\ne0$ and $r=\max_x(-Q(x,x))$, the matrix $I+Q/r$ is stochastic and
   in detailed balance with $\pi$ (related pages:
   [uniformization](../rate-matrices-of-finite-continuous-time-markov-c/add-smul-one-nonneg.md),
   [$Q\mathbf 1=0$](../rate-matrices-of-finite-continuous-time-markov-c/mul-vec-one.md)).
3. Symmetrization: $S$ is real symmetric and $S=U\Lambda U^\top$ with $U$ real orthogonal and
   $\Lambda$ real diagonal (related pages:
   [spectral representation of a reversible transition matrix](../../mixing-times-and-card-shuffling/mixing-time-bounds/spectral-bounds-on-mixing-times/spectral-representation-of-a-reversible-transition-matrix.md),
   [spectral theorem for Hermitian matrices](../../../../LinearAlgebra/eigenvalues-and-canonical-forms/canonical-and-normal-forms-of-matrices/spectral-theorem-for-hermitian-matrices.md)).
4. The exponential step: $S=U\Lambda U^\top$ gives
   $e^{tQ}=D^{-1/2}Ue^{t\Lambda}U^\top D^{1/2}$ for $t\ge0$ (related page:
   [intertwining passes to the exponential](../../../../LinearAlgebra/determinants-and-matrix-identities/matrix-exponential/exp-mul-eq-mul-exp-of-mul-eq.md)).
5. The sign of the eigenvalues: every eigenvalue of $S$ is nonpositive (related pages:
   [the form of a reversible generator](../../dirichlet-forms/form-eq-neg-sum-mul-mul-vec.md),
   [its nonnegativity](../../dirichlet-forms/form-self-nonneg.md)).
6. The Jukes–Cantor case, with substitution rate $\mu=3\alpha$ (related page:
   [the Jukes–Cantor exponential](../../../../Biology/phylogenetics/substitution-models/jukes-cantor-model/jc-prob-eq-exp.md)).

## Remarks

The source's claims beyond the statement above. Levin and Peres write a rate matrix $Q$ with
$r=\max_x(-Q(x,x))>0$ as $r(P-I)$ for a stochastic matrix $P$, identify the transition
function with $e^{tQ}$ ((20.6), Section 20.1, p. 281), and note that an eigenfunction of $P$
with eigenvalue $\lambda$ is one of $Q$ with eigenvalue $-r(1-\lambda)$ and one of $e^{tQ}$ with
eigenvalue $e^{-r(1-\lambda)t}$ ((20.8), p. 281). For a reversible transition matrix they
represent $P^t$ through the symmetric matrix $D^{1/2}PD^{-1/2}$ (Lemma 12.2 and its proof,
pp. 161–162), and every eigenvalue of a transition matrix has modulus at most $1$
(Lemma 12.1 (i), p. 161).

## Sources

- D. A. Levin and Y. Peres, with contributions by E. L. Wilmer, *Markov Chains and Mixing Times*, 2nd ed., American Mathematical Society, 2017, Section 12.1, Lemmas 12.1 and 12.2, pp. 161–162; Section 20.1, pp. 280–281.
- C. Moler and C. Van Loan, "Nineteen dubious ways to compute the exponential of a matrix, twenty-five years later", SIAM Review 45 (2003), 3–49 (not read; unverified), eigenvector methods.
