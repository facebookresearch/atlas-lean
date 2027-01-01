# The Hermitian form on the polynomial model of the open-string Fock space

Let $D\ge1$, $p\in\mathbb R^D$ and $\alpha'>0$, and let $P$ be the [polynomial model](polynomial-model-of-the-open-string-fock-space.md) of the oscillators at momentum $p$: the complex polynomial ring in the variables $x_{m,\mu}$ with $m\ge1$ and $0\le\mu<D$, with the operators $\alpha_m^\mu$ of that page and the vacuum $1$. A *Hermitian form* on $P$ is a map $\langle\cdot,\cdot\rangle$ to $\mathbb C$ that is linear in the second and conjugate linear in the first argument, with $\langle\psi,\chi\rangle=\overline{\langle\chi,\psi\rangle}$.

1. There is exactly one Hermitian form on $P$ with $\langle1,1\rangle=1$ and

    $$
    \langle\alpha_m^\mu\psi,\chi\rangle=\langle\psi,\alpha_{-m}^\mu\chi\rangle\qquad\text{for all }m\in\mathbb Z,\ 0\le\mu<D,\ \psi,\chi\in P.
    $$

2. For a function $e$ from the pairs $(m,\mu)$, $m\ge1$, to $\mathbb N$ with finitely many values different from $0$ let $x^e=\prod_{m,\mu}x_{m,\mu}^{e(m,\mu)}=\prod_{m,\mu}(\alpha_{-m}^\mu)^{e(m,\mu)}1$. The basis $(x^e)$ of $P$ is orthogonal for this form, and

    $$
    \langle x^e,x^e\rangle=(-1)^{t(e)}\prod_{m,\mu}e(m,\mu)!\;m^{e(m,\mu)},\qquad t(e)=\sum_{m\ge1}e(m,0).
    $$

3. The form is nondegenerate: only $\psi=0$ satisfies $\langle\psi,\chi\rangle=0$ for all $\chi$. It is indefinite: the vacuum has $\langle1,1\rangle=+1$, and the single timelike mode has $\langle\alpha_{-1}^01,\alpha_{-1}^01\rangle=\langle x_{1,0},x_{1,0}\rangle=-1$. On the span of the $x^e$ with $t(e)=0$, the states without timelike oscillators, it is positive definite.
4. If $x^e$ and $x^{e'}$ have different levels $\sum_{m,\mu}m\,e(m,\mu)$, they are orthogonal, and only finitely many $x^e$ have a given level.

Every oscillator module at momentum $p$ that is spanned by products of the $\alpha_{-m}^\mu$, $m\ge1$, applied to a vacuum $v$ is isomorphic to $P$ by exactly one map that sends $v$ to $1$ and commutes with all $\alpha_m^\mu$. So the four items hold for it, with $v$ in place of $1$.

## Depends on

- [Polynomial model and uniqueness of the open-string Fock space](polynomial-model-of-the-open-string-fock-space.md)

## Proof depends on

- [Polynomial model and uniqueness of the open-string Fock space](polynomial-model-of-the-open-string-fock-space.md), for the operators as multiplications and derivatives, and for the last paragraph

## Related results

- [Covariant Fock space of the open bosonic string](covariant-open-string-fock-space.md), an application with $D\ge2$

## Expansion

The proof defines the form by the formula in item 2 and checks the adjoints on basis vectors. The momentum has to be real, as $\alpha_0^\mu$ is its own adjoint. A source check compares the normalization and the choice of the conjugate linear argument with the cited books.

## Sources

- V. G. Kac, A. K. Raina and N. Rozhkovskaya, *Bombay Lectures on Highest Weight Representations of Infinite Dimensional Lie Algebras*, 2nd edition, Advanced Series in Mathematical Physics 29, World Scientific, 2013, Lecture 2 (not read; unverified), for the contravariant form of the oscillator algebra, as background.
- M. B. Green, J. H. Schwarz and E. Witten, *Superstring Theory, Vol. 1: Introduction*, Cambridge University Press, 1987, Chapter 2 (not read; unverified), for the indefinite form of the covariant quantization, as background.

The statement in this form and its proof are derived here.
