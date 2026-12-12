# Goddard–Thorn no-ghost theorem

In the covariant Fock space of the free open bosonic string in $D$ dimensions, the Virasoro-physical states of intercept $a$ have no negative norm when $a=1$ and $D=26$, or $a\le1$ and $D\le25$, while negative-norm physical states occur for $D\ge27$ at $a=1$ and for every $D$ when $a>1$.

**The Fock representation.** Let $D\ge2$, $\eta=\mathrm{diag}(-1,1,\dots,1)$ on $\mathbb{R}^D$, and $\alpha'>0$. The oscillators $\alpha^\mu_m$, $m\in\mathbb{Z}\setminus\{0\}$, $\mu=0,\dots,D-1$, satisfy $[\alpha^\mu_m,\alpha^\nu_n]=m\,\eta^{\mu\nu}\delta_{m+n,0}$. For $p\in\mathbb{R}^D$ let $\mathcal{F}(p)$ be the complex vector space spanned by the vectors $\alpha^{\mu_1}_{-m_1}\cdots\alpha^{\mu_k}_{-m_k}|0;p\rangle$ with $k\ge0$ and $m_i>0$, where $\alpha^\mu_m|0;p\rangle=0$ for $m>0$, and put $\alpha^\mu_0=\sqrt{2\alpha'}\,p^\mu$. It carries a unique Hermitian form with $\langle0;p|0;p\rangle=1$ for which $\alpha^\mu_{-m}$ is the adjoint of $\alpha^\mu_m$; the form is nondegenerate and, because $\eta^{00}=-1$, indefinite. Define

$$
L_n=\frac12\sum_{m\in\mathbb{Z}}{:}\,\alpha_{n-m}\cdot\alpha_m\,{:}\;,\qquad L_0=\alpha'p^2+N,\qquad N=\sum_{m>0}\alpha_{-m}\cdot\alpha_m ,
$$

where $u\cdot v=\eta_{\mu\nu}u^\mu v^\nu$, $p^2=p\cdot p$, and normal ordering puts positive modes to the right. Then $L_n^\dagger=L_{-n}$ and the $L_n$ satisfy the bracket of the [Virasoro algebra](virasoro-algebra-universal-central-extension.md) with $c$ acting as $D$. For $a\in\mathbb{R}$ the space of **physical states** is

$$
\mathcal{P}_a(p)=\big\{\psi\in\mathcal{F}(p):\ L_n\psi=0\ \text{for all }n>0,\ (L_0-a)\psi=0\big\},
$$

which is nonzero only if $a-\alpha'p^2$ is a nonnegative integer, the level $N$ of its states. A subspace is **positive semidefinite** if $\langle\psi,\psi\rangle\ge0$ for all its vectors.

**Theorem.** Let $p\in\mathbb{R}^D$ with $p\ne0$.

1. If $D=26$ and $a=1$, then $\mathcal{P}_1(p)$ is positive semidefinite. Its null vectors are exactly its elements of the form $\sum_{n>0}L_{-n}\chi_n$ with $\chi_n\in\mathcal{F}(p)$, and the quotient by them is isometric to the level-$(1-\alpha'p^2)$ subspace of the positive-definite Fock space of $24$ transverse oscillator families, the space counted on [Closed String Oscillators](../../closed-string-oscillators.md) for each closed-string sector.
2. If $D\le25$ and $a\le1$, then $\mathcal{P}_a(p)$ is positive semidefinite.
3. If $D\ge27$, then for suitable $p\ne0$ (at level $2$, with $\alpha'p^2=-1$) the space $\mathcal{P}_1(p)$ contains a vector of negative norm.
4. If $a>1$, then for every $p$ with $\alpha'p^2=a-1$ the level-one state $e\cdot\alpha_{-1}|0;p\rangle$ with $e\cdot p=0$ and $e\cdot e<0$ lies in $\mathcal{P}_a(p)$ and has negative norm.

The hypothesis $p\ne0$ is needed: at $p=0$ and $a=1$ the state $\alpha^0_{-1}|0;0\rangle$ is physical with norm $-1$. The theorem concerns a representation of the Virasoro algebra on an indefinite Fock space; it is a consistency condition internal to the bosonic string model.

## Depends on

- [The Virasoro algebra is the universal central extension of the Witt algebra](virasoro-algebra-universal-central-extension.md)
- [Closed String Oscillators](../../closed-string-oscillators.md)

## Proof depends on

- [The Virasoro algebra is the universal central extension of the Witt algebra](virasoro-algebra-universal-central-extension.md)
- [Closed String Oscillators](../../closed-string-oscillators.md)

## Expansion

The node needs planned pages for its objects before its clauses become tasks: the oscillator Fock space $\mathcal{F}(p)$ with its indefinite Hermitian form; the theorem that the normal-ordered $L_n$ represent the Virasoro algebra with central charge $D$; the definitions of physical, spurious and null states; and the Del Giudice–Di Vecchia–Fubini (DDF) operators, which generate the transverse states. The proofs in the sources use either the DDF construction together with a light-cone decomposition of $\mathcal{F}(p)$ (Goddard–Thorn) or the Kac determinant of Verma modules of the Virasoro algebra. A good expansion splits the node into clause 1 (with the DDF isomorphism onto the transverse Fock space as its own page), clause 2, the explicit level-two ghost of clause 3, and the elementary clause 4.

## Sources

- P. Goddard and C. B. Thorn, "Compatibility of the dual Pomeron with unitarity and the absence of ghosts in the dual resonance model", *Physics Letters B* 40 (1972), 235–238.
- R. C. Brower, "Spectrum-generating algebra and no-ghost theorem for the dual model", *Physical Review D* 6 (1972), 1655–1662.
- M. B. Green, J. H. Schwarz and E. Witten, *Superstring Theory, Vol. 1: Introduction*, Cambridge University Press, 1987, Chapter 2.
- J. Polchinski, *String Theory, Vol. I: An Introduction to the Bosonic String*, Cambridge University Press, 1998, Chapter 4.
- R. Penrose, *The Road to Reality: A Complete Guide to the Laws of the Universe*, Jonathan Cape, London, 2004, Chapter 31, §§31.5–31.7.
