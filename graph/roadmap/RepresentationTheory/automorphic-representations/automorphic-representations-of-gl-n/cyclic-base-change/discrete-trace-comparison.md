# Discrete trace comparison for cyclic base change

Let $E/F$ be a cyclic extension of number fields of prime degree $\ell$, with generator $\sigma$.
Let $G=\mathrm{GL}_n$, $n\ge 1$. Let $f$ on $G(\mathbb A_F)$ and $\phi$ on $G(\mathbb A_E)$ be
associated Hecke test functions: their ordinary and $\sigma$-twisted orbital integrals match by the
norm, with vanishing on regular classes that are not norms. Let $\mu$ be a unitary character of the
diagonal positive reals in the archimedean ideles of $F$, viewed as scalar matrices, and put
$\mu_E=\mu\circ N_{E/F}$ on the corresponding subgroup for $E$.

For $K=F,E$, set $\mu_F=\mu$, $u_F=1$, $u_E=\sigma$. For $t\ge 0$ and a test function $h$ on
$G(\mathbb A_K)$ write

$$
D_K(h)=\sum_M \frac{|W_0^M|}{|W_0^G|}
\sum_{s\in W(\mathfrak a_M)_{\mathrm{reg}}}
\frac{\operatorname{tr}\bigl(M(s,0)u_K\rho_{Q,t,\mu_K}(0,h)\bigr)}
{|\det(s-1\mid\mathfrak a_M^G)|}.
$$

Here $M$ runs over Levi subgroups containing the fixed minimal Levi, $W_0^M$ and $W_0^G$ are their
respective Weyl groups relative to it, and $Q$ is a parabolic with Levi $M$. The inner sum uses
the Weyl elements acting on the real split space $\mathfrak a_M$ for which $s-1$ is invertible
modulo the split space of $G$, that is, on $\mathfrak a_M^G$. The operator $M(s,0)$ is the global
intertwiner at zero. The action $\rho_{Q,t,\mu_K}(0,h)$ is induced at zero from the discrete
automorphic data on $M$ with the specified central action and norm $t$ of the imaginary part of the
archimedean infinitesimal character. On the $E$ side $u_E$ acts by Galois translation.

**Identity.** For each $t$ and $\mu$ as above,

$$
D_F(f)=\ell\,D_E(\phi).
$$

## Expansion

Separate the norm-one identity (17.7) from the transformation in the split center giving (17.8).
Include the change of Haar measure $da'=\ell\,da$ there. The resulting identity is between sums
over Levi subgroups, not just the traces on cusp forms.

## Depends on

- [The twisted trace formula and the fundamental lemma for cyclic base change of GLₙ](../twisted-trace-formula-and-fundamental-lemma-for-base-change.md), for the twisted discrete terms and association of test functions
- [Arthur–Selberg invariant trace formula](../../trace-formula-shimura-and-global-langlands/arthur-selberg-invariant-trace-formula.md), for the ordinary discrete terms
- [Eisenstein series and their meromorphic continuation](../../automorphic-forms-on-reductive-groups/eisenstein-series.md), for the induced representations and intertwining operators

## Proof depends on

- [Spectral comparison of Arthur and Clozel](spectral-comparison.md), for the equality of discrete coefficients in Theorem B(ii) used in (17.7)

## Sources

- J. Arthur and L. Clozel, *Simple Algebras, Base Change, and the Advanced Theory of the Trace Formula*,
  Annals of Mathematics Studies 120, Princeton University Press, 1989,
  <https://www.claymath.org/library/cw/arthur/pdf/30.pdf>, Chapter 1, §3, p. 20; Chapter 2, §9,
  (9.2)–(9.3), pp. 131–132, §17, (17.7)–(17.8), pp. 197–198; Chapter 3, §4, pp. 202–203,
  especially the two expressions (4.1) and (4.2) on p. 203.
