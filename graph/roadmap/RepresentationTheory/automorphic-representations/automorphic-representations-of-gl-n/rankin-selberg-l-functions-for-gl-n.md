# Rankin–Selberg L-functions for GLₙ × GLₘ

This node is still to be broken down. It covers the Rankin–Selberg theory of Jacquet, Piatetski-Shapiro
and Shalika for pairs of cuspidal automorphic representations of $\mathrm{GL}_n(\mathbb{A})$ and
$\mathrm{GL}_m(\mathbb{A})$ over a number field $k$, globally and at the places that the
[non-archimedean local theory](../../reductive-groups-over-local-fields/representations-of-p-adic-gl-n/l-and-epsilon-factors-of-pairs.md)
does not treat.

- **Global Eulerian integrals.** For cusp forms $\varphi \in \pi$, $\varphi' \in \pi'$ and $m < n$ the
  integrals $I(s, \varphi, \varphi')$ of $\varphi$ projected to the mirabolic subgroup against $\varphi'$, and for
  $m = n$ the integrals $I(s, \varphi, \varphi', \Phi)$ against the Eisenstein series $E(g, \Phi, s)$ built from a
  Schwartz–Bruhat function $\Phi$ on $\mathbb{A}^n$; their convergence, meromorphy and poles, their
  functional equations, and their unfolding, through the
  [Fourier expansion](whittaker-fourier-expansion.md), into Euler products of local integrals of Whittaker
  functions.
- **The unramified computation.** For unramified $\pi_v$, $\pi'_v$ and $\psi_v$, the local integral of the
  normalized spherical Whittaker functions equals $L(s, \pi_v \times \pi'_v) = \det(1 - q_v^{-s} A_{\pi_v} \otimes A_{\pi'_v})^{-1}$,
  with $A_{\pi_v}$ the Satake parameters, and $\varepsilon(s, \pi_v \times \pi'_v, \psi_v) = 1$.
- **Archimedean theory.** Convergence of the local integrals for $\operatorname{Re} s \gg 0$ and, for unitary
  generic representations, for $\operatorname{Re} s \ge 1$ at every place; meromorphic continuation, local
  functional equations and the archimedean $L$-factors defined through the Langlands parameters.
- **Local factors at the removed places.** For unitary generic $\pi_v$, $\pi'_v$, the local factor
  $L(s, \pi_v \times \pi'_v)$ is $P_v(q_v^{-s})^{-1}$ for a polynomial with $P_v(0) = 1$ at a finite place and a product of
  $\Gamma$-factors at an infinite place, hence never zero, and it has no pole in $\operatorname{Re} s \ge 1$: at a finite place,
  and at an infinite place when $m = n$ or $m = n - 1$, it is a finite sum of local integrals that converge there
  (Cogdell, Theorem 8.5); for lower ranks at an infinite place one uses instead that for each $s_1$ some
  normalized local integral is non-zero at $s_1$ (Cogdell, Corollary 8.3.2), a uniform finite sum of ordinary
  integrals not being known.
- **Global $L$-functions.** For cuspidal $\pi$, $\pi'$ the completed $L$-function is the product over all places,
  archimedean ones included, $L(s, \pi \times \pi') = \prod_v L(s, \pi_v \times \pi'_v)$, and
  $\varepsilon(s, \pi \times \pi') = \prod_v \varepsilon(s, \pi_v \times \pi'_v, \psi_v)$, independent of $\psi$. For unitary cuspidal
  $\pi$, $\pi'$, the partial product $L^S(s, \pi \times \pi')$ over the places outside a finite set $S$ converges
  absolutely for $\operatorname{Re} s > 1$, and does not vanish there (on $\operatorname{Re} s = 1$ it need not converge: for $n = m = 1$
  and trivial characters it is a partial Dedekind zeta function, with a pole at $s = 1$). If $m < n$,
  $L(s, \pi \times \pi')$ is entire, bounded in vertical strips and satisfies
  $L(s, \pi \times \pi') = \varepsilon(s, \pi \times \pi') L(1 - s, \tilde\pi \times \tilde\pi')$. If $m = n$, it is meromorphic, with
  simple poles exactly at the points $s = i\sigma$ and $s = 1 + i\sigma$, $\sigma \in \mathbb{R}$, such that
  $\tilde\pi \simeq \pi' \otimes \lvert \det \rvert^{i\sigma}$, and entire if there is no such $\sigma$; it is bounded in vertical strips
  away from its poles and satisfies the same functional equation. In particular $L(s, \pi \times \tilde\pi)$ has a
  simple pole at $s = 1$, and so does $L^S(s, \pi \times \tilde\pi)$.
- **Non-vanishing on the line $\operatorname{Re} s = 1$** (Shahidi). For unitary cuspidal $\pi$, $\pi'$ and a finite set $S$ of places
  containing the archimedean places and those where $\pi$ or $\pi'$ ramifies, the partial
  $L$-function $L^S(s, \pi \times \pi')$ does not vanish on $\operatorname{Re} s = 1$, except that it has a pole at the points
  $1 + i\sigma$ with $\tilde\pi \simeq \pi' \otimes \lvert \det \rvert^{i\sigma}$.

## Expansion

- **Global integrals and unfolding.** The equal-rank pages give the mirabolic Eisenstein series, the global integral, and its Euler product in the initial right half-plane. The analytic theory still requires the continuation, pole bounds and functional equation of the mirabolic series via adelic Poisson summation, and the continuation, possible simple poles and functional equation of the equal-rank global integrals. For general $m<n$, give the mirabolic projection and global integral, prove its absolute convergence and entireness and its functional equation, and unfold it through the Whittaker expansion into local integrals. Check the hypotheses against the original papers of Jacquet–Piatetski-Shapiro–Shalika (1983) and Jacquet–Shalika (1981).
- **Unramified factors.** The spherical integral page computes the determinant, using $1_{\mathcal O_v^n}$ when $m=n$. In the equal-rank Iwasawa decomposition $h=u\operatorname{diag}(\varpi^{j_1},\ldots,\varpi^{j_n})\kappa$, the last row of $u$ is $e_n$ and $\kappa\in\mathrm{GL}_n(\mathcal O_v)$ preserves the lattice. Thus the test function cuts the dominant diagonal exponents down to $j_1\ge\cdots\ge j_n\ge 0$. The identification of the determinant with the normalized local $L$-factor and the calculation $\varepsilon(s,\pi_v\times\pi'_v,\psi_v)=1$ still require separate statements and arguments (Cogdell, Lecture 7, Theorem 7.1 and Corollary 7.1.1).
- **Archimedean integrals and removed local factors.** Give the factors from the tensor product of the local Langlands parameters, the convergence estimates in a right half-plane and for unitary generic data on $\operatorname{Re}s\ge 1$, the meromorphic continuation, and the local functional equations. For every $s_1\in\mathbb C$ and all ranks, give the pointwise non-vanishing result for normalized local integrals (Cogdell, Corollary 8.3.2), and separate it from the finite-sum identity with ordinary integrals, available at archimedean places only for $m=n$ or $m=n-1$ (Theorem 8.5, p. 66). Check the archimedean hypotheses against Jacquet (2009). Explain why the removed local factors are zero-free, using the reciprocal polynomial at finite places and the gamma factors at infinite places, and why they have no poles on $\operatorname{Re}s\ge 1$: use finite sums of convergent integrals at finite places and in the two archimedean ranks just named, and a normalized integral nonzero at the point in the other archimedean ranks. A uniform finite sum of ordinary integrals is not known in those lower archimedean ranks.
- **Completed and partial global functions.** Give the all-place Euler products for $L$ and $\varepsilon$, the independence of the latter from $\psi$, and absolute convergence and non-vanishing of $L^S$ on $\operatorname{Re}s>1$. Keep the boundary distinction: a partial Dedekind zeta function from two trivial rank-one characters need not converge at $s=1$. Use pointwise non-vanishing of the normalized local integrals and the global unfolding to detect the poles of the completed function (Cogdell, Lecture 9, §§2–4). Give entireness for $m<n$, the precise equal-rank simple poles at $i\sigma$ and $1+i\sigma$ when $\tilde\pi\simeq\pi'\otimes|\det|^{i\sigma}$, entireness in the absence of such a twist, the completed functional equation, and the simple pole at $1$ for both the completed and partial products of a pair with its contragredient.
- **Vertical-strip bounds.** For $m=n$ and $m=n-1$, give the finite-sum expression of the completed function by global integrals of cusp forms and the bounds on those integrals in strips of finite width away from poles (Cogdell, Lecture 9, §5, pp. 72–73). For $m<n-1$, retain Cogdell’s report of the Gelbart–Shahidi bound (p. 73). The graph argument specializes their conditional result to $\mathrm{GL}_{n+m}$ with Levi $\mathrm{GL}_n\times\mathrm{GL}_m$ and inducing data $\pi\otimes\tilde\pi'$. Its condition (5.1) concerns the normalized local intertwining operators at every place; the existing page verifies the finite places, not the archimedean ones.
- **Shahidi’s non-vanishing on the boundary.** For the upper parabolic of $\mathrm{GL}_{n+m}$ with inducing data $\pi\otimes\tilde\pi'$, identify the dual Levi action $X\mapsto aXb^{-1}$ with $r=\rho_n\otimes\tilde\rho_m$ and hence its $L$-function with $L(z,\pi\times\pi')$. Factor the non-degenerate Whittaker Fourier coefficient, not the constant term, as the product of local Whittaker values at the places of $S$ times $L^S(1+(n+m)u,\pi\times\pi')^{-1}$. Give the nonzero continued local Whittaker functionals at the places in $S$ (Shahidi, Propositions 3.1–3.2, pp. 332–333) and the Casselman–Shalika normalization for the induced spherical sections outside $S$. Use the holomorphy of the Eisenstein series on the imaginary axis and compactness of the unipotent adelic quotient to obtain holomorphy of the coefficient there. The shift $z=1+(n+m)u$ then excludes zeros on $\operatorname{Re}z=1$, but does not exclude the equal-rank twist poles at $1+i\sigma$ (Shahidi, §2.3 and Theorems 5.1–5.2; Jacquet–Shalika II, §3.7).

## Depends on


- [Fourier expansion and global Whittaker models of cusp forms on GLₙ](whittaker-fourier-expansion.md), for Whittaker functions and the genericity of local components
- [L- and ε-factors of pairs for GLₙ and of Weil–Deligne representations](../../reductive-groups-over-local-fields/representations-of-p-adic-gl-n/l-and-epsilon-factors-of-pairs.md), for the local factors at the finite places
- [Whittaker models for GLₙ over archimedean fields](archimedean-whittaker-models-for-gl-n.md), for Whittaker models at the infinite places
- [Eisenstein series and their meromorphic continuation](../automorphic-forms-on-reductive-groups/eisenstein-series.md), for the Eisenstein series used when $m = n$
- [Rapid decay of cusp forms](../automorphic-forms-on-reductive-groups/rapid-decay-of-cusp-forms.md), for the convergence of the global integrals
- [Poisson summation formula for adeles](../../../NumberTheory/algebraic-number-theory/adeles-class-field-theory/adelic-poisson-summation.md), for the functional equation of the mirabolic Eisenstein series $E(g, \Phi, s)$ used when $m = n$ (Cogdell, Proposition 5.4)
- [Weil groups of local fields and the archimedean local Langlands correspondence for GLₙ](../../reductive-groups-over-local-fields/weil-groups-and-the-archimedean-local-langlands-correspondence.md), for the archimedean local Langlands correspondence for $\mathrm{GL}_n$ and the $\Gamma$-factors of pairs of Langlands parameters, for the archimedean $L$-factors of the statement (Cogdell, Lecture 8, §§1–2)
- [The mirabolic Eisenstein series of a Schwartz–Bruhat function](mirabolic-schwartz-eisenstein-series.md)
- [The equal-rank global Rankin–Selberg integral](rankin-selberg-equal-rank-integral.md)

## Proof depends on


- [Fourier expansion and global Whittaker models of cusp forms on GLₙ](whittaker-fourier-expansion.md), for the unfolding of the global integrals into Euler products of local Whittaker integrals, through the global Whittaker expansion and the factorization of global Whittaker functions
- [L- and ε-factors of pairs for GLₙ and of Weil–Deligne representations](../../reductive-groups-over-local-fields/representations-of-p-adic-gl-n/l-and-epsilon-factors-of-pairs.md), for the local generators and local functional equations at the finite places
- [Rapid decay of cusp forms](../automorphic-forms-on-reductive-groups/rapid-decay-of-cusp-forms.md), for the convergence of the global integrals
- [Poisson summation formula for adeles](../../../NumberTheory/algebraic-number-theory/adeles-class-field-theory/adelic-poisson-summation.md), for the functional equation of the mirabolic Eisenstein series $E(g, \Phi, s)$ when $m = n$
- [Eisenstein series and their meromorphic continuation](../automorphic-forms-on-reductive-groups/eisenstein-series.md), for the holomorphy of Eisenstein series on the imaginary axis, used in the non-vanishing on $\operatorname{Re} s = 1$
- [Compactness of adelic quotients of unipotent groups](../automorphic-forms-on-reductive-groups/compactness-of-unipotent-adelic-quotients.md), for the compactness of $N(k) \backslash N(\mathbb{A})$, through which the holomorphy of the Eisenstein series passes to its Whittaker coefficient (Shahidi, p. 352)
- [Whittaker models for GLₙ over archimedean fields](archimedean-whittaker-models-for-gl-n.md), for the Whittaker model of the contragredient, $W \mapsto W(w_n\, {}^t g^{-1})$, in the archimedean local functional equations
- [Shintani's formula for spherical Whittaker functions of GLₙ](../../reductive-groups-over-local-fields/representations-of-p-adic-gl-n/shintani-formula-for-spherical-whittaker-functions.md), for Shintani's formula for the normalized spherical Whittaker functions of $\mathrm{GL}_n$ (Shintani; Casselman–Shalika), with $W(1) = 1$, and the Cauchy identity for products of Schur polynomials, for the unramified computation (Cogdell, Lecture 7)
- [Boundedness in vertical strips of Langlands–Shahidi L-functions](../gelbart-shahidi-boundedness-in-vertical-strips.md), for the boundedness in vertical strips of $L(s, \pi \times \pi')$ when $m < n - 1$, where the finite-sum argument does not apply (Cogdell, Lecture 9, §5, p. 73): its conditional theorem, whose case of pairs, through the Levi subgroup $\mathrm{GL}_n \times \mathrm{GL}_m$ of $\mathrm{GL}_{n+m}$ and $\pi \otimes \tilde\pi'$, gives the bound once (5.1) holds for these data; the verification there covers the finite places only, the archimedean verification remaining, and the unconditional bound is cited from Cogdell's report
- [Euler product of the equal-rank Rankin–Selberg integral](rankin-selberg-equal-rank-unfolding.md)
- [Evaluation of the spherical Rankin–Selberg integral](rankin-selberg-spherical-integral.md)

## Sources

- J. W. Cogdell, "Lectures on L-functions, converse theorems, and functoriality for GL_n", in
  *Lectures on Automorphic L-functions*, Fields Institute Monographs 20, American Mathematical Society,
  2004; author's version <https://people.math.osu.edu/cogdell.1/fields-www.pdf>: Lecture 5 (Propositions
  5.1–5.5: the global integrals for $m < n$ and $m = n$, the mirabolic Eisenstein series), Lecture 6
  (Propositions 6.1–6.7: the non-archimedean local theory, including convergence for $\operatorname{Re} s \ge 1$ in
  Proposition 6.2 (i)), Lecture 7 (Theorem 7.1, Corollaries 7.1.1 and 7.1.2: the unramified computation),
  Lecture 8 (Propositions 8.1–8.3, Theorems 8.1–8.4: the archimedean theory; Theorem 8.5, p. 66, finite sums
  of integrals for $m = n$ or $m = n - 1$, and Corollary 8.3.2, non-zero normalized integrals), Lecture 9 (Definition 9.1, the
  completed $L$-function over all places; Theorems 9.1 and 9.2, the global $L$-functions, with the simple
  poles of Theorem 9.2 (i); §5, boundedness in vertical strips, with Gelbart and Shahidi, J. Amer. Math. Soc.
  14 (2001); §7, the local factors at the places of $S$: never zero, and without poles in $\operatorname{Re} s \ge 1$).
- H. Jacquet and J. A. Shalika, "On Euler products and the classification of automorphic representations
  I", Amer. J. Math. 103 (1981), 499–558, <https://doi.org/10.2307/2374103>: Theorem (5.3) (absolute
  convergence and non-vanishing of the partial Euler product for unitary cuspidal $\pi$, $\pi'$ in $\operatorname{Re} s > 1$).
- F. Shahidi, "On certain L-functions", Amer. J. Math. 103 (1981), 297–355:
  §2.3, pp. 324–325 (for the upper parabolic of $\mathrm{GL}_{n+m}$, $\pi = \pi_1 \otimes \tilde\pi_2$ on the Levi
  subgroup and $r = \rho_n \otimes \tilde\rho_m$, with $L(s, \pi, r) = L(s, \pi_1 \times \pi_2)$), and §5, Theorem 5.1,
  pp. 351–352 (the non-degenerate Fourier coefficient of the Eisenstein series and the non-vanishing on the line), and
  Theorem 5.2, p. 353 (the case of $\mathrm{GL}_n \times \mathrm{GL}_m$).
- H. Jacquet and J. A. Shalika, "On Euler products and the classification of automorphic forms II", Amer. J.
  Math. 103 (1981), 777–815: §3.7, p. 804 (non-vanishing on $\operatorname{Re} s = 1$ away from the poles, attributed to
  F. Shahidi, "On certain L-functions", Amer. J. Math. 103 (1981), 297–355).
