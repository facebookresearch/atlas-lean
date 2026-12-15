# Subag's top-energy near-orthogonal exhaustion

For energies between the ground-state and threshold levels, a fixed top-energy window and any fixed neighborhood of zero overlap capture the full second moment asymptotically.

Let $p\ge3$, let $\operatorname{Crt}_N(u)=\operatorname{Crt}_N(({-\infty},u))$, and abbreviate

$$
[\operatorname{Crt}_N(B)]_2^\rho
=[\operatorname{Crt}_N(B,(-\rho,\rho))]_2.
$$

**Lemma (Subag, 2017, Lemma 20).** If $u\in(-E_0(p),-E_\infty(p))$, $\rho\in(0,1)$, and $\varepsilon>0$, then

$$
\lim_{N\to\infty}
\frac{\mathbb E[[\operatorname{Crt}_N((u-\varepsilon,u))]_2^\rho]}
{\mathbb E[\operatorname{Crt}_N(u)^2]}=1.
$$

The proof uses Subag's identity (8.3), with $\mathfrak S$ as defined in [Subag's local first-moment asymptotic](subag-local-first-moment-asymptotic.md):

$$
\Theta_p'(u)=-(\mathfrak S(u)+u)>0
\qquad(u<-E_\infty(p)).
$$

## Depends on

- [Pure spherical p-spin Hamiltonian and critical-point counters](../pure-spherical-p-spin-hamiltonian.md): the one- and two-point critical-point counters
- [Auffinger–Ben Arous–Černý annealed complexity of spherical p-spin glasses](../auffinger-ben-arous-cerny-annealed-complexity.md): $E_0(p)$, $E_\infty(p)$, and $\Theta_p$
- [Subag's exponential second-moment matching](subag-exponential-second-moment-matching.md): the full second-moment exponential rate
- [Negligibility of coincident and antipodal critical-point pairs](subag-antipodal-pair-negligibility.md): restriction to overlaps in $(-1,1)$
- [Subag's strict off-zero-overlap second-moment gap](subag-off-zero-overlap-second-moment-gap.md): exclusion of overlaps outside $(-\rho,\rho)$

## Proof depends on

- [Subag's local first-moment asymptotic](subag-local-first-moment-asymptotic.md): the definition of $\mathfrak S$
- [Subag's strict off-zero-overlap second-moment gap](subag-off-zero-overlap-second-moment-gap.md): reduction to near-zero overlaps
- [Subag's exponential second-moment matching](subag-exponential-second-moment-matching.md): exclusion of lower energy windows on the exponential scale

## Sources

- E. Subag, "The complexity of spherical $p$-spin models—A second moment approach", *The Annals of Probability* 45 (2017), 3385–3450, [doi:10.1214/16-AOP1139](https://doi.org/10.1214/16-AOP1139); [arXiv:1504.02251v2](https://arxiv.org/abs/1504.02251v2), Lemma 20 and Eq. (8.3).
