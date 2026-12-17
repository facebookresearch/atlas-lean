# Blow-up of the force-correlator curvature at the Larkin scale

Along the one-loop functional RG flow without rescaling, the curvature at the origin of a smooth even force correlator with $\Delta_0''(0) < 0$ follows $-\frac13 \frac{1}{\ell_c - \ell}$, so that the correlator cannot stay smooth at $u = 0$ beyond $\ell_c = -1/(3\Delta_0''(0))$, and its curvature diverges there if it stays smooth until then.

**Theorem (Wiese).** Let $L > 0$ and let $(\Delta_\ell)_{0 \le \ell < L}$ solve the [one-loop flow of the force correlator without rescaling](one-loop-functional-rg-flow-equation.md),

$$
\partial_\ell \Delta_\ell(u) = -\partial_u^2\, \frac12 \bigl[\Delta_\ell(u) - \Delta_\ell(0)\bigr]^2,
$$

with every $\Delta_\ell$ even and $(\ell, u) \mapsto \Delta_\ell(u)$ smooth on $[0, L) \times (-\delta, \delta)$ for some $\delta > 0$. Suppose $\Delta_0''(0) < 0$ and put $\ell_c = -1/(3\Delta_0''(0))$. Then

$$
\partial_\ell \Delta_\ell''(0) = -3\, \Delta_\ell''(0)^2
\qquad\text{and}\qquad
\Delta_\ell''(0) = \frac{\Delta_0''(0)}{1 + 3\Delta_0''(0)\, \ell} = -\frac13\, \frac{1}{\ell_c - \ell}
$$

for $0 \le \ell < \min(L, \ell_c)$. In particular $L \le \ell_c$, and if $L = \ell_c$ then $\Delta_\ell''(0) \to -\infty$ as $\ell \uparrow \ell_c$.

## Depends on

- [One-loop functional RG flow equation for the disorder correlator](one-loop-functional-rg-flow-equation.md)

## Proof depends on

- [One-loop functional RG flow equation for the disorder correlator](one-loop-functional-rg-flow-equation.md): the flow of the force correlator, differentiated twice more in $u$ at $u = 0$

## Background

- [Larkin random-force model and the Larkin length](../elastic-interfaces-and-imry-ma/larkin-model-and-larkin-length.md): the Larkin length $L_c$, with $\ell_c = \ln(L_c/a)$

## Remarks

The source's claims beyond the statement above. "Integrating further, a cusp forms, i.e. $\Delta''(0) \to \infty$, and as a consequence $\Delta'(0^+)$ becomes non-zero. This is best seen by taking two more derivatives of Eq. (68), and then taking the limit of $u \to 0$, $\partial_\ell \Delta''(0^+) = -3\Delta''(0^+)^2 - 4\Delta'(0^+)\Delta'''(0^+)$. Since in the beginning $\Delta'(0^+) = 0$, only the first term survives. Its behavior crucially depends on the sign of $\Delta''(0)$." (§2.4, (71)). "In the example (70), $\Delta_{\ell=0}''(0) < 0$. This is true in general, as can be seen by rewriting Eq. (10) for the unrescaled microscopic disorder correlator at $x = x'$, as $\Delta(0) - \Delta(u - u') = \frac12 \overline{\bigl\langle [F(x, u) - F(x, u')]^2 \bigr\rangle} \ge 0$. Developing the l.h.s. for small $u - u'$ with a vanishing first derivative implies that $\Delta''(0) < 0$, valid also for the rescaled $\Delta''(0)$." (§2.4, (72)). "With this, $\Delta_\ell''(0)$ diverges at $\ell = \frac13$, thus $\Delta_\ell(u)$ acquires a cups, i.e. $\Delta_\ell'(0^+) \ne 0$ for all $\ell > 1/3$. Physically, this is the scale where multiple minima appear. In terms of the Larkin-scale $L_c$ defined in section 1.7 $\ell_c = \ln(L_c/a)$." (§2.4, (74)), for the initial condition $\Delta_{\ell=0}(u) = e^{-u^2/2}$ of (70). "Interpreting derivatives in this sense is an assumption, to be justified, without which one cannot continue to integrate the flow equations." (§2.4). "This equation tells us that as long as $\Delta'(0^+) = 0$, $\zeta_{\ell < \ell_c} \simeq \zeta_{\mathrm{DR}} = \frac{\varepsilon}{2} = \frac{4 - d}{2}$, the dimensional-reduction result." (§2.4, (76)), where "this equation" is the flow of $\tilde\Delta(0)$ with rescaling, $\partial_\ell \tilde\Delta(0) = (\varepsilon - 2\zeta)\tilde\Delta(0) - \tilde\Delta'(0^+)^2$, (75).

## Sources

- K. J. Wiese, "Theory and experiments for disordered elastic manifolds, depinning, avalanches, and sandpiles", *Reports on Progress in Physics* 85 (2022), 086502, [doi:10.1088/1361-6633/ac4648](https://doi.org/10.1088/1361-6633/ac4648): §2.4, (68) and (70)–(77) (not read; unverified). Section and equation numbers are those of [arXiv:2102.01215v3](https://arxiv.org/abs/2102.01215v3), the version whose arXiv listing gives this journal reference; the published text was not read. The source writes the divergence as $\Delta''(0) \to \infty$ in the text and as $\Delta_\ell''(0) = -\frac13 \frac{1}{\ell_c - \ell}$ in (73); the latter tends to $-\infty$.
