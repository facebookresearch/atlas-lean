# Kähler–Ricci flow, parabolic Monge–Ampère reduction, and Cao's convergence theorem

On a compact Kähler manifold, Hamilton's Ricci flow preserves the Kähler condition, exists smoothly as long as the evolving cohomology class remains inside the Kähler cone, reduces to a scalar parabolic complex Monge–Ampère equation, and converges smoothly to a Kähler–Einstein metric when $c_1(M) = 0$; when $c_1(M) < 0$, the normalized flow with $\lambda = -1$ started in $[\omega_0] = -2\pi c_1(M)$ converges smoothly to one.

Let $(M, J, \omega_0)$ be a compact Kähler manifold of complex dimension $m \ge 1$, where $\omega_0$ is a smooth Kähler $(1, 1)$-form and $\operatorname{Ric}(\omega)$ denotes the Ricci $(1, 1)$-form representing $2\pi c_1(M) \in H^{1,1}(M, \mathbb{R})$.

1. (**Preservation of Kählerity and maximal existence time.**) The **Kähler–Ricci flow** $\partial_t \omega = -\operatorname{Ric}(\omega)$ with $\omega(0) = \omega_0$ (which coincides with Hamilton's Ricci flow $\partial_t g = -2\operatorname{Ric}(g)$ after rescaling time by a factor of $2$) preserves the Kähler condition along the unique solution starting at $\omega_0$, and its maximal smooth existence time is completely determined cohomologically by the Kähler cone $\mathcal{K}(M) \subset H^{1,1}(M, \mathbb{R})$ (Tian–Zhang 2006):

$$T_{\max} = \sup\bigl\{t > 0 : [\omega_0] - 2\pi t\, c_1(M) \in \mathcal{K}(M)\bigr\} \in (0, +\infty].$$

2. (**Parabolic complex Monge–Ampère reduction.**) Choosing a smooth family of reference forms $\hat\omega_t \in [\omega_0] - 2\pi t\,c_1(M)$ and a smooth positive volume form $\Omega$ satisfying $i\partial\bar\partial \log\Omega = \partial_t \hat\omega_t$ (so that $\operatorname{Ric}(\Omega) = -\partial_t \hat\omega_t$ in the unnormalized flow, $\lambda = 0$), or fixing $\hat\omega = \omega_0$ and choosing $\Omega$ with $\operatorname{Ric}(\Omega) = -i\partial\bar\partial \log\Omega = \lambda \omega_0$ for the normalized flow $\partial_t \omega = -\operatorname{Ric}(\omega) + \lambda \omega$ ($\lambda \in \{-1, 0, 1\}$, $\lambda [\omega_0] = 2\pi c_1(M)$), writing $\omega(t) = \hat\omega_t + i\partial\bar\partial \varphi(t)$ reduces the flow to the scalar parabolic complex Monge–Ampère equation

$$\frac{\partial \varphi}{\partial t} = \log \frac{(\hat\omega_t + i\partial\bar\partial \varphi)^m}{\Omega} + \lambda \varphi, \qquad \hat\omega_t + i\partial\bar\partial \varphi > 0.$$

3. (**Cao's convergence theorem.**) If $c_1(M) = 0$ (taking $\lambda = 0$) or $c_1(M) < 0$ (taking $\lambda = -1$ with $[\omega_0] = -2\pi c_1(M)$), then the normalized Kähler–Ricci flow exists smoothly for all $t \in [0, \infty)$ and converges smoothly as $t \to \infty$ to the unique Kähler–Einstein metric in $[\omega_0]$ (recovering Yau's Calabi–Yau metric for $c_1(M) = 0$ and the Aubin–Yau Kähler–Einstein metric for $c_1(M) < 0$).

## Depends on


- [Hamilton–DeTurck short-time existence and uniqueness of Ricci flow](../ricci-flow-and-perelman-monotonicity/hamilton-deturck-short-time-existence.md)
- [Einstein metric](../../curvature-of-riemannian-manifolds/is-einstein.md)
- [Almost complex structures](../../../complex-geometry/almost-complex-structures-on-vector-spaces/almost-complex-structure.md)
- [Chern classes via Chern–Weil theory](../../../vector-bundles/local-coordinates-of-smooth-bundle-sections/chern-weil-and-characteristic-classes/chern-classes-via-chern-weil.md)
- [Hamilton's Ricci flow equation](../ricci-flow-and-perelman-monotonicity/ricci-flow-equation.md)

## Proof depends on


- [Hamilton–DeTurck short-time existence and uniqueness of Ricci flow](../ricci-flow-and-perelman-monotonicity/hamilton-deturck-short-time-existence.md)
- [Shi's derivative estimates and curvature blow-up along Ricci flow](shi-derivative-estimates.md)
- [Chern classes via Chern–Weil theory](../../../vector-bundles/local-coordinates-of-smooth-bundle-sections/chern-weil-and-characteristic-classes/chern-classes-via-chern-weil.md)
- [Scalar potential equation for unnormalized Kähler–Ricci flow](unnormalized-kahler-ricci-potentials.md)

## Expansion

1. Prove that short-time Hamilton Ricci flow preserves the Kähler structure ($\nabla J=0$), using uniqueness and the holomorphic-coordinate computation $\operatorname{Ric}(\omega)=-i\partial\bar\partial\log\det(g_{j\bar k})$.
2. Use the $\partial\bar\partial$-lemma to produce global potentials in the evolving classes for both flows. The [unnormalized scalar reduction](unnormalized-kahler-ricci-potentials.md) identifies the equation and fixes the time-dependent additive gauge once the potential is given; the normalized reduction, including its $\lambda\varphi$ term, remains to be established separately.
3. Establish the parabolic $C^0$, $C^2$ (Yau's second-order Laplacian estimate), and $C^{2,\alpha}$ (Evans–Krylov) estimates used to obtain the Tian–Zhang cohomological maximal existence time $T_{\max}$.
4. Establish the parabolic Li–Yau Harnack inequality for $\partial_t\varphi$ and the exponential smooth convergence in Cao's proof for both $c_1(M)=0$ and $c_1(M)<0$.
5. Starting from [log terminal singularities](log-terminal-discrepancies.md) and the [definition of weak flow](weak-kahler-ricci-flow.md), specify the admissible initial currents, establish weak existence and uniqueness, and prove continuation through divisorial contractions and through flips under the respective hypotheses of the analytic minimal model program.

## Sources

- H.-D. Cao, [*Deformation of Kähler metrics to Kähler–Einstein metrics on compact Kähler manifolds*](https://doi.org/10.1007/BF01389058), Invent. Math. 81 (1985), 359–372, Main Theorem, pp. 359–361.
- G. Tian and Z. Zhang, [*On the Kähler–Ricci flow on projective manifolds of general type*](https://doi.org/10.1007/s11401-005-0533-x), Chinese Ann. Math. Ser. B 27 (2006), 179–192, Theorem 1.1.
- J. Song and G. Tian, [*The Kähler–Ricci flow through singularities*](https://doi.org/10.1007/s00222-016-0674-4), Invent. Math. 207 (2017), 519–595, §2.
