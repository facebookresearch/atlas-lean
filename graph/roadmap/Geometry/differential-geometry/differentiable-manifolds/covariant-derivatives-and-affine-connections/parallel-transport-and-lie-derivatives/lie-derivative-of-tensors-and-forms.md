# Lie derivative of tensor fields and differential forms

The Lie derivative $\mathcal{L}_X A$ of a smooth tensor field $A$ along a smooth vector field $X$ is the derivative at $t = 0$ of the pullback of $A$ by the local flow of $X$; it is a tensor field of the same type, satisfies the Leibniz rule, and on vector fields equals the Lie bracket $[X, Y]$.

Let $M$ be a Hausdorff, second-countable smooth manifold without boundary, and let $X$ be a smooth vector field on $M$ with maximal flow $\theta : \mathcal{D} \to M$, $\theta_t(p) = \theta(t, p)$: the flow domain $\mathcal{D} \subseteq \mathbb{R} \times M$ is open and contains $\{0\} \times M$, the curve $t \mapsto \theta_t(p)$ is the maximal integral curve of $X$ through $p$, and for each $t$ the map $\theta_t$ is a diffeomorphism from the open set $M_t = \{p : (t, p) \in \mathcal{D}\}$ onto $M_{-t}$ with inverse $\theta_{-t}$. For $p \in M$, $(t, p) \in \mathcal{D}$ for all $t$ in an open interval around $0$.

For a smooth tensor field $A$ of type $(k, l)$ ($k$ contravariant and $l$ covariant slots, $k, l \ge 0$), the pulled-back tensor $(\theta_t^* A)_p \in T_p M^{\otimes k} \otimes (T_p^* M)^{\otimes l}$ is obtained from $A_{\theta_t(p)}$ by applying $d(\theta_{-t})_{\theta_t(p)}$ to each vector slot and the transpose of $d(\theta_t)_p$ to each covector slot. For a covariant $l$-tensor field this reads $(\theta_t^* A)_p(v_1, \dots, v_l) = A_{\theta_t(p)}(d(\theta_t)_p v_1, \dots, d(\theta_t)_p v_l)$. The **Lie derivative** of $A$ along $X$ is

$$(\mathcal{L}_X A)_p = \frac{d}{dt}\Big|_{t = 0} (\theta_t^* A)_p = \lim_{t \to 0} \frac{(\theta_t^* A)_p - A_p}{t}, \qquad p \in M,$$

a limit in the finite-dimensional vector space $T_p M^{\otimes k} \otimes (T_p^* M)^{\otimes l}$. It has the following properties.

1. **Smoothness and type.** The limit exists for every $p$, and $\mathcal{L}_X A$ is a smooth tensor field of type $(k, l)$. The map $A \mapsto \mathcal{L}_X A$ is $\mathbb{R}$-linear, and it maps alternating covariant tensor fields to alternating ones, so it restricts to an $\mathbb{R}$-linear map $\mathcal{L}_X : \Omega^l(M) \to \Omega^l(M)$ on smooth differential $l$-forms.
2. **Functions and vector fields.** For $f \in C^\infty(M)$, $\mathcal{L}_X f = X f$. For a smooth vector field $Y$, $\mathcal{L}_X Y = [X, Y]$, where $[X, Y] f = X(Y f) - Y(X f)$.
3. **Leibniz rules.** $\mathcal{L}_X (A \otimes B) = (\mathcal{L}_X A) \otimes B + A \otimes (\mathcal{L}_X B)$ for smooth tensor fields $A, B$; $\mathcal{L}_X$ commutes with every contraction of a contravariant slot against a covariant slot; and $\mathcal{L}_X (\omega \wedge \eta) = (\mathcal{L}_X \omega) \wedge \eta + \omega \wedge (\mathcal{L}_X \eta)$ for smooth differential forms $\omega, \eta$.
4. **Derivative along the flow.** For $(t_0, p) \in \mathcal{D}$, $\frac{d}{dt}\big|_{t = t_0} (\theta_t^* A)_p = \bigl(\theta_{t_0}^* (\mathcal{L}_X A)\bigr)_p$. Consequently, $\theta_t^* A = A$ on $M_t$ for all $t$ if and only if $\mathcal{L}_X A = 0$.

Finally, for a smooth covariant $l$-tensor field $A$ and smooth vector fields $Y_1, \dots, Y_l$,

$$(\mathcal{L}_X A)(Y_1, \dots, Y_l) = X\bigl(A(Y_1, \dots, Y_l)\bigr) - \sum_{i=1}^{l} A(Y_1, \dots, Y_{i-1}, [X, Y_i], Y_{i+1}, \dots, Y_l).$$

## Depends on

- [Smooth vector fields](../../symplectic-and-contact-geometry/weinstein-conjecture/smooth-vector-field.md)
- [Maximal MFlow](../../integral-curves/integral-curves-of-vector-fields/maximal-mflow.md)
- [Local flow](../../integral-curves/integral-curves-and-flows/exists-mem-nhds-ioo-prod-subset-maximal.md)
- [De Rham complex and de Rham cohomology](../../differential-topology/compactly-supported-forms-and-duality/de-rham-cohomology/de-rham-complex-and-cohomology.md)

## Proof depends on

- [Smooth vector fields](../../symplectic-and-contact-geometry/weinstein-conjecture/smooth-vector-field.md)
- [Maximal MFlow](../../integral-curves/integral-curves-of-vector-fields/maximal-mflow.md)
- [Local flow](../../integral-curves/integral-curves-and-flows/exists-mem-nhds-ioo-prod-subset-maximal.md)
- [The flow domain is open](../../integral-curves/integral-curves-and-flows/is-open-maximal-mflow-domain.md)

## Expansion

This node is to be broken down. The definition needs the following prerequisite theorem, which belongs on its own page beside the existing flow pages.

1. **Fundamental theorem on flows (smooth version).** For a smooth vector field $X$ on $M$, the maximal flow $\theta : \mathcal{D} \to M$ is smooth jointly in $(t, p)$ on the open flow domain $\mathcal{D}$, and for each $t \in \mathbb{R}$ the map $\theta_t$ is a diffeomorphism from $M_t$ onto $M_{-t}$ with inverse $\theta_{-t}$ (Lee, *Introduction to Smooth Manifolds*, 2nd ed., Chapter 9). The existing pages give the openness of $\mathcal{D}$ and the continuity of the flow near $\{0\} \times M$, but not joint smoothness or the diffeomorphism property, which the definition of $\theta_t^* A$ and of its derivative in $t$ uses.
2. **Tensor bundles.** The smooth bundles $T^{(k,l)} M$ of tensors and $\Lambda^l T^* M$ of alternating forms, and pullback of their sections by local diffeomorphisms, so that $\theta_t^* A$ is a smooth tensor field on $M_t$.
3. **The listed properties.** Smoothness of $\mathcal{L}_X A$, the identities $\mathcal{L}_X f = X f$ and $\mathcal{L}_X Y = [X, Y]$, the Leibniz rules, the formula on vector fields and the derivative along the flow can then be stated as separate results.

## Sources

- R. Penrose, *The Road to Reality: A Complete Guide to the Laws of the Universe*, Jonathan Cape, 2004, §14.6 (the Lie derivative of tensors along a vector field).
- J. M. Lee, *Introduction to Smooth Manifolds*, 2nd ed., Graduate Texts in Mathematics 218, Springer, 2013, Chapter 9 (flows and the Lie derivative of vector fields), Chapter 12 (Lie derivatives of tensor fields) and Chapter 14 (Lie derivatives of differential forms).
- S. Kobayashi and K. Nomizu, *Foundations of Differential Geometry*, Vol. I, Interscience, 1963, Chapter I (Lie derivatives of tensor fields as derivations of the tensor algebra).
