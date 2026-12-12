# Cartan's magic formula on smooth manifolds

For every smooth vector field $X$ and smooth differential form $\omega$ on a smooth manifold, the Lie derivative is $\mathcal{L}_X \omega = d(\iota_X \omega) + \iota_X (d\omega)$; consequently the Lie derivative commutes with the exterior derivative, $\mathcal{L}_X \circ d = d \circ \mathcal{L}_X$.

Let $M$ be a Hausdorff, second-countable smooth manifold without boundary of dimension $n \ge 0$, let $\Omega^k(M)$ be the space of smooth real differential $k$-forms ($\Omega^k(M) = 0$ for $k < 0$ and $k > n$), and let $d : \Omega^k(M) \to \Omega^{k+1}(M)$ be the exterior derivative. Forms are alternating multilinear maps on tangent spaces, with the determinant convention for the wedge product, so that for $\omega \in \Omega^k(M)$ and smooth vector fields $Y_0, \dots, Y_k$,

$$d\omega(Y_0, \dots, Y_k) = \sum_{i=0}^{k} (-1)^i \, Y_i\bigl(\omega(Y_0, \dots, \widehat{Y_i}, \dots, Y_k)\bigr) + \sum_{0 \le i < j \le k} (-1)^{i+j} \, \omega([Y_i, Y_j], Y_0, \dots, \widehat{Y_i}, \dots, \widehat{Y_j}, \dots, Y_k),$$

where a hat marks an omitted argument. For a smooth vector field $X$, the **interior product** $\iota_X : \Omega^k(M) \to \Omega^{k-1}(M)$ is $(\iota_X \omega)(Y_1, \dots, Y_{k-1}) = \omega(X, Y_1, \dots, Y_{k-1})$ for $k \ge 1$, and $\iota_X f = 0$ for $f \in \Omega^0(M) = C^\infty(M)$. Let $\mathcal{L}_X$ be the Lie derivative along $X$, defined through the local flow of $X$. Then for every $k \ge 0$ and every $\omega \in \Omega^k(M)$, **Cartan's formula** holds:

$$\mathcal{L}_X \omega = d(\iota_X \omega) + \iota_X (d\omega).$$

For $k = 0$ it reads $\mathcal{L}_X f = \iota_X (df) = X f$. Moreover:

1. **Commutation with $d$.** $\mathcal{L}_X (d\omega) = d(\mathcal{L}_X \omega)$.
2. **Closed forms.** If $d\omega = 0$, then $\mathcal{L}_X \omega = d(\iota_X \omega)$ is exact; in particular, the de Rham class of $\theta_t^* \omega$ is the same for every $t$ in the interval of times at which the flow map $\theta_t$ of $X$ is defined on all of $M$ (every $t \in \mathbb{R}$ when $X$ is complete).
3. **Bracket identity.** For smooth vector fields $X, Y$, $\iota_{[X, Y]} \omega = \mathcal{L}_X (\iota_Y \omega) - \iota_Y (\mathcal{L}_X \omega)$.

## Depends on

- [Lie derivative of tensor fields and differential forms](lie-derivative-of-tensors-and-forms.md)
- [De Rham complex and de Rham cohomology](../../differential-topology/compactly-supported-forms-and-duality/de-rham-cohomology/de-rham-complex-and-cohomology.md)
- [Smooth vector fields](../../symplectic-and-contact-geometry/weinstein-conjecture/smooth-vector-field.md)

## Proof depends on

- [Lie derivative of tensor fields and differential forms](lie-derivative-of-tensors-and-forms.md)
- [De Rham complex and de Rham cohomology](../../differential-topology/compactly-supported-forms-and-duality/de-rham-cohomology/de-rham-complex-and-cohomology.md)

## Sources

- R. Penrose, *The Road to Reality: A Complete Guide to the Laws of the Universe*, Jonathan Cape, 2004, §14.6 (the Lie derivative of differential forms).
- J. M. Lee, *Introduction to Smooth Manifolds*, 2nd ed., Graduate Texts in Mathematics 218, Springer, 2013, Chapter 14 (the invariant formula for $d$, interior multiplication, Cartan's magic formula and its corollary that $\mathcal{L}_X$ commutes with $d$).
- S. Kobayashi and K. Nomizu, *Foundations of Differential Geometry*, Vol. I, Interscience, 1963, Chapter I (derivations of the algebra of differential forms and the relation $\mathcal{L}_X = d \circ \iota_X + \iota_X \circ d$).
