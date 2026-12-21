# Parallel transport along a curve in a vector bundle

For a connection on a smooth vector bundle and a $C^1$ curve in the base, every vector in the fibre over one point of the curve extends uniquely to a parallel section along the curve; the resulting parallel transport maps between fibres are linear isomorphisms, and linear isometries when the connection is compatible with a bundle metric.

Let $M$ be a Hausdorff, second-countable smooth manifold without boundary, let $\mathbb{k} \in \{\mathbb{R}, \mathbb{C}\}$, and let $\pi : E \to M$ be a smooth $\mathbb{k}$-vector bundle of rank $r \ge 1$ with fibres $E_x = \pi^{-1}(x)$. Write $\Gamma(E)$ for its smooth sections and $\mathfrak{X}(M)$ for the smooth vector fields on $M$. A **connection** (Koszul connection, covariant derivative) on $E$ is a map $\nabla : \mathfrak{X}(M) \times \Gamma(E) \to \Gamma(E)$, $(X, s) \mapsto \nabla_X s$, that is $C^\infty(M; \mathbb{R})$-linear in $X$, $\mathbb{k}$-linear in $s$, and satisfies the Leibniz rule $\nabla_X (f s) = (X f) s + f \nabla_X s$ for $f \in C^\infty(M; \mathbb{k})$. The value $(\nabla_X s)(x)$ depends only on $X(x)$ and on $s$ near $x$, so $\nabla_v s \in E_x$ is defined for $v \in T_x M$. When $E = TM$ this is an affine connection.

Let $a < b$ and let $\gamma : [a, b] \to M$ be a $C^1$ curve. A **section along $\gamma$** is a map $V : [a, b] \to E$ with $V(t) \in E_{\gamma(t)}$ for all $t$; it is $C^1$ if its components in local trivialisations are $C^1$.

1. **Covariant derivative along $\gamma$.** There is a unique map $D_t$ from $C^1$ sections along $\gamma$ to continuous sections along $\gamma$ that is $\mathbb{k}$-linear, satisfies $D_t(f V) = f' V + f \, D_t V$ for every $C^1$ function $f : [a, b] \to \mathbb{k}$, and satisfies $D_t(s \circ \gamma)(t) = \nabla_{\gamma'(t)} s$ for every $s \in \Gamma(E)$ and $t \in [a, b]$. In a local frame $e_1, \dots, e_r$ of $E$ over an open set $U$, with connection one-forms $\omega^i_j$ defined by $\nabla_v e_j = \sum_i \omega^i_j(v) \, e_i$, a section $V = \sum_j v^j \, (e_j \circ \gamma)$ along a part of $\gamma$ lying in $U$ has $D_t V = \sum_i \bigl( (v^i)' + \sum_j \omega^i_j(\gamma'(t)) \, v^j \bigr) (e_i \circ \gamma)$. A $C^1$ section $V$ along $\gamma$ is **parallel** if $D_t V = 0$ on $[a, b]$.
2. **Existence and uniqueness.** For every $t_0 \in [a, b]$ and every $v \in E_{\gamma(t_0)}$ there is exactly one parallel section $V$ along $\gamma$ with $V(t_0) = v$.
3. **Parallel transport.** For $t_0, t_1 \in [a, b]$, the map $P^\gamma_{t_0 \to t_1} : E_{\gamma(t_0)} \to E_{\gamma(t_1)}$, $v \mapsto V(t_1)$ with $V$ as in clause 2, is a $\mathbb{k}$-linear isomorphism. Moreover $P^\gamma_{t \to t} = \operatorname{id}$ and $P^\gamma_{t_1 \to t_2} \circ P^\gamma_{t_0 \to t_1} = P^\gamma_{t_0 \to t_2}$ for all $t, t_0, t_1, t_2 \in [a, b]$; in particular $(P^\gamma_{t_0 \to t_1})^{-1} = P^\gamma_{t_1 \to t_0}$.
4. **Reparametrisation.** If $c < d$ and $\varphi : [c, d] \to [a, b]$ is $C^1$, then $V \circ \varphi$ is parallel along $\gamma \circ \varphi$ whenever $V$ is parallel along $\gamma$, so $P^{\gamma \circ \varphi}_{s_0 \to s_1} = P^\gamma_{\varphi(s_0) \to \varphi(s_1)}$ for all $s_0, s_1 \in [c, d]$.
5. **Metric compatibility.** Let $h$ be a smooth bundle metric on $E$ (a fibrewise inner product if $\mathbb{k} = \mathbb{R}$, a fibrewise Hermitian inner product if $\mathbb{k} = \mathbb{C}$) and suppose $\nabla$ is compatible with $h$: $X \, h(s, s') = h(\nabla_X s, s') + h(s, \nabla_X s')$ for all $X \in \mathfrak{X}(M)$ and $s, s' \in \Gamma(E)$. Then $\frac{d}{dt} h(V(t), W(t)) = h(D_t V, W) + h(V, D_t W)$ for $C^1$ sections $V, W$ along $\gamma$, and every $P^\gamma_{t_0 \to t_1}$ is a linear isometry from $(E_{\gamma(t_0)}, h)$ onto $(E_{\gamma(t_1)}, h)$.

For a piecewise $C^1$ curve $\gamma$ (continuous, with $C^1$ restrictions to the intervals of a finite partition $a = \tau_0 < \dots < \tau_k = b$), parallel transport is defined as the composite of the transports along the pieces; clause 3 still holds, clause 4 applies to reparametrisations preserving piecewise $C^1$ regularity, and the derivative formula of clause 5 holds on the $C^1$ pieces, with the isometry property preserved by composition. Transport along the reversed curve $t \mapsto \gamma(a + b - t)$ from $a$ to $b$ is the inverse of transport along $\gamma$ from $a$ to $b$.

## Depends on

- [Covariant derivative on a vector bundle](../covariant-derivative/covariant-derivative-on-a-vector-bundle.md)

## Proof depends on

- [Covariant derivative on a vector bundle](../covariant-derivative/covariant-derivative-on-a-vector-bundle.md)
- [Global existence and uniqueness for homogeneous linear ODEs](../../../../../../Analysis/ordinary-differential-equations/linear-systems-and-fundamental-matrices/exists-unique-has-deriv-at-eq-continuous.md)

## Sources

- D. D. Joyce, "Lectures on Calabi–Yau and special Lagrangian geometry" ([arXiv:math/0108088v1](https://arxiv.org/abs/math/0108088v1)), §2.3, Definition 2.1, p. 5.
- R. Penrose, *The Road to Reality: A Complete Guide to the Laws of the Universe*, Jonathan Cape, 2004, §14.2 and §§15.7–15.8 (not read; unverified).
