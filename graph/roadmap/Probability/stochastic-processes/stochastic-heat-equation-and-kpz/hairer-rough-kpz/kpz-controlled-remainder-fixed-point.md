# Hairer’s local fixed point for the periodic KPZ remainder

Fix $0<\kappa<1/12$, $2\kappa<\beta<1/2$, and an enhanced datum $\psi\in\mathcal X$ from [Hairer’s enhanced data space](kpz-enhanced-data-space.md). In the notation of §2.2, let $\mathcal B_{\star,T}$ be the completion of smooth quadruples $V=(m,v,v',R^v)$ in the weighted norm of p. 579. Here $m$ is the scalar spatial mean of the height remainder, $v$ its spatial derivative, $v'$ its controlled derivative, and $R^v$ its two-point remainder. More explicitly, in the formula below $\|\cdot\|_a$ is the spatial Hölder seminorm for one-point increments or two-point remainders, and $\|\cdot\|_{C^a}$ is the full spatial Hölder norm:

$$
\begin{aligned}
\|V\|_{\star,T}={}&\sup_{0<t\le T}t^{1-2\kappa}
\left(\|v_t\|_{1/2-\kappa}+\|v'_t\|_{C^{3\kappa}}
+\|R_t^v\|_{1/2+2\kappa}+t^{(3\kappa-1)/2}\|v_t\|_\infty\right)\\
&+\sup_{0<s<t\le T}\frac{s^{1-2\kappa}\|v_t-v_s\|_\infty}{|t-s|^{2\kappa}}
+\sup_{0<t\le T}|m_t|.
\end{aligned}
$$

Let $\mathcal Y_{\star,T}\subset\mathcal X\times\mathcal B_{\star,T}$ be the closed compatible pairs: $R_t^v(x,y)=v_t(y)-v_t(x)-v'_t(x)(\Phi_t(y)-\Phi_t(x))$, with $\Phi$ determined by $\psi$. The fiber $\mathcal B_{\psi,T}$ is the Banach subspace of compatible $V$ for this $\psi$. The map $\widehat{\mathcal M}$ is Hairer’s KPZ update: its spatial component is the rough heat convolution (35) with the nonlinearity (36), initialized with $v_0=\partial_x(h_0-h_\star(\psi)_0)$. Its scalar component is the mean update on p. 579. The derivative of the output in the controlled sense is $2\lambda(v+4\lambda^3\partial_xY^Q+\lambda^3\partial_xY^P)$ as in (37), and its remainder is the compatible remainder of that output.

On smooth inputs the update extends uniquely to a locally uniformly continuous map from $C^\beta\times\mathcal Y_{\star,T}$ into $\mathcal B_{\star,T}$; it preserves the fiber. For each $h_0\in C^\beta$ and $\psi\in\mathcal X$, a sufficiently small positive $T$ can be chosen in terms of bounds for the initial and enhanced data in the norms of the estimates. On a suitable ball of $\mathcal B_{\psi,T}$ the update at fixed $(h_0,\psi)$ is a strict contraction, with a fixed point unique in the entire fiber.

For each compact horizon strictly before maximal lifetime, this fixed point depends continuously on the initial and enhanced data in a neighborhood of the pair. The full height on that horizon is $h_\star(\psi)+\pi V$, where $h_\star(\psi)=Y^b+\lambda Y^V+2\lambda^2 Y^U+\lambda^3(Y^P+4Y^Q)$ is the finite tree sum (21) in grouped notation, and $\pi V$ is the zero-mean spatial primitive of $v$ plus $m$. The maximal lifetime is lower semicontinuous; at finite lifetime the positive Hölder norms of the full height diverge, as in Proposition 1.2.

## Depends on

- [Hairer’s KPZ enhanced data space](kpz-enhanced-data-space.md)
- [Convergence of Hairer’s renormalized KPZ tree fields](kpz-renormalized-tree-convergence.md) (tree notation in the update and reconstructed height)
- [Integration of controlled spatial rough paths](controlled-spatial-rough-integration.md)

## Proof depends on

- [Integration of controlled spatial rough paths](controlled-spatial-rough-integration.md)
- [Fixed points of maps contracting on a complete invariant set](../../../../Analysis/fixed-point-theory/banach-contraction-principle/exists-fixed-point-in-complete-invariant-set.md) (the closed short-time ball)

## Expansion

Record the extension from smooth rough inputs in Proposition 3.2, the circle heat-kernel estimates of §3.2, the controlled-increment bound in Proposition 4.1 and the weighted short-time estimate of Proposition 4.3. State the time-weighted nonlinear estimates and hypotheses of Theorem 4.7 and the precise mean update on p. 579. Separate short-time contraction in the data-dependent fiber from continuation, uniqueness outside the contraction ball, and the lower semicontinuity argument.

## Sources

- M. Hairer, *Solving the KPZ equation*, Ann. of Math. (2) 178 (2013), 559–664, [journal version](https://doi.org/10.4007/annals.2013.178.2.4), Proposition 1.2 and (10), pp. 565–566; §2.2, (21), p. 573, (29), p. 575, (35)–(37) and the mean update, pp. 578–579, Theorem 2.3, p. 580, and continuation proof, pp. 581–582; Propositions 4.1, 4.3 and Theorem 4.7, pp. 595–603.
