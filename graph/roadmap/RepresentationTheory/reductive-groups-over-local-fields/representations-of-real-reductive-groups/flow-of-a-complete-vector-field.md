# The flow of a complete vector field

**Definition (Francis, §2, opening paragraph).** A smooth vector field $X$ on a smooth manifold $M$ is complete if its integral curve through every point of $M$ is defined for all real times. Its flow is the smooth action of the additive group $\mathbb{R}$ that sends $(t,m)$ to the time-$t$ point $\Phi_t(m)=e^{tX}m$ of the integral curve starting at $m$. Thus $\Phi_0$ is the identity, $\Phi_{s+t}=\Phi_s\circ\Phi_t$ for real $s,t$, and $\Phi_t$ is a diffeomorphism with inverse $\Phi_{-t}$. For a smooth function $u$ on $M$, the flow recovers differentiation along $X$ by

$$
\left.\frac{d}{dt}u(\Phi_t(m))\right|_{t=0}=(Xu)(m).
$$

## Sources

- M. Francis, *A Dixmier-Malliavin theorem for Lie groupoids*, [arXiv:2009.13760v1](https://arxiv.org/pdf/2009.13760v1), §2, opening paragraph (p. 3), and §3, proof of Proposition 8 (p. 7).
