# Bernoulli evaluation on a complex Bott generator

**Theorem.** Let $U$ be the stable unitary group, $BU$ its classifying space, and $MU$ the complex cobordism spectrum with coefficient ring $MU_*=\pi_*(MU)$. Under Quillen’s identification of $MU_*$ with the Lazard ring, the universal ring for one-dimensional commutative formal group laws, let $\theta:MU_*\to\mathbb Z$ classify the multiplicative formal group law $F(X,Y)=X+Y+XY$. Define $\Phi:\pi_{>0}(BU)\to\mathbb Q$ on the direct sum of the positive homotopy groups of $BU$ by the following composite in degree $4k$, with the same maps in every other positive degree:

$$
\pi_{4k}(BU)\xrightarrow{h_{BU}} H_{4k}(BU;\mathbb Q)\xrightarrow{\mathrm{Thom}} H_{4k}(MU;\mathbb Q)\xrightarrow{h_{MU}^{-1}} MU_{4k}\otimes_{\mathbb Z}\mathbb Q\xrightarrow{\theta_{\mathbb Q}}\mathbb Q.
$$

Here $h_{BU}$ is the rational Hurewicz map, the second arrow is the Thom isomorphism, $h_{MU}^{-1}$ is the inverse of the rational Hurewicz isomorphism for $MU$, and $\theta_{\mathbb Q}$ is the rational extension of $\theta$. For $k\ge 1$, if $x_{2k}$ generates the infinite cyclic group $\pi_{4k}(BU)\cong\pi_{4k-1}(U)$, then

$$
\Phi(x_{2k})=\pm\frac{B_{2k}}{2k},
$$

where the Bernoulli numbers $B_n$ are defined by $z/(e^z-1)=\sum_{n\ge 0}B_n z^n/n!$ in the formal variable $z$. The sign allows for either choice of generator.

Bott’s Hurewicz formula sends the generator, up to sign, to $(2k-1)!$ times a primitive homology generator. Newton’s identity and the multiplicative formal group exponential $e^z-1$ give the generating series $ze^z/(e^z-1)-1$ for the evaluations on these primitive generators. Its coefficient of $z^{2k}$ is $B_{2k}/(2k)!$, so the Bott factor gives $B_{2k}/(2k)$ up to sign.

## Depends on

- [Complex Bott periodicity](../bott-periodicity.md)

## Sources

- D. C. Ravenel, [*Complex Cobordism and Stable Homotopy Groups of Spheres*](https://www.sas.rochester.edu/mth/sites/doug-ravenel/mybooks/ravenel.pdf), 2nd ed., AMS Chelsea Publishing, 2004, Chapter 5, §3, equation (5.3.10), the calculation following it, and Theorem 5.3.11, pp. 169–170.
