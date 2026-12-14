# Attenuation with observation-dependent path weights

In the invariant common-innovation coupling, fix a directed path $v_0,\ldots,v_r$ and put

$$
D_{(i,j)}=\log a(h_{j\to i})-\log a(h'_{j\to i}),
\quad S=\mathbb E D_e^2,
\quad V=\mathbb E[(h_{v_0}-h'_{v_0})^2].
$$

Let

$$
P_r=\prod_{i=1}^r a(h_{v_i\to v_{i-1}}),
$$

let $P'_r$ be its primed counterpart, and define

$$
Q_r=\mathbb E\left[(P_r^2+(P'_r)^2)
\left(\sum_{i=1}^rD_{(v_{i-1},v_i)}\right)^2\right],
\qquad
L_r=\mathbb E[(h_{v_0}-h'_{v_0})^2P_r^2].
$$

For every finite $T>0$ there are positive constants $c,C,C_T,C_0$ such that, for $0<t\le T$ and

$$
r\ge2\left\lceil\frac{C_0}{\omega(t)}\right\rceil,
$$

one has

$$
Q_r(t)\le Ce^{-c\omega(t)r}rS(t)+C_Tr^2\exp(-cb^{cr}),
$$

$$
L_r(t)\le Ce^{-c\omega(t)r}V(t)+C_T\exp(-cb^{cr}).
$$

For every $r\ge1$, without the length restriction,

$$
Q_r(t)\le2C_{\mathrm{var}}rS(t),\qquad L_r(t)\le V(t),
$$

where $C_{\mathrm{var}}$ is the path-variance constant.

## Depends on

- [Compatible conditional copies with common innovations](compatible-conditional-copies.md)
- [Posterior fields and response coefficients for free Ising observations](posterior-fields-and-response-coefficients.md)
- [Path-variance cancellation for paired tree observations](path-variance-cancellation.md)

## Sources

- OpenAI, *The sharp factor-of-IID threshold for the free Ising model on regular trees* (2026), [Section 7 and Proposition 7.3, pp. 34–40](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/The-sharp-factor-of-IID-threshold-for-the-free-Ising-model-on-regular-trees-September-26-2026/article.pdf).
