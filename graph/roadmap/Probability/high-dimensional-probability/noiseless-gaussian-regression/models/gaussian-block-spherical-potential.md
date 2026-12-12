# Spherical kernel potential and its posterior average

Fix $d \ge 0$, put $k = \lfloor d/16 \rfloor$, and work in Euclidean $\mathbb R^d$. Let $\sigma_d$ be the pushforward of normalized volume on the open unit ball under the radial normalization $x \mapsto x/\|x\|$, which sends $0$ to $0$. For a measure $\nu$ on $\mathbb R^d$ and $s \in \mathbb R^d$ let

$$
J_\nu(s) = \int (\|u - s\|^{-1})^{2k}\, d\nu(u) \in [0, \infty],
$$

the lower integral, with the extended reciprocal $0^{-1} = \infty$ and $\infty^0 = 1$ (so for $k = 0$ it is the total mass of $\nu$). The potential of $\nu$ is

$$
\Phi(\nu) = D(\nu \Vert \sigma_d)_{\mathbb R} - \int \log\big(J_\nu(s)_{\mathbb R}\big)\, d\nu(s),
$$

where $x_{\mathbb R}$ is the real projection of $x \in [0, \infty]$ (sending $\infty$ to $0$), $\log 0 = 0$, the integral is the Bochner integral, and $D(\nu \Vert \sigma_d) \in [0, \infty]$ is $\max\big(0, \int \log \frac{d\nu}{d\sigma_d}\, d\nu + \sigma_d(\mathbb R^d)_{\mathbb R} - \nu(\mathbb R^d)_{\mathbb R}\big)$ when $\nu$ is absolutely continuous with respect to $\sigma_d$ and $\log \frac{d\nu}{d\sigma_d}$ is $\nu$-integrable, and $\infty$ otherwise.

For a measure $\mu$ on $\mathbb R^d \times \{1, \dots, N\}$ (a signal and a state) and a state $w$, the signal component $\mu_w$ is the measure $U \mapsto \mu(U \times \{w\})$, and the posterior at $w$ is $\mu_w$ scaled by the extended reciprocal of its total mass $m_w = \mu_w(\mathbb R^d)$ (so a state of zero mass, or of infinite mass, has the zero posterior). The averaged potential of $\mu$ is

$$
\sum_{w=1}^{N} (m_w)_{\mathbb R}\, \Phi\big(m_w^{-1} \mu_w\big).
$$

## Sources

- [Pinned model definitions](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/GaussianInformation.lean#L145-L182)
