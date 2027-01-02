# Castillo-van der Vaart posterior contraction for sparse sequences

Priors that first choose a small dimension with exponentially decreasing weights, not too small at the true sparsity, and then put heavy-tailed slabs on the selected coordinates give posteriors contracting at the minimax rate around sparse normal mean vectors.

**Theorem (Castillo–van der Vaart).** Let $X=\theta+Z$ in $\mathbb{R}^n$ with $Z\sim N_n(0,I_n)$. Let the prior choose $s\in\{0,\dots,n\}$ with probability $\pi_n(s)$, then a support $S\subseteq\{1,\dots,n\}$ uniformly among sets of size $s$, then $\theta_i$, $i\in S$, i.i.d. from a density $g$ with $\log g$ Lipschitz (for example Laplace), and $\theta_i=0$ for $i\notin S$. Assume

$$
\pi_n(s)\le c\,\pi_n(s-1)\quad(s\ge1)
$$

for a constant $c<1$, and the lower bound $\pi_n(s_n)\ge e^{-As_n\log(n/s_n)}$ for some $A>0$ (for instance the complexity prior $\pi_n(s)\propto c_0^{-s}\binom{2n}{s}^{-1}$ with $c_0>1$). Let $\theta_0$ have at most $s_n$ nonzero coordinates with $s_n\to\infty$, $s_n/n\to0$. Then for $M$ large enough

$$
\Pi\bigl(\|\theta-\theta_0\|_2>M\sqrt{s_n\log(n/s_n)}\ \big|\ X\bigr)\to0,\qquad \Pi\bigl(|S_\theta|>Ms_n\ \big|\ X\bigr)\to0
$$

in $P_{\theta_0}$-probability, where $S_\theta$ is the support of $\theta$.

## Expansion

Bound the posterior probability of supports much larger than $s_n$ by comparing prior weights through $\pi_n(s)\le c\pi_n(s-1)$ and the marginal likelihood ratio of adding spurious coordinates. Prove a lower bound on the evidence by restricting to the true support and using the Lipschitz log-slab. Obtain the $\ell_2$ rate by tests on each model of dimension $O(s_n)$ combined with a union bound over $\binom{n}{s}$ supports, which produces the $\log(n/s_n)$ factor.

## Depends on

None.

## Proof depends on

None.

## Sources

- I. Castillo and A. W. van der Vaart, *Needles and straw in a haystack: posterior concentration for possibly sparse sequences*, Annals of Statistics 40(4) (2012), 2069–2101, Section 2, <https://doi.org/10.1214/12-AOS1029>.
