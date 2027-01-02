# Castillo-Nickl nonparametric Bernstein-von Mises theorem

In Gaussian white noise, under the assumptions below on the coefficient density and the true function, wavelet product priors with sub-Gaussian coefficients satisfy a Bernstein-von Mises theorem in a weak multiscale sequence space, which yields efficient inference for bounded linear functionals on that space.

**Theorem (Castillo–Nickl).** Observe $dX^{(n)}(t)=f(t)\,dt+n^{-1/2}dW(t)$ on $[0,1]$, and write $f_{lk}=\langle f,\psi_{lk}\rangle$ for a regular wavelet basis $(\psi_{lk})$. Call $w=(w_l)$ with $0<w_l<\infty$ admissible if $w_l/\sqrt l\to\infty$, and let $\mathcal{M}_0(w)$ be the separable space of sequences $x=(x_{lk})$ with $\max_k|x_{lk}|/w_l\to0$, normed by $\|x\|_{\mathcal{M}(w)}=\sup_l\max_k|x_{lk}|/w_l$. Let the prior be the law of $f=\sum_l\sigma_l\sum_k\phi_{lk}\psi_{lk}$ with $\sigma_l=2^{-l(\alpha+1/2)}$, $\alpha>0$, and $\phi_{lk}$ i.i.d. with a density $\phi$ satisfying $\phi(x)\le Ce^{-ax^2}$ for some $a,C>0$. Let $f_0\in C^\beta$, $\beta>0$, satisfy $\sup_{l,k}|f_{0,lk}|/\sigma_l\le M$, and let $\phi$ be continuous and bounded below by $c_\phi>0$ on $(-\tau,\tau)$ for some $\tau>M$. Then for every admissible $w$,

$$
\beta_{\mathcal{M}_0(w)}\Bigl(\mathcal{L}\bigl(\sqrt n(f-T_n)\mid X^{(n)}\bigr),\ \mathcal{L}(\mathbb{W})\Bigr)\to0\quad\text{in }P_{f_0}\text{-probability},
$$

where $\beta_{\mathcal{M}_0(w)}$ is the bounded-Lipschitz metric, $\mathbb{W}=(\int\psi_{lk}dW)_{l,k}$ is Gaussian white noise viewed as a tight element of $\mathcal{M}_0(w)$, and the centring $T_n$ is either $X^{(n)}$ or the posterior mean. Consequently, for every bounded linear functional $L$ on $\mathcal{M}_0(w)$, the posterior law of $\sqrt n(L(f)-L(T_n))$ converges weakly in $P_{f_0}$-probability to $N(0,E\,L(\mathbb{W})^2)$.

For $f_0\in C^\beta$, $\alpha\le\beta$ and wavelets with enough regularity and vanishing moments for $C^\beta$, the bound $M=\sup_{l,k}|f_{0,lk}|/\sigma_l$ is finite. Undersmoothing is allowed provided the density condition holds with $\tau>M$. The source proves an analogous result for density estimation with log-density priors truncated at a resolution level; it is not stated here.

## Expansion

Show that white noise is a tight Gaussian element of $\mathcal{M}_0(w)$ exactly when $w_l/\sqrt l$ tends to infinity, without requiring monotonicity, using maxima of Gaussians at each level. Prove that the posterior factorizes over coefficients, and that coordinatewise posteriors satisfy parametric Bernstein–von Mises theorems uniformly over low resolution levels under the prior and truth conditions. Control high levels with posterior contraction and the weights $w_l$, combine via the bounded-Lipschitz characterization of weak convergence, and deduce the functional statement by the continuous mapping theorem.

## Depends on

- [Bernstein-von Mises theorem for regular parametric models](bernstein-von-mises-theorem.md)

## Proof depends on

- [Bernstein-von Mises theorem for regular parametric models](bernstein-von-mises-theorem.md)
- [Freedman's failure of the Bernstein-von Mises theorem in infinite dimensions](freedman-failure-of-infinite-dimensional-bvm.md)

## Sources

- I. Castillo and R. Nickl, *On the Bernstein–von Mises phenomenon for nonparametric Bayes procedures*, Annals of Statistics 42(5) (2014), 1941–1969, Condition 1, Definition 1 and Theorem 2, <https://doi.org/10.1214/14-AOS1246>.
