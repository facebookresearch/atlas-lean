# Fröhlich–Simon–Spencer infrared bound for the O(N) model on the periodic torus

At every nonzero momentum, the mean squared Fourier mode of the spin field of the nearest-neighbour $O(N)$ model on an even periodic torus is at most $N / (2 \beta E(k))$.

Let $d \ge 1$, $N \ge 1$, let $L \ge 2$ be even and let $\beta > 0$. With the Gibbs measure $\mu_{L,\beta}$, the Fourier modes $\hat{S}(k)$ and the dispersion $E(k)$ of the [$O(N)$ model on the periodic torus](classical-o-n-model-on-the-periodic-torus.md):

**Theorem (infrared bound).** For every nonzero momentum $k \in \mathbb{T}_L^{*d} \setminus \{0\}$,

$$
\big\langle \|\hat{S}(k)\|_2^2 \big\rangle_{L,\beta} \le \frac{N}{2 \beta E(k)}.
$$

## Depends on

- [Classical O(N) spin model on the periodic torus](classical-o-n-model-on-the-periodic-torus.md): the Gibbs measure $\mu_{L,\beta}$, the Fourier modes $\hat{S}(k)$ and the dispersion $E(k)$

## Proof depends on

- [Gaussian domination for the O(N) model on the periodic torus](gaussian-domination-for-the-o-n-torus-model.md): the inequality $Z_L(h) \le Z_L(0)$

## Expansion

Expanding $\exp(-\tfrac{\beta}{2}|S_x - S_y + h_x - h_y|^2)$ gives $Z_L(th)/Z_L(0) = \langle e^{-\beta t D(h)} \rangle_{L,\beta}\, e^{-\frac{\beta}{2} t^2 Q(h)}$, where $D(h) = \sum_{x,j} (S_x - S_{x+e_j}) \cdot (h_x - h_{x+e_j})$ and $Q(h) = \sum_{x,j} |h_x - h_{x+e_j}|^2$. The measure $\mu_{L,\beta}$ is invariant under $S \mapsto -S$, so $\langle D(h) \rangle = 0$, and comparing the coefficients of $t^2$ in $Z_L(th) \le Z_L(0)$ gives $\langle D(h)^2 \rangle \le Q(h)/\beta$. For $h_x = v_x \hat{e}_i$ with $v$ real, one has $D(h) = \sum_x u_x S_x^i$ with $u = -\Delta v$ and $Q(h) = \langle v, -\Delta v \rangle$, where $-\Delta$ is the discrete Laplacian of the torus, with symbol $2E(k)$; every real $u$ with $\sum_x u_x = 0$ arises. The inequality $\langle D(h)^2 \rangle \le Q(h)/\beta$ then reads $\langle (\sum_x u_x S_x^i)^2 \rangle \le \frac{1}{\beta} \langle u, (-\Delta)^{-1} u \rangle$. Both sides are quadratic forms in $u$, so the inequality extends to complex $u$ with $\sum_x u_x = 0$; for $u_x = e^{i k \cdot x}$ with $k \ne 0$ it is $\langle |\hat{S}^i(k)|^2 \rangle \le 1/(2 \beta E(k))$, and summing over $i = 1, \dots, N$ gives the bound.

## Sources

- M. Biskup, [*Reflection positivity and phase transitions in lattice spin models*](https://arxiv.org/abs/math-ph/0610025v2), arXiv:math-ph/0610025v2 (27 April 2009), Theorem 3.3 (infrared bound), pp. 18–19, whose proof is given in §5.2, pp. 42–43: the expansion of Gaussian domination to second order in $h$, (5.28)–(5.31). The source states the bound, for its inverse temperature $\beta_B$, as $\hat{c}_{L,\beta_B}(k) \le \nu / (2 \beta_B (1 - \hat{J}(k)))$ for the coupling $\hat{J}(k) = \frac{1}{d} \sum_j \cos k_j$ and the correlation transform $\hat{c}_{L,\beta_B}(k) = \sum_x \langle S_0 \cdot S_x \rangle e^{i k \cdot x}$, which equals $\langle \|\hat{S}(k)\|_2^2 \rangle$ here by translation invariance; with $\nu = N$ and $1 - \hat{J}(k) = E(k)/d$ it reads $\langle \|\hat{S}(k)\|_2^2 \rangle \le N d / (2 \beta_B E(k))$. The constant above is the case $\beta_B = d\beta$, the normalization in which its proof ((5.17) and (5.26)–(5.31), with the sums over unordered pairs) gives its displayed constant. Read with the factor $\frac{1}{2}$ and the sum over ordered pairs of (3.1), $\beta_B = 2 d \beta$, and its displayed constant would be a factor $2$ stronger than the bound above; the bound above is the weaker form.
- Biskup, §3.4, p. 24, attributes the infrared bound and its proof by reflection positivity to J. Fröhlich, B. Simon and T. Spencer, "Infrared bounds, phase transitions and continuous symmetry breaking", *Communications in Mathematical Physics* 50 (1976), 79–95, [doi:10.1007/BF01608557](https://doi.org/10.1007/BF01608557).
