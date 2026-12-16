# Heterogeneity-independent convergence of SCAFFOLD under partial participation

Without any bounded gradient-dissimilarity assumption on site heterogeneity, warm-started SCAFFOLD ($c_m^{(0)} = \nabla F_m(w^{(0)})$) eliminates client drift and reaches accuracy $\epsilon$ in $\tilde{O}(\sigma^2/(\mu K S \epsilon) + L/\mu + M/S)$ strongly convex rounds and $\tilde{O}(\sigma^2 D^2/(K S \epsilon^2) + L D^2/\epsilon + M F_0 / S)$ convex rounds.

Let $F(w) = \frac{1}{M} \sum_{m=1}^M F_m(w)$ where every site objective $F_m : \mathbb{R}^d \to \mathbb{R}$ is $L$-smooth (and convex in items 1–2 below) with unbiased stochastic gradients of variance at most $\sigma^2 \ge 0$ and **arbitrary** inter-site heterogeneity (no bound $G$ or $B$ is assumed on $\nabla F_m - \nabla F$). Let $w^* \in \arg\min_{w} F(w)$, $D^2 = \|w^{(0)} - w^*\|_2^2$, and $F_0 = F(w^{(0)}) - F(w^*)$. Assume control variates are initialized at $w^{(0)}$ via $c_m^{(0)} = \nabla F_m(w^{(0)})$ (the source notes that this initialization bounds the initial control-lag term in terms of $F_0$; Appendix E.1).

Running SCAFFOLD for $R \ge 1$ rounds with $K \ge 1$ local steps, uniform without-replacement participation of $S \in \{1, \dots, M\}$ sites per round, $\eta_g = \sqrt{S}$, and appropriately bounded local step size $\eta_l$ yields an averaged iterate $\bar{w}^{(R)}$ satisfying (Karimireddy et al. 2020, Theorem III):

1. **Strongly convex (every $F_m$ is $\mu$-strongly convex, $0 < \mu \le L$):** reaching $\mathbb{E}[F(\bar{w}^{(R)}) - F(w^*)] \le \epsilon$ requires

$$
R = \tilde{O}\!\left(\frac{\sigma^2}{\mu K S \epsilon} + \frac{L}{\mu} + \frac{M}{S}\right).
$$

2. **General convex ($\mu = 0$; following Theorem III as printed, with $M F_0 / S$ without a $1/\epsilon$ factor; Appendix E, Theorem VII's error bound gives $M F_0 / (S \epsilon)$):** reaching $\mathbb{E}[F(\bar{w}^{(R)}) - F(w^*)] \le \epsilon$ requires

$$
R = \tilde{O}\!\left(\frac{\sigma^2 D^2}{K S \epsilon^2} + \frac{L D^2}{\epsilon} + \frac{M F_0}{S}\right).
$$

3. **Smooth non-convex:** reaching $\mathbb{E}\|\nabla F(\bar{w}^{(R)})\|_2^2 \le \epsilon$ requires $R = O(\frac{L \sigma^2 F_0}{K S \epsilon^2} + (\frac{M}{S})^{2/3} \frac{L F_0}{\epsilon})$. All three round complexities are independent of inter-site heterogeneity $G$.

## Depends on

- [SCAFFOLD control-variate federated optimization algorithm](scaffold-control-variate-algorithm.md)
- [Client drift lower bound for FedAvg under heterogeneity](fedavg-client-drift-lower-bound.md)

## Proof depends on

- [SCAFFOLD control-variate federated optimization algorithm](scaffold-control-variate-algorithm.md)
- [Second-moment bound for the SCAFFOLD server update](scaffold-server-update-second-moment-bound.md)
- [Control-lag recursion for SCAFFOLD](scaffold-control-lag-recursion.md)

## Expansion

- Prove that, with $f_i$, $\beta$, $\sigma^2$, $x^r$, $x^*$, $\mathcal E_r$ and $\mathcal C_{r-1}$ as on [Second-moment bound for the SCAFFOLD server update](scaffold-server-update-second-moment-bound.md), if assumptions A3–A5 hold, $\eta_g\ge1$, $\eta_l\le1/(81\beta K\eta_g)$ and $\widetilde\eta=K\eta_g\eta_l$, then $3\beta\widetilde\eta\,\mathcal E_r\le\frac{2\widetilde\eta^2}{3}\mathcal C_{r-1}+\frac{\widetilde\eta}{25\eta_g^2}\bigl(\mathbb E[f(x^{r-1})]-f(x^*)\bigr)+\frac{\widetilde\eta^2}{K\eta_g^2}\sigma^2$ (Karimireddy et al., 2020, Appendix E.1, Lemma 13).
- Prove that, in the notation of [Second-moment bound for the SCAFFOLD server update](scaffold-server-update-second-moment-bound.md) with strong-convexity constant $\mu\ge0$ from A3, if assumptions A3–A5 hold, $\eta_g\ge1$, $\eta_l\le\min\bigl(\frac1{81\beta K\eta_g},\frac{S}{15\mu NK\eta_g}\bigr)$ and $\widetilde\eta=K\eta_g\eta_l$, then $\mathbb E\bigl[\|x^r-x^*\|^2+\frac{9N\widetilde\eta^2}{S}\mathcal C_r\bigr]\le\bigl(1-\frac{\mu\widetilde\eta}{2}\bigr)\bigl(\mathbb E\|x^{r-1}-x^*\|^2+\frac{9N\widetilde\eta^2}{S}\mathcal C_{r-1}\bigr)-\widetilde\eta\bigl(\mathbb E[f(x^{r-1})]-f(x^*)\bigr)+\frac{12\widetilde\eta^2}{KS}\bigl(1+\frac{S}{\eta_g^2}\bigr)\sigma^2$ (Karimireddy et al., 2020, Appendix E.1, Lemma 14).
- Define, for the SCAFFOLD iterates of [Second-moment bound for the SCAFFOLD server update](scaffold-server-update-second-moment-bound.md), the lag points $\alpha_{i,k-1}^0=x^0$ and, for $r\ge1$, $\alpha_{i,k-1}^r=y_{i,k-1}^r$ if client $i$ participates in round $r$ and $\alpha_{i,k-1}^r=\alpha_{i,k-1}^{r-1}$ otherwise, and the control-variate error $\Xi_r=\frac1{KN}\sum_{k=1}^K\sum_{i=1}^N\mathbb E\|\alpha_{i,k-1}^r-x^r\|^2$ (Karimireddy et al., 2020, Appendix E.2, Equations (26)–(27)).
- Prove that, in the notation above, if assumptions A4–A5 hold and $\widetilde\eta=\eta_l\eta_gK\in[0,1/\beta]$, then $\mathbb E\|\mathbb E_{r-1}[x^r]-x^{r-1}\|^2\le2\widetilde\eta^2\beta^2\mathcal E_r+2\widetilde\eta^2\,\mathbb E\|\nabla f(x^{r-1})\|^2$ (Karimireddy et al., 2020, Appendix E.2, Lemma 15, first statement).
- Prove that, in the notation above, if assumptions A4–A5 hold and $\widetilde\eta=\eta_l\eta_gK\in[0,1/\beta]$, then $\mathbb E\|x^r-x^{r-1}\|^2\le4\widetilde\eta^2\beta^2\mathcal E_r+8\widetilde\eta^2\beta^2\Xi_{r-1}+4\widetilde\eta^2\,\mathbb E\|\nabla f(x^{r-1})\|^2+\frac{9\widetilde\eta^2\sigma^2}{KS}$ (Karimireddy et al., 2020, Appendix E.2, Lemma 15, second statement).
- Prove that, in the notation above, if assumptions A4–A5 hold, $\alpha\in[\frac12,1]$ and $\widetilde\eta=\eta_l\eta_gK\le\frac1{24\beta}\bigl(\frac SN\bigr)^{\alpha}$, then $\Xi_r\le\bigl(1-\frac{17S}{36N}\bigr)\Xi_{r-1}+\frac1{48\beta^2}\bigl(\frac SN\bigr)^{2\alpha-1}\|\nabla f(x^{r-1})\|^2+\frac{97}{48}\bigl(\frac SN\bigr)^{2\alpha-1}\mathcal E_r+\frac{S}{N\beta^2}\cdot\frac{\sigma^2}{32KS}$ (Karimireddy et al., 2020, Appendix E.2, Lemma 16).
- Prove that, in the notation above, if assumptions A4–A5 hold, $\eta_g\ge1$ and $\eta_l\le1/(24\beta K\eta_g)$, then $\frac53\beta^2\widetilde\eta\,\mathcal E_r\le\frac53\beta^3\widetilde\eta^2\,\Xi_{r-1}+\frac{\widetilde\eta}{24\eta_g^2}\,\mathbb E\|\nabla f(x^{r-1})\|^2+\frac{\widetilde\eta^2\beta}{4K\eta_g^2}\sigma^2$ (Karimireddy et al., 2020, Appendix E.2, Lemma 17).
- Prove that, in the notation above, if assumptions A4–A5 hold and $\widetilde\eta=K\eta_g\eta_l\le\frac1{24\beta}\bigl(\frac SN\bigr)^{2/3}$, then $\mathbb E[f(x^r)]+12\beta^3\widetilde\eta^2\frac NS\,\Xi_r\le\mathbb E[f(x^{r-1})]+12\beta^3\widetilde\eta^2\frac NS\,\Xi_{r-1}+\frac{5\beta\widetilde\eta^2\sigma^2}{KS}\bigl(1+\frac S{\eta_g^2}\bigr)-\frac{\widetilde\eta}{14}\,\mathbb E\|\nabla f(x^{r-1})\|^2$ (Karimireddy et al., 2020, Appendix E.2, Lemma 18).

## Sources

- S. P. Karimireddy, S. Kale, M. Mohri, S. Reddi, S. Stich, and A. T. Suresh, *SCAFFOLD: Stochastic controlled averaging for federated learning*, Proceedings of the 37th International Conference on Machine Learning (ICML 2020), PMLR 119 (2020), 5132–5143, [PMLR](https://proceedings.mlr.press/v119/karimireddy20a.html), Section 5, Theorem III and Appendix E.
