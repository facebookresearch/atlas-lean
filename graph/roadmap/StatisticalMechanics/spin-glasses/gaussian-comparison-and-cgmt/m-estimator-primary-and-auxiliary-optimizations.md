# Primary and auxiliary optimizations for a regularized M-estimator

The error vector of a regularized M-estimator, written as a bounded convex–concave min-max problem in which the Gaussian design enters bilinearly, its Gaussian auxiliary problem, and the scalar objective that problem reduces to.

Work in the setting of [regularized M-estimation in the proportional regime](regularized-m-estimation-proportional-regime.md), with $g \sim \mathcal{N}(0, I_m)$ and $h \sim \mathcal{N}(0, I_n)$ standard Gaussian vectors, and fix constants $K_\alpha > 0$ and $K_\beta > 0$. Put $S_w := \{w \in \mathbb{R}^n : \|w\|_2 \le K_\alpha\}$ and $S_u := \{u \in \mathbb{R}^m : \|u\|_2 \le K_\beta\}$.

**Definition (Primary and auxiliary optimizations of the M-estimator; Thrampoulidis, Appendix B.1).**

1. (Error problem.) With the change of variables $w := (x - x_0)/\sqrt{n}$, the error vector $\hat{w} := (\hat{x} - x_0)/\sqrt{n}$ is a minimizer of

    $$
    M(w) := \frac{1}{n}\Bigl\{\mathcal{L}\bigl(z - \sqrt{n} A w\bigr) + \lambda f\bigl(x_0 + \sqrt{n} w\bigr)\Bigr\},
    $$

    and $\hat{w}^B$ denotes a minimizer of $M$ over $w \in S_w$.

2. (Lagrange form.) Writing $v = z - \sqrt{n} A w$ as a constraint with dual variable $u \in \mathbb{R}^m$ gives the min-max problem

    $$
    \min_{w \in S_w,\, v \in \mathbb{R}^m}\; \max_{u \in \mathbb{R}^m}\; \frac{1}{\sqrt{n}}\Bigl\{-u^\top(\sqrt{n} A) w + u^\top z - u^\top v\Bigr\} + \frac{1}{n}\Bigl\{\mathcal{L}(v) + \lambda f\bigl(x_0 + \sqrt{n} w\bigr)\Bigr\},
    $$

    and its bounded version is the same problem with the maximum over $u \in S_u$ only.

3. (Primary optimization, PO.) Writing $f$ through its Fenchel conjugate in the bounded version gives the PO

    $$
    \min_{w \in S_w,\, v}\; \max_{u \in S_u,\, s}\; \frac{1}{\sqrt{n}}\Bigl\{-u^\top(\sqrt{n} A) w + u^\top z - u^\top v\Bigr\} + \frac{1}{n}\Bigl\{\mathcal{L}(v) + \lambda s^\top x_0 + \lambda\sqrt{n}\, s^\top w - \lambda f^*(s)\Bigr\},
    $$

    in which $\sqrt{n} A$ has i.i.d. standard normal entries and enters only through the bilinear term $u^\top(\sqrt{n} A) w$.

4. (Auxiliary optimization, AO.) The AO of this PO, with the order of its optimizations rearranged, has optimal value

    $$
    \phi(g, h) := \max_{0 \le \beta \le K_\beta,\; s}\;\; \min_{\|w\|_2 \le K_\alpha,\; v}\;\; \max_{\|u\|_2 = \beta}\;\; \frac{1}{\sqrt{n}}\bigl(\|w\|_2\, g + z - v\bigr)^\top u - \frac{1}{\sqrt{n}}\|u\|_2\, h^\top w + \frac{1}{n}\mathcal{L}(v) + \frac{\lambda}{n} s^\top x_0 + \frac{\lambda}{\sqrt{n}} s^\top w - \frac{\lambda}{n} f^*(s).
    $$

    For a set $\mathcal{S} \subseteq \mathbb{R}^n$, $\phi_{\mathcal{S}^c}(g, h)$ is the optimal value of the same problem with the minimization over $w$ further restricted to $w \notin \mathcal{S}$.

5. (Scalar objective.) For $\alpha \ge 0$, $\tau_g > 0$, $\beta \ge 0$ and $\tau_h > 0$, let

    $$
    \mathcal{R}_n(\alpha, \tau_g, \beta, \tau_h) := \frac{\beta\tau_g}{2} + \frac{1}{n}\Bigl\{e_{\mathcal{L}}\Bigl(\alpha g + z; \frac{\tau_g}{\beta}\Bigr) - \mathcal{L}(z)\Bigr\} - \Bigl[\frac{\alpha\tau_h}{2} + \frac{\beta^2\alpha}{2\tau_h}\frac{\|h\|_2^2}{n} - \frac{\lambda}{n}\Bigl\{e_f\Bigl(\frac{\beta\alpha}{\tau_h} h + x_0; \frac{\alpha\lambda}{\tau_h}\Bigr) - f(x_0)\Bigr\}\Bigr]
    $$

    for $\alpha > 0$, where the bracket is replaced by $0$ when $\alpha = 0$, and the terms involving division by $\beta$ take their limiting values at $\beta = 0$. For $\mathcal{A} \subseteq [0, \infty)$, let

    $$
    \phi^{(n)}_{\mathcal{A}} := \inf_{\alpha \in \mathcal{A},\, \tau_g > 0}\; \sup_{0 \le \beta \le K_\beta,\, \tau_h > 0}\; \mathcal{R}_n(\alpha, \tau_g, \beta, \tau_h).
    $$

6. (Deterministic scalar problem.) For $\mathcal{A} \subseteq [0, \infty)$, let

    $$
    \bar{\phi}_{\mathcal{A}} := \inf_{\alpha \in \mathcal{A},\, \tau_g > 0}\; \sup_{\beta \ge 0,\, \tau_h > 0}\; \mathcal{D}(\alpha, \tau_g, \beta, \tau_h),
    $$

    where $\mathcal{D}$ is the scalar performance objective, with the values $\frac{\beta\tau_g}{2} + \delta L(\alpha, \frac{\tau_g}{\beta})$ replaced by $-\delta L_0$ when $\beta = 0$, and $\frac{\alpha\tau_h}{2} + \frac{\alpha\beta^2}{2\tau_h} - \lambda F(\frac{\alpha\beta}{\tau_h}, \frac{\alpha\lambda}{\tau_h})$ replaced by $0$ when $\alpha = 0$.

## Depends on

- [Regularized M-estimation in the proportional regime](regularized-m-estimation-proportional-regime.md): the model, the estimator, the Moreau envelope, $L_0$ and the scalar performance objective $\mathcal{D}$
- [Primary and auxiliary Gaussian bilinear min-max problems](gaussian-bilinear-primary-and-auxiliary-optimization.md): the primary and auxiliary optimizations this specializes

## Proof depends on

None.

## Sources

- C. Thrampoulidis, *Recovering Structured Signals in High Dimensions via Non-Smooth Convex Optimization: Precise Performance Analysis*, Ph.D. thesis, California Institute of Technology, 2016 (defended May 17, 2016), [doi:10.7907/Z998850V](https://doi.org/10.7907/Z998850V), <https://thesis.caltech.edu/9836/07/main.pdf>: Appendix B.1, eq. (B.1) (p. 189), eqs. (B.2)–(B.4) (p. 190), eqs. (B.5)–(B.6) (p. 191), eq. (B.8) and the restricted value of Lemma B.1.3 (pp. 192–193), eq. (B.10) (p. 194) and eqs. (B.11)–(B.12) (p. 195). The thesis states the β = 0 convention for 𝒟 (p. 45, remark (iii)); ℛ_n is read the same way, as the proof of Lemma B.1.5 evaluates it at β = 0 (p. 203).
- C. Thrampoulidis, E. Abbasi, and B. Hassibi, "Precise Error Analysis of Regularized $M$-estimators in High-dimensions", [arXiv:1601.06233v1](https://arxiv.org/abs/1601.06233v1) (January 2016), cited in the thesis as [TAH16]: the same problems in Appendix A, eqs. (64)–(75) (pp. 39–43). A revised version appeared in *IEEE Transactions on Information Theory* 64 (2018), 5592–5628, [doi:10.1109/TIT.2018.2840720](https://doi.org/10.1109/TIT.2018.2840720); it was not read, and nothing here rests on it.
