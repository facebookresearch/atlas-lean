# Regularized M-estimation in the proportional regime

The setting of the Thrampoulidis–Abbasi–Hassibi Master Theorem: linear models with Gaussian design whose dimensions grow proportionally, a convex loss and a convex regularizer, and the summary functionals and scalar objective built from Moreau envelopes.

**Definition (Generalized M-estimator in the linear asymptotic regime; Thrampoulidis, §4.1 and §4.2).**

1. (Moreau envelope.) For a function $\omega : \mathbb{R}^d \to \mathbb{R}$, a point $u \in \mathbb{R}^d$ and $\tau > 0$, the Moreau envelope of $\omega$ at $u$ with parameter $\tau$ is

    $$
    e_\omega(u; \tau) := \min_{v \in \mathbb{R}^d} \Bigl\{\frac{1}{2\tau}\|u - v\|_2^2 + \omega(v)\Bigr\}.
    $$

    For a convex $\omega$, $\partial\omega(v)$ is its subdifferential at $v$ and $\omega^*(s) := \sup_{x}\{s^\top x - \omega(x)\}$ its Fenchel conjugate.

2. (Problem instances.) A sequence of problem instances, indexed by $n \in \mathbb{N}$, consists for each $n$ of an integer $m = m^{(n)}$, with $m/n \to \delta \in (0, \infty)$ as $n \to \infty$, and of:
    - a measurement matrix $A \in \mathbb{R}^{m \times n}$ with i.i.d. $\mathcal{N}(0, 1/n)$ entries;
    - an unknown signal $x_0 \in \mathbb{R}^n$ drawn from a probability density $p_{x_0}$ on $\mathbb{R}^n$ whose one-dimensional marginals do not depend on $n$ (its entries need not be i.i.d.), independent of $A$;
    - a noise vector $z \in \mathbb{R}^m$ drawn from a probability distribution $p_z$ on $\mathbb{R}^m$ whose one-dimensional marginals do not depend on $n$, independent of $A$;
    - a regularizer $f : \mathbb{R}^n \to \mathbb{R}$ that is proper, continuous and convex;
    - a loss $\mathcal{L} : \mathbb{R}^m \to \mathbb{R}$ that is proper, continuous and convex, with $\min_{v} \mathcal{L}(v) = 0$, and normalized so that for every constant $c > 0$ there is a constant $C > 0$ with $\sup_{s \in \partial\mathcal{L}(v)} \|s\|_2 \le C\sqrt{n}$ whenever $\|v\|_2 \le c\sqrt{n}$, for all $n$.

    For a fixed $\lambda > 0$, the observations are $y := A x_0 + z$, and a generalized M-estimator is any minimizer

    $$
    \hat{x} \in \arg\min_{x \in \mathbb{R}^n} \Bigl\{\mathcal{L}(y - A x) + \lambda f(x)\Bigr\}.
    $$

    Its squared error is $\frac{1}{n}\|\hat{x} - x_0\|_2^2$.

3. (Assumption 1, summary functionals.) Let $g \sim \mathcal{N}(0, I_m)$ and $h \sim \mathcal{N}(0, I_n)$ be standard Gaussian vectors, independent of each other and of $z$ and $x_0$; convergence in probability below is over $z$, $x_0$, $g$ and $h$. Assumption 1 holds if:
    - (a) there are continuous functions $L, F : \mathbb{R} \times \mathbb{R}_{>0} \to \mathbb{R}$ such that, for all $c \in \mathbb{R}$ and $\tau > 0$,

        $$
        \frac{1}{m}\Bigl\{e_{\mathcal{L}}(c g + z; \tau) - \mathcal{L}(z)\Bigr\} \xrightarrow{\;P\;} L(c, \tau)
        \quad\text{and}\quad
        \frac{1}{n}\Bigl\{e_f(c h + x_0; \tau) - f(x_0)\Bigr\} \xrightarrow{\;P\;} F(c, \tau);
        $$

    - (b) at least one of the following holds: there is a constant $C > 0$ with $\|z\|_2/\sqrt{m} \le C$ with probability tending to $1$, or $\sup_{v \in \mathbb{R}^m}\sup_{s \in \partial\mathcal{L}(v)} \|s\|_2 < \infty$ for all $m$.

4. (Assumption 2, properties of $L$ and $F$.) Assumption 2 holds if:
    - (a) $\lim_{\tau \to 0^+} F(\tau, \tau) = 0$, and $\lim_{c \to +\infty}\bigl\{\frac{c^2}{2\tau} - F(c, \tau)\bigr\} = +\infty$ for all $\tau > 0$;
    - (b) $\lim_{\tau \to 0^+} L(\alpha, \tau) < +\infty$ for every $\alpha$, $\lim_{\tau \to 0^+} L(0, \tau) = 0$, and $-\infty < L_{2,+}(0, 0) := \lim_{\tau \to 0^+} L_{2,-}(0, \tau) \le 0$, where $L_{2,-}(0, \tau)$ is the left derivative of $L$ in its second argument at $(0, \tau)$;
    - (c) $\frac{1}{m}\mathcal{L}(z) \xrightarrow{P} L_0 \in [0, \infty]$, and $L_0 = -\lim_{\tau \to +\infty} L(c, \tau) \ge -L(c, \tau')$ for all $c \in \mathbb{R}$ and $\tau' > 0$; here $X^{(n)} \xrightarrow{P} +\infty$ means $\mathbb{P}(X^{(n)} > M) \to 1$ for every $M > 0$;
    - (d) if $L_0 = +\infty$, then $\lim_{\tau \to +\infty} L(c, \tau)/\tau = 0$ for all $c \in \mathbb{R}$.

5. (Scalar performance optimization.) For $\alpha \ge 0$, $\tau_g > 0$, $\beta \ge 0$ and $\tau_h > 0$, let

    $$
    \mathcal{D}(\alpha, \tau_g, \beta, \tau_h) := \frac{\beta\tau_g}{2} + \delta \cdot L\Bigl(\alpha, \frac{\tau_g}{\beta}\Bigr) - \frac{\alpha\tau_h}{2} - \frac{\alpha\beta^2}{2\tau_h} + \lambda \cdot F\Bigl(\frac{\alpha\beta}{\tau_h}, \frac{\alpha\lambda}{\tau_h}\Bigr),
    $$

    where the terms involving division by $\alpha$ or $\beta$ take their limiting values at $\alpha = 0$ and $\beta = 0$: $\mathcal{D}(0, \tau_g, \beta, \tau_h) = \lim_{\alpha \to 0^+}\mathcal{D}(\alpha, \tau_g, \beta, \tau_h)$ and $\mathcal{D}(\alpha, \tau_g, 0, \tau_h) = \lim_{\beta \to 0^+}\mathcal{D}(\alpha, \tau_g, \beta, \tau_h)$. The scalar performance optimization (SPO) problem is

    $$
    \inf_{\alpha \ge 0,\, \tau_g > 0}\; \sup_{\beta \ge 0,\, \tau_h > 0}\; \mathcal{D}(\alpha, \tau_g, \beta, \tau_h).
    $$

## Depends on

- [Fenchel conjugate](../../../Analysis/convex-analysis-and-variations/optimality-conditions-duality-and-subdifferentials/fenchel-moreau-theorem/fenchel-conj.md): the conjugate $\omega^*$

## Proof depends on

None.

## Sources

- C. Thrampoulidis, *Recovering Structured Signals in High Dimensions via Non-Smooth Convex Optimization: Precise Performance Analysis*, Ph.D. thesis, California Institute of Technology, 2016 (defended May 17, 2016), [doi:10.7907/Z998850V](https://doi.org/10.7907/Z998850V), <https://thesis.caltech.edu/9836/07/main.pdf>: Chapter 4, §4.1, the notation (p. 42: the Moreau envelope and the Fenchel conjugate), the setup (pp. 42–43, with the estimator (4.3)) and the squared error (p. 44), and §4.2, Assumption 4.2.1 with footnote 2 (p. 44), eq. (4.4) with remark (iii) (p. 45) and Assumption 4.2.2 with the remarks on its notation (pp. 45–46). Assumptions 1 and 2 here are the thesis's Assumptions 4.2.1 and 4.2.2. Where the thesis is loose, this page reads it as its proofs do: it types the loss as 𝓛 : ℝ^n → ℝ (p. 43), read here as ℝ^m; it writes "for all n ∈ ℕ and all constants c > 0 there exists constant C > 0" (p. 43), read here with C independent of n, as the proof of Lemma B.1.2 uses it (p. 196); its Assumption 4.2.1(a) places "For all c ∈ ℝ and τ > 0" before "there exist continuous functions L … and F" (p. 44), read here with L and F fixed; and it leaves α free in Assumption 4.2.2(b) (p. 46), read here for every α, as the proof of Lemma B.1.5 uses it (p. 203). Footnote 2 (p. 44) says "The convergence above is in probability over z ∼ p_z, x_0 ∼ p_{x_0}, g ∼ N(0, I_m) and h ∼ N(0, I_n)"; this page reads it as taking g and h independent of each other and of z and x₀.
- C. Thrampoulidis, E. Abbasi, and B. Hassibi, "Precise Error Analysis of Regularized $M$-estimators in High-dimensions", [arXiv:1601.06233v1](https://arxiv.org/abs/1601.06233v1) (January 2016), cited in the thesis as [TAH16]: the same definitions and assumptions in §2.1–§3.2 (pp. 5–7), as Assumptions 1 and 2 and eq. (3). A revised version appeared in *IEEE Transactions on Information Theory* 64 (2018), 5592–5628, [doi:10.1109/TIT.2018.2840720](https://doi.org/10.1109/TIT.2018.2840720); it was not read, and nothing here rests on it.
