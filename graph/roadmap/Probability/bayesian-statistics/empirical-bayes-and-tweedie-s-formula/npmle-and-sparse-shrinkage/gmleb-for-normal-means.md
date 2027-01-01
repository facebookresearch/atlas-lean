# General maximum likelihood empirical Bayes for normal means

Plugging the Kiefer-Wolfowitz NPMLE of the mixing distribution into Tweedie's formula gives an empirical Bayes estimator of normal means whose risk matches the oracle Bayes risk up to an additive error.

**Theorem (Jiang–Zhang).** Let $X\sim N_n(\theta,I_n)$ with deterministic $\theta\in\mathbb{R}^n$. Let $\mathcal{G}$ be the set of all probability distributions on $\mathbb{R}$, $f_G(x)=\int\varphi(x-u)G(du)$, and let $\hat G_n$ be any (measurable) approximate generalized maximum likelihood estimator in the sense

$$
\hat G_n\in\mathcal{G},\qquad \prod_{i=1}^nf_{\hat G_n}(X_i)\ \ge\ q_n\sup_{G\in\mathcal{G}}\prod_{i=1}^nf_G(X_i),\qquad q_n=\min\Bigl\{\frac{e\sqrt{2\pi}}{n^2},1\Bigr\}.
$$

Let $\hat\theta_i=X_i+f'_{\hat G_n}(X_i)/f_{\hat G_n}(X_i)$, $L_n(\hat\theta,\theta)=n^{-1}\sum_i(\hat\theta_i-\theta_i)^2$, $\Theta_{p,C,n}=\{\theta\in\mathbb{R}^n:n^{-1}\sum_i|\theta_i|^p\le C^p\}$ for $0<p<\infty$, and $R_n(\Theta)=\inf_{\tilde\theta}\sup_{\theta\in\Theta}E_\theta L_n(\tilde\theta,\theta)$. If $C_n$ satisfies

$$
\frac{n^{1/(p\wedge2)}C_n}{(\log n)^{\kappa_1(p)}}\to\infty,\qquad \frac{C_n}{n}(\log n)^{\kappa_2(p)}\to0,
$$

with $\kappa_1(p)=\tfrac12+\tfrac4p+\tfrac3{p^2}$ for $p<2$, $\kappa_1(2)=\tfrac{13}4$, $\kappa_1(p)=\tfrac52$ for $p>2$, and $\kappa_2(p)=\tfrac92+\tfrac4p$, then

$$
\sup_{\theta\in\Theta_{p,C_n,n}}E_\theta L_n(\hat\theta,\theta)=(1+o(1))\,R_n(\Theta_{p,C_n,n})\qquad(n\to\infty).
$$

The estimator needs no knowledge of $p$ or $C_n$, so it is adaptively minimax over this whole range of $\ell_p$ balls. The source also proves an oracle inequality comparing $\hat\theta$ with the Bayes rule for the empirical distribution of $\theta$, which underlies the theorem.

## Expansion

Recall Tweedie's formula for the posterior mean in the normal location model and the compound decision formulation, where the oracle separable rule is the Bayes rule for $G_n$. Prove a Hellinger rate for $f_{\hat G_n}$ against $f_{G_n}$ via entropy bounds for Gaussian mixtures and a large deviation inequality for the NPMLE. Convert Hellinger accuracy of the marginal into risk regret for Tweedie's formula, using regularization of $f$ at small values. Combine with bounds on $R(G_n)$ over $\ell_p$ balls.

## Depends on

- [Kiefer-Wolfowitz consistency of the nonparametric MLE of a mixing distribution](kiefer-wolfowitz-npmle-consistency.md)
- [Tweedie's formula](../gaussian-posterior-mean-eq-add-mul-deriv.md)

## Proof depends on

- [Kiefer-Wolfowitz consistency of the nonparametric MLE of a mixing distribution](kiefer-wolfowitz-npmle-consistency.md)
- [Tweedie's formula](../gaussian-posterior-mean-eq-add-mul-deriv.md)
- [Marginal density of a Gaussian location mixture](../gaussian-mixture-density.md)

## Sources

- W. Jiang and C.-H. Zhang, *General maximum likelihood empirical Bayes estimation of normal means*, Annals of Statistics 37(4) (2009), 1647–1684, <https://doi.org/10.1214/08-AOS638>.
