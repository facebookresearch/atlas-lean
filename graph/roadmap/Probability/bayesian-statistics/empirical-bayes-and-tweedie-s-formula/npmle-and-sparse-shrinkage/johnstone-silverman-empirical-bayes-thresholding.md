# Johnstone-Silverman empirical Bayes thresholding for sparse sequences

A spike-and-heavy-tailed-slab prior with mixing weight chosen by marginal maximum likelihood yields a posterior median thresholding rule that is simultaneously near minimax over the sparsity classes below, up to an additive logarithmic term.

**Theorem (Johnstone–Silverman).** Let $X\sim N_n(\mu,I_n)$. Use the mixture prior $\mu_i\overset{iid}{\sim}(1-w)\delta_0+w\gamma$ with the Laplace slab $\gamma(u)=\tfrac12e^{-|u|}$, let $g=\gamma*\varphi$, and let $\hat w$ maximize the marginal log-likelihood $\sum_i\log\{(1-w)\varphi(X_i)+wg(X_i)\}$ over $w\in[w_n,1]$, where $w_n$ is the weight whose posterior-median threshold equals $\sqrt{2\log n}$. Let $t(w)$ be the threshold of the posterior median rule for weight $w$, and let $\hat\mu_i=\delta(X_i,t(\hat w))$ for a thresholding rule $\delta(x,t)$ that is odd and nondecreasing in $x$, satisfies $0\le\delta(x,t)\le x$ for $x\ge0$, and has the bounded shrinkage property ($\delta(x,t)=0$ for $|x|\le t$, $|\delta(x,t)-x|\le t+b$ for all $x$, for a constant $b$), for example the posterior median, hard or soft thresholding. For $0<q\le2$ let $R_q(\hat\mu,\mu)=\sum_iE|\hat\mu_i-\mu_i|^q$, and for $0<p\le2$ let $\ell_p[\eta]=\{\mu:n^{-1}\sum_i|\mu_i|^p\le\eta^p\}$ (with $\ell_0[\eta]=\{\mu:n^{-1}\#\{i:\mu_i\ne0\}\le\eta\}$). Then:

1. there is $C_0=C_0(q,b)$ with $n^{-1}\sup_\mu R_q(\hat\mu,\mu)\le C_0$;
2. for $0\le p\le2$, $0<q\le2$ there are $C_1,C_2,\eta_0,n_0$, depending on $p$, $q$ and $b$, such that for $0<\eta\le\eta_0$ and $n\ge n_0$,

$$
\sup_{\mu\in\ell_p[\eta]}n^{-1}R_q(\hat\mu,\mu)\le C_1r_{p,q}(\eta)+C_2n^{-1}(\log n)^{2+(q-p)/2},
$$

where $r_{p,q}(\eta)=\eta^q$ for $0<q\le p$, $r_{p,q}(\eta)=\eta^p(2\log\eta^{-p})^{(q-p)/2}$ for $0<p<q$, and $r_{0,q}(\eta)=\eta(2\log\eta^{-1})^{q/2}$; $r_{p,q}(\eta_n)$ is the asymptotic minimax risk over $\ell_p[\eta_n]$ when $\eta_n\to0$ not too fast. For $q\in(1,2]$ the same holds for the posterior mean.

The source allows any symmetric unimodal slab with $\sup_{u>0}|(\log\gamma)'(u)|<\infty$, $u^2\gamma(u)$ bounded and a regular tail condition; the Laplace slab is a named member of that class.

## Expansion

Derive the posterior median under the spike-and-slab prior and prove the threshold property, with threshold $t(w)$ decreasing in $w$. For the marginal maximum likelihood weight, bound the probabilities of thresholds outside deterministic limits and use risk bounds uniform inside them, separately for small and large coordinates.

## Depends on

- [Soft thresholding](../../../../ComputerScience/machine-learning/supervised-learning/least-squares-ridge-and-lasso-regression/soft-threshold.md)

## Proof depends on

- [Soft thresholding](../../../../ComputerScience/machine-learning/supervised-learning/least-squares-ridge-and-lasso-regression/soft-threshold.md)

## Sources

- I. M. Johnstone and B. W. Silverman, *Needles and straw in haystacks: empirical Bayes estimates of possibly sparse sequences*, Annals of Statistics 32(4) (2004), 1594–1649, Theorem 1, <https://doi.org/10.1214/009053604000000030>.
