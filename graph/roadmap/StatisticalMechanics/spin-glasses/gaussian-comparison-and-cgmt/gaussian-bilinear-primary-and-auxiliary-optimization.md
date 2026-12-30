# Primary and auxiliary Gaussian bilinear min-max problems

Let $m,n$ be nonnegative integers, let $S_w \subseteq \mathbb{R}^n$ and $S_u \subseteq \mathbb{R}^m$, and let $\psi : S_w \times S_u \to \mathbb{R}$ be continuous. The primary value is a function of a matrix $G \in \mathbb{R}^{m \times n}$, and the auxiliary value is a function of vectors $g \in \mathbb{R}^m$ and $h \in \mathbb{R}^n$:

$$
\Phi(G) := \inf_{w \in S_w}\sup_{u \in S_u} \bigl(u^\top G w + \psi(w,u)\bigr),
$$

$$
\phi(g,h) := \inf_{w \in S_w}\sup_{u \in S_u}
\bigl(\|w\|_2\,g^\top u + \|u\|_2\,h^\top w + \psi(w,u)\bigr),
$$

where $\|\cdot\|_2$ is the Euclidean norm. For nonempty compact $S_w$ and $S_u$, the infimum and supremum are a minimum and maximum. In general, an infimum of an empty or unbounded-below set and a supremum of an empty or unbounded-above set are each taken to be zero. At dimension zero, the Euclidean space consists of just the zero vector. The definitions are deterministic. In the usual Gaussian setting with positive dimensions, the entries of $G$ are independent standard normals, and $g$ and $h$ are independent standard Gaussian vectors.

## Covariance comparison

Take a standard normal scalar $\gamma$ independent of $G$, and let

$$
X(w,u) := u^\top G w + \gamma\|w\|_2\|u\|_2,
\qquad
Y(w,u) := \|w\|_2\,g^\top u + \|u\|_2\,h^\top w.
$$

The two fields are centered Gaussian fields. Both have variance $2\|w\|_2^2\|u\|_2^2$ at $(w,u)$. Writing $\langle\cdot,\cdot\rangle$ for the Euclidean inner product, for any $(w,u)$ and $(w',u')$,

$$
\mathbb{E}[X(w,u)X(w',u')] - \mathbb{E}[Y(w,u)Y(w',u')]
= \bigl(\|w\|_2\|w'\|_2 - \langle w,w'\rangle\bigr)
  \bigl(\|u\|_2\|u'\|_2 - \langle u,u'\rangle\bigr) \geq 0.
$$

The difference is zero whenever $w = w'$ or $u = u'$. These field properties are proved in `ProbabilityTheory.gaussianBilinearMinMax_covariance`.

## Background

- [Gordon's min-max Gaussian comparison inequality](gordon-min-max-gaussian-inequality.md)

## Sources

- C. Thrampoulidis, S. Oymak, and B. Hassibi, "Regularized Linear Regression: A Precise Analysis of the Estimation Error", *Proceedings of Machine Learning Research (COLT)* 40 (2015), 1683–1709, §2–3, [PMLR v40](https://proceedings.mlr.press/v40/Thrampoulidis15.html).
- C. Thrampoulidis, E. Abbasi, and B. Hassibi, "Precise Error Analysis of Regularized $M$-Estimators in High Dimensions", *IEEE Transactions on Information Theory* 64 (2018), 5592–5628, §II, [doi:10.1109/TIT.2018.2840720](https://doi.org/10.1109/TIT.2018.2840720).
