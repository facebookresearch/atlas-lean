# Deterministic core of asymptotic normality for the Cox estimator

Let $n\in\mathbb N$ and take $n$ observations with times $T_i\in\mathbb R$, Boolean event indicators $\delta_i$, and scalar covariates $z_i\in\mathbb R$. For each event $i$, the risk set consists of the indices $j$ with $T_j\ge T_i$. At $b\in\mathbb R$, let $\bar z_i(b)$ and $\operatorname{Var}_i(b)$ be the mean and variance of $z_j$ on that risk set with weights proportional to $\exp(bz_j)$. The Cox score is $U_n(b)=\sum_{i:\delta_i=\mathrm{true}}(z_i-\bar z_i(b))$, and the observed information is $I_n(b)=\sum_{i:\delta_i=\mathrm{true}}\operatorname{Var}_i(b)$.

Let $\beta_0,\varepsilon,v,\eta,\hat b\in\mathbb R$ with $\eta\le v/2$. Suppose $U_n(\hat b)=0$, $|\hat b-\beta_0|\le\varepsilon$, and $|I_n(b)/n-v|<\eta$ for every $b\in[\beta_0-\varepsilon,\beta_0+\varepsilon]$. Then

$$\left|\sqrt n(\hat b-\beta_0)-\frac{U_n(\beta_0)/\sqrt n}{v}\right|\le \left|\frac{U_n(\beta_0)}{\sqrt n}\right|\frac{2\eta}{v^2}.$$

With the convention that division by zero is zero, the closeness bound at $\hat b$ forces both $v>0$ and $n>0$; neither is a separate hypothesis. This is the Cox specialization of the [deterministic expansion for a concave score](../part-01/abs-sqrt-mul-sub-sub-le.md).
