# Cumulant growth bound for determinantal linear statistics

**Lemma (Soshnikov, §2, Lemma 2, equation (15), pp. 178–180).** Let $E$ be a locally compact second-countable Hausdorff space with a σ-finite Borel measure $\mu$ finite on compact sets. For $L\ge0$, let $\mathcal X_L$ be a determinantal point process with Hermitian kernel $K_L$ whose locally trace-class integral operator is a positive contraction on $L^2(E,\mu)$. Use the diagonal convention of §1, equation (3): on any Borel set $B$ with compact closure, the trace of the compressed operator is $\int_B K_L(x,x)\,d\mu(x)$.

Let $f_L:E\to\mathbb R$ be bounded and measurable with precompact support. Write $S_g=\sum_{x\in\mathcal X_L}g(x)$ for the linear statistic under the law at index $L$, and put $V_L=\operatorname{Var}_L S_{f_L}$. Suppose that as $L\to\infty$, $V_L\to\infty$, $\sup_{x\in E}|f_L(x)|=o(V_L^a)$ for every $a>0$, and $\mathbb E_L S_{|f_L|}=O(V_L^\delta)$ for some $\delta>0$. Then for each fixed integer $n\ge1$ and each $\varepsilon>0$, the $n$th cumulant $C_n(S_{f_L})$ satisfies

$$|C_n(S_{f_L})|=O(V_L^{\delta+\varepsilon}).$$

Here the $n$th cumulant is the $n$th derivative at zero of the log characteristic function divided by $i^n$, using the logarithm that is zero at the origin.

## Depends on

- [Continuum determinantal point process](../determinantal-spectral-processes/continuum-determinantal-point-process.md)

## Proof depends on

- [Cycle formula for cumulants of determinantal linear statistics](determinantal-linear-statistic-cumulant-cycle-formula.md)

## Sources

- A. Soshnikov, Gaussian limit for determinantal random point fields, Annals of Probability 30 (2002), 171–187, §1, equations (3) and (6), pp. 172 and 174, and Theorem 1, p. 175; §2, Lemma 2, equation (15), pp. 178–180, <https://doi.org/10.1214/aop/1020107764>.
