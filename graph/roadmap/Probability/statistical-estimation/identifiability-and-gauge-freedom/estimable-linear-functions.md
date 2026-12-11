# Estimable linear functions of fixed-design coefficients

A coefficient need not be unique for a particular comparison to be estimable. The certificate is a vector of weights on the observed rows, not an inverse of the design matrix.

Let $X$ be a fixed real $n$-by-$p$ matrix and let $Y$ be an integrable random response vector with $\mathbb E_\beta Y=X\beta$ for every $\beta\in\mathbb R^p$. For a specified $c\in\mathbb R^p$, the linear function $c^{\mathsf T}\beta$ is **estimable** if one fixed $w\in\mathbb R^n$ gives $\mathbb E_\beta(w^{\mathsf T}Y)=c^{\mathsf T}\beta$ for every $\beta$.

**Theorem (row-space criterion).** The function $c^{\mathsf T}\beta$ is estimable if and only if

$$
X^{\mathsf T}w=c\quad\text{for some }w\in\mathbb R^n.
$$

In other words, $c$ belongs to the row space of $X$. Equivalently, any two coefficient vectors that give the same mean vector give the same value of $c^{\mathsf T}\beta$.

## Why the certificate works

Linearity of expectation gives $\mathbb E_\beta(w^{\mathsf T}Y)=w^{\mathsf T}X\beta$. Equality with $c^{\mathsf T}\beta$ for **all** coefficient vectors is exactly $X^{\mathsf T}w=c$. For the equivalent formulation, apply the [criterion for a linear functional to be constant on a solution set](observability-in-a-linear-flowsheet-model.md) to $X\beta=\mu$: differences between solutions are precisely the vectors in $\ker X$. Its orthogonal complement is the row space of $X$. A vector $h$ with $Xh=0$ and $c^{\mathsf T}h\ne0$ is therefore a certificate of failure.

No Gaussian assumption, independence, common variance or full column rank is needed for this mean calculation. It yields neither a standard error nor a causal interpretation.

## Depends on

None.

## Proof depends on

- [Constancy on a linear solution set](observability-in-a-linear-flowsheet-model.md) for the equivalent kernel formulation.

## Sources

- Gary W. Oehlert, [*A First Course in Design and Analysis of Experiments*](https://users.stat.umn.edu/~gary/book/fcdae.pdf), Appendix A.6, “Estimable Functions,” pp. 576–577. The row-space argument uses the mean equation, not the normal-error assumption used later for distributions.
- Russell V. Lenth, [“Estimability Tools for Package Developers”](https://journal.r-project.org/articles/RJ-2015-016/RJ-2015-016.pdf), *The R Journal* 7(1), 2015, pp. 197–198, “General results” (row space and null space).
