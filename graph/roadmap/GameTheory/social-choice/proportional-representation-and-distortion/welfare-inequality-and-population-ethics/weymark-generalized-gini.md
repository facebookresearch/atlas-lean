# Weymark's generalized Gini indices

Symmetric welfare functions that are linear in incomes once incomes are ranked respect transfers from rich to poor exactly when poorer ranks get no less weight, and their induced relative inequality indices are the generalized Gini indices.

**Setting.** Let $n\ge 2$. For $x\in\mathbb{R}^n_{\ge 0}$ let $x_{(1)}\le\dots\le x_{(n)}$ be its sorted components and $\mu(x)$ its mean. A rank-dependent linear welfare function is

$$
W_a(x)=\sum_{i=1}^n a_i\,x_{(i)},\qquad a\in\mathbb{R}^n_{\ge 0},\ \ \textstyle\sum_i a_i>0 .
$$

It is symmetric, linearly homogeneous and translation equivariant up to the factor $\sum_i a_i$. Its generalized Gini index is defined for $\mu(x)>0$ by

$$
I_a(x)=1-\frac{W_a(x)}{\mu(x)\sum_{i=1}^n a_i}.
$$

**Theorem (Weymark 1981).**

- $W_a$ satisfies the Pigou-Dalton principle (it is Schur-concave) if and only if $a_1\ge a_2\ge\dots\ge a_n$.
- In that case $0\le I_a(x)\le 1$, $I_a(x)=0$ exactly when $x$ is equal or $a$ is constant, $I_a$ is scale invariant, and $\mu(x)\big(1-I_a(x)\big)$ is the equally distributed equivalent income of $W_a$.
- The weights $a_i=2(n-i)+1$ give the Gini coefficient, $1-I_a(x)=\frac{1}{n^2\mu}\sum_{i}(2(n-i)+1)x_{(i)}$, and $a_i=(n-i+1)^\delta-(n-i)^\delta$ with $\delta\ge 1$ give the single-parameter generalized Gini family.

**Proof idea.** A Pigou-Dalton transfer between adjacent ranks $i<j$ changes $W_a$ by a nonnegative multiple of $a_i-a_j$; conversely a transfer between ranks $i$ and $i+1$ with $a_i<a_{i+1}$ lowers $W_a$.

**Conventions.** The index requires $\mu(x)>0$ and $\sum_i a_i>0$ so the denominator is nonzero. The upper bound uses $x\ge 0$.

## Depends on

None.

## Proof depends on

None.

## Sources

- Weymark, J. A. (1981). [Generalized gini inequality indices](https://doi.org/10.1016/0165-4896(81)90018-4). Mathematical Social Sciences 1, 409-430.
