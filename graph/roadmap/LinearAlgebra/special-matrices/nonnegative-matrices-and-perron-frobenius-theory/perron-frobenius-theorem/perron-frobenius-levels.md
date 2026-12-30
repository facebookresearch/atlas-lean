# Perron–Frobenius levels

Let $A$ be a matrix of natural numbers with rows and columns
indexed by a finite set $X$. Let $r : X \to \mathbb{N}$ be a map, $(p_k)_{k \in \mathbb{N}}$ a
sequence of nonnegative real numbers, and $u$ and $w$ vectors on $X$ with positive real entries. The
level $k$ is the set $X_k = \{x \in X \mid r(x) = k\}$, its factor is $p_k$, and
$A_k = (A_{xy})_{x, y \in X_k}$. The data $(r, p, u, w)$ are Perron–Frobenius levels of $A$ if the
following holds.
* If $A_{xy} \neq 0$, then $r(y) \le r(x)$.
* For every $k$ and every $y \in X_k$, $\sum_{x \in X_k} u_x A_{xy} = p_k u_y$.
* For every $k$ and every $x \in X_k$, $\sum_{y \in X_k} A_{xy} w_y = p_k w_x$.
* If $p_k > 0$, then $A_k$ is irreducible: for all $x, y \in X_k$ there are $m \ge 1$ and
  $x = x_0, x_1, \dots, x_m = y$ in $X_k$ with $A_{x_{i-1} x_i} > 0$ for $i = 1, \dots, m$.
