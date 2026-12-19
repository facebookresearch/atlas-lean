# Fenchel score for an f-divergence

Let $p,q$ be laws on a finite alphabet with $q_x>0$.
Let $f$ be convex on $[0,\infty)$ with $f(1)=0$, and differentiable at the finitely many ratios
$p_x/q_x$. Write $f^*(s)=\sup_{t\ge0}(st-f(t))$, using only scores $g$ for which this supremum
is finite at every $g_x$. Then $\sum_x q_x f(p_x/q_x)$ is the greatest value of
the mean of $g$ under $p$ minus the mean of $f^*(g)$ under $q$. The optimizer is
$g_x=f'(p_x/q_x)$. For these optimal scores the
conjugate supremum itself is attained at $t=p_x/q_x$. Nonnegative unnormalized masses obey the
same identity; neither mass normalization nor the convention $f(1)=0$ is needed in the proof.

## Sources

- Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition of August 16, 2024, §7.13, Theorem 7.26, (7.87), pp. 147–148, for the variational supremum for probability laws, taking the conjugate over nonnegative arguments. Here the derivative at each ratio gives an explicit maximizing score and the ratio attains its conjugate supremum; these conclusions are proved for unnormalized masses without assuming $f(1)=0$. <https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf>
