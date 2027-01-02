# Monotone domination of defining functions with the same zero set

**Lemma (from Evans–Spruck, proof of Theorem 5.1).** Let $n\ge1$ and let $f,h:\mathbb R^{n+1}\to[0,\infty)$ be continuous functions, each constant outside a ball. Suppose their zero sets coincide and form a nonempty compact set $K$. There is a continuous nondecreasing function $\Psi:[0,\infty)\to[0,\infty)$ with $\Psi(0)=0$ and $h(x)\le\Psi(f(x))$ for all $x$.

Set $E_0=\varnothing$ and $E_k=\{x:f(x)\ge1/k\}$ for $k\ge1$. Let $a_k$ be the supremum of $h$ off $E_{k-1}$. The numbers $a_k$ decrease to zero: for large $k$ the complements of $E_{k-1}$ lie in a fixed ball, and every limit of points drawn from these complements as $k\to\infty$ lies in $K$, where $h=0$. Interpolate linearly through the values $\Psi(1/k)=a_k$, set $\Psi(0)=0$, and keep $\Psi$ constant on $[1,\infty)$. On $E_k\setminus E_{k-1}$, monotonicity gives $\Psi(f(x))\ge a_k\ge h(x)$; on $K$ both sides vanish.

## Sources

- L. C. Evans and J. Spruck, [*Motion of level sets by mean curvature. I*](https://doi.org/10.4310/jdg/1214446559), J. Differential Geom. 33 (1991), 635–681, Theorem 5.1, proof steps 2–3, equations (5.11)–(5.12), pp. 660–661.
