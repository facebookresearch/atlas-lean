# Basu-Mitra impossibility for infinite utility streams

No real-valued social welfare function on infinite utility streams can both respect the strong Pareto principle and treat generations equally under finite permutations.

**Setting.** Let $X=[0,1]^{\mathbb{N}}$ be the set of utility streams $x=(x_1,x_2,\dots)$. For $x,y\in X$ write $x>y$ if $x_t\ge y_t$ for all $t$ and $x_t>y_t$ for some $t$. A social welfare function is a map $W:X\to\mathbb{R}$.

- Strong Pareto: $x>y$ implies $W(x)>W(y)$.
- Finite anonymity: $W(x)=W(y)$ whenever $y$ is obtained from $x$ by a permutation of finitely many coordinates.

**Theorem (Basu and Mitra 2003).** There is no $W:X\to\mathbb{R}$ satisfying strong Pareto and finite anonymity.

**Proof sketch.** Enumerate the rationals of $(0,1)$ as $r_1,r_2,\dots$. For each real $a\in(0,1)$ let $x(a)_t=1$ if $r_t<a$ and $x(a)_t=0$ otherwise. Let $y(a)$ be $x(a)$ with its first zero coordinate $t_0$ raised to $1$, so $W(y(a))>W(x(a))$ by strong Pareto. For $b>a$ pick $s$ with $r_s\in(a,b)$; swapping coordinates $t_0$ and $s$ of $y(a)$ gives a stream with the same value by finite anonymity and lying weakly below $x(b)$, so $W(y(a))\le W(x(b))$. Hence the open intervals $\big(W(x(a)),W(y(a))\big)$, $a\in(0,1)$, are nonempty and pairwise disjoint; picking a rational in each gives an injection of $(0,1)$ into $\mathbb{Q}$, a contradiction.

**Conventions.** The domain could be any $Y^{\mathbb{N}}$ with $Y\supseteq[0,1]$. The result concerns real-valued representations; orderings satisfying both axioms do exist.

## Depends on

None.

## Proof depends on

None.

## Sources

- Basu, K., Mitra, T. (2003). [Aggregating Infinite Utility Streams with InterGenerational Equity: The Impossibility of Being Paretian](https://doi.org/10.1111/1468-0262.00458). Econometrica 71, 1557-1563.
