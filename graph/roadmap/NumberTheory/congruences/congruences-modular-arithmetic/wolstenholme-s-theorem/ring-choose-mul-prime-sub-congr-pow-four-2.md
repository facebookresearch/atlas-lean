# The congruence for $\binom{np}{kp}$ modulo $p^4$ via $\binom{2p}{p}$ alone

Let
$p \ge 7$ be a prime, let $k$ be a natural number and let $n$ be an integer. For an integer $x$
and a natural number $r$ write $\binom{x}{r} = x(x-1)\cdots(x-r+1)/r!$, and let $v_p$ be the
$p$-adic valuation on $\mathbb{Q}$. Let

$$
X = \binom{np}{kp} - \binom{n}{k} - \frac{nk(n-k)}{4} \binom{n}{k} \left(\binom{2p}{p} - 2\right).
$$

Then either $X = 0$, or $\binom{n}{3} \ne 0$ and $v_p(X) \ge 4 + v_p\big(\binom{n}{3}\big)$; that
is, $X \equiv 0 \pmod{p^{4+v_p(\binom{n}{3})}}$, and $X = 0$ when $\binom{n}{3} = 0$, that is, when
$n \in \{0, 1, 2\}$.

The source prints the modulus $p^{4+v_p(\binom{n}{4})}$, which is false. For $p = 7$ and $k = 1$:
at $n = 3$ one has $\binom{n}{4} = 0$ but $X = 100842 = 6 \cdot 7^5 \ne 0$, and at $n = 52$ one has
$v_7\big(\binom{n}{4}\big) = 2$ but $v_7(X) = 5$. The modulus is corrected here to
$p^{4+v_p(\binom{n}{3})}$, which the source does not state. Its proof replaces $\binom{3p}{p}$ by a
value correct modulo $p^4$, and the coefficient of $\binom{3p}{p}$ is $\binom{n}{3}$ times an
integer, namely $\binom{n-2}{k-1}$ for $k \ge 1$ and $0$ for $k = 0$. The two moduli agree when
$p \nmid n - 3$. The paper allows $n \in \mathbb{Z}_p$; only integers $n$ are covered here.

## Sources

- Walid Kehila, *An Extension of Wolstenholme's Theorem by Binomial Coefficients*, INTEGERS 26 (2026), Article A32, Theorem 6 and its proof, p. 17, with the modulus corrected.
