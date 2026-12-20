# Transition probabilities for distinct rates

For real numbers $b \ne d$ and $t$, write
$E = e^{(b-d)t}$, $A = d(E - 1)/(bE - d)$ and $B = b(E - 1)/(bE - d)$ (for $b, d, t \ge 0$,
Kendall's extinction probability and geometric ratio; when $bE = d$, which needs $b < 0$ or $t < 0$,
both are $0$ by the convention $x / 0 = 0$). For integers $n, m \ge 1$, let $p(n \to m, t)$ be the
value at $m$ of the $n$-fold convolution of the sequence $p_0 = A$, $p_k = (1 - A)(1 - B)B^{k-1}$
for $k \ge 1$. For $b, d, t \ge 0$ this sequence is Kendall's law from one individual, and
$p(n \to m, t)$ is the transition probability from $n$ to $m$ individuals in time $t$ of the linear
birth–death process with per-capita birth rate $b$ and death rate $d$, as the branching property
gives it. Both forms hold:

$$p(n \to m, t) = \sum_{j=0}^{\min(m,n)} \binom{n}{j}\binom{n+m-j-1}{n-1}A^{n-j}B^{m-j}
(1-A-B)^j ,$$

and also

$$p(n \to m, t) = \sum_{j=1}^{\min(n,m)} \binom{m-1}{j-1}\binom{n}{j}A^{n-j}B^{m-j}
(1-A)^j(1-B)^j .$$

Powers $0^0$ in the sums are $1$.

## Sources

- S. Tavaré, "The linear birth‒death process: an inferential retrospective", Adv. Appl. Probab. 50A (2018), 253–269, https://doi.org/10.1017/apr.2018.84, Section 2 ($\alpha(t)$ and $\beta(t)$ for $\lambda \ne \mu$, after Eq. (3)) and Section 2.1 (Eqs. (9), (11) and (12)), which are stated there for rates $\lambda, \mu > 0$, times $t \ge 0$ and $m = 0, 1, 2, \dots$ (Eq. (12) for $j = 1, 2, \dots$ and $m = j, j + 1, \dots$); here $b \ne d$ and $t$ are any real numbers and $n, m \ge 1$, and the proof is derived here.
