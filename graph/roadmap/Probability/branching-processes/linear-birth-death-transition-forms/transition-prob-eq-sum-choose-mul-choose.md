# Bailey's closed form of the transition probabilities

For real numbers $b$, $d$ and $t$,
write $\alpha$ and $\beta$ for Kendall's extinction probability and geometric ratio, extended to all
real $b$, $d$ and $t$: $\alpha = d(e^{(b-d)t} - 1)/(be^{(b-d)t} - d)$ and
$\beta = b(e^{(b-d)t} - 1)/(be^{(b-d)t} - d)$ if $b \ne d$, and $\alpha = \beta = bt/(1 + bt)$ if
$b = d$, where a zero denominator ($be^{(b-d)t} = d$, or $1 + bt = 0$, which needs $b < 0$ or
$t < 0$) gives $\alpha = \beta = 0$ by the convention $x / 0 = 0$. For integers $n \ge 1$ and
$m \ge 0$, let $p(n \to m, t)$ be the value at $m$ of the $n$-fold convolution of the sequence
$p_0 = \alpha$, $p_k = (1 - \alpha)(1 - \beta)\beta^{k-1}$ for $k \ge 1$. For $b, d, t \ge 0$ this
sequence is Kendall's law from one individual, and $p(n \to m, t)$ is the transition probability
from $n$ to $m$ individuals in time $t$ of the linear birth–death process with per-capita birth rate
$b$ and death rate $d$, as the branching property gives it. Bailey's form is

$$p(n \to m, t) = \sum_{j=0}^{\min(m,n)} \binom{n}{j}\binom{n+m-j-1}{n-1}
\alpha^{n-j}\beta^{m-j}(1-\alpha-\beta)^j .$$

Powers $0^0$ in the sum are $1$. For $m = 0$ the sum is $\alpha^n$.

## Sources

- S. Tavaré, "The linear birth‒death process: an inferential retrospective", Adv. Appl. Probab. 50A (2018), 253–269, https://doi.org/10.1017/apr.2018.84, Section 2.1, Eq. (9), which is stated there, after N. T. J. Bailey, for rates $\lambda, \mu > 0$, times $t \ge 0$ and $m = 0, 1, 2, \dots$; here $b$, $d$ and $t$ are any real numbers and $n \ge 1$, and the proof is derived here.
