# Transition probabilities by surviving families

For real numbers $b$, $d$ and $t$, write
$\alpha$ and $\beta$ for Kendall's extinction probability and geometric ratio, extended to all real
$b$, $d$ and $t$: $\alpha = d(e^{(b-d)t} - 1)/(be^{(b-d)t} - d)$ and
$\beta = b(e^{(b-d)t} - 1)/(be^{(b-d)t} - d)$ if $b \ne d$, and $\alpha = \beta = bt/(1 + bt)$ if
$b = d$, where a zero denominator ($be^{(b-d)t} = d$, or $1 + bt = 0$, which needs $b < 0$ or
$t < 0$) gives $\alpha = \beta = 0$ by the convention $x / 0 = 0$. For integers $n \ge 0$ and
$m \ge 1$, let $p(n \to m, t)$ be the value at $m$ of the $n$-fold convolution of the sequence
$p_0 = \alpha$, $p_k = (1 - \alpha)(1 - \beta)\beta^{k-1}$ for $k \ge 1$, the $0$-fold convolution
being $1$ at $0$ and $0$ elsewhere. For $b, d, t \ge 0$ this sequence is Kendall's law from one
individual, and $p(n \to m, t)$ is the transition probability from $n$ to $m$ individuals in time
$t$ of the linear birth–death process with per-capita birth rate $b$ and death rate $d$, as the
branching property gives it. The form by surviving families is

$$p(n \to m, t) = \sum_{j=1}^{\min(n,m)} \binom{m-1}{j-1}\binom{n}{j}
\alpha^{n-j}\beta^{m-j}(1-\alpha)^j(1-\beta)^j .$$

Powers $0^0$ in the sum are $1$. For $n = 0$ the sum is empty and both sides are $0$.

## Sources

- S. Tavaré, "The linear birth‒death process: an inferential retrospective", Adv. Appl. Probab. 50A (2018), 253–269, https://doi.org/10.1017/apr.2018.84, Section 2.1, Eq. (11), which is stated there for rates $\lambda, \mu > 0$, times $t \ge 0$ and $m = 0, 1, 2, \dots$, with the negative binomial weights of Eq. (12), stated there for $j = 1, 2, \dots$ and $m = j, j + 1, \dots$; here $b$, $d$ and $t$ are any real numbers and $m \ge 1$, and the proof is derived here.
