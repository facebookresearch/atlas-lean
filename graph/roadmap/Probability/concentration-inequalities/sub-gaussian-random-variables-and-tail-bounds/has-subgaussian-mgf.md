# Sub-Gaussian moment-generating function

Let $\mu$ be a measure on a measurable space $\Omega$, $X \colon \Omega \to \mathbb R$ a function and $c \ge 0$. The
function $X$ has a *sub-Gaussian moment-generating function* with parameter $c$ with respect to $\mu$ if, for every real
$t$, the function $\omega \mapsto \exp(t X(\omega))$ is $\mu$-integrable and

$$
\int \exp(t X) \, d\mu \le \exp(c t^2 / 2).
$$
