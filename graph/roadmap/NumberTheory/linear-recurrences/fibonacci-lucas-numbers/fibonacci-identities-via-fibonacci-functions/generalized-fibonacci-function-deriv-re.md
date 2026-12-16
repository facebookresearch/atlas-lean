# Real part of the derivative of the generalized Fibonacci function at integers

Let $p$
be a real number and let $W : \mathbb{Z} \to \mathbb{R}$ satisfy $W_{j+2} = p W_{j+1} + W_j$ for
every integer $j$. Put $\delta = \sqrt{p^2 + 4}$, $\sigma = (p + \delta)/2$,
$\tau = (p - \delta)/2$, $A = W_1 - W_0 \tau$ and $B = W_1 - W_0 \sigma$. For an integer $m$,
define $w : \mathbb{R} \to \mathbb{C}$ by

$$
w(x) = \frac{A \sigma^x - B (-\tau)^x e^{i \pi (2m + 1) x}}{\delta}.
$$

Then for every integer $j$, $\operatorname{Re} w'(j) = (W_{j+1} + W_{j-1}) \ln \sigma / \delta$.

Since $\tau < 0$, $w(x)$ is $(A \sigma^x - B \tau^x)/\delta$ with $\tau^x$ read on the branch
$(-\tau)^x e^{i \pi (2m + 1) x}$; this is the generalized Fibonacci function of the journal text.

## Remarks

The source's version. Adegoke considers "a generalized Fibonacci sequence $(W_j) = \left(W_j(W_0,W_1; P)\right)$ defined, for all integers and arbitrary real numbers $W_0$, $W_1$, and $P\ne 0$, by the recurrence relation $W_j = PW_{j - 1} + W_{j - 2}$, $j \ge 2$, with $W_{ - j} =W_{-j + 2} - PW_{-j + 1}$" (Section 1, (16)), with $A = W_1 - W_0 \tau$, $B = W_1 - W_0\sigma$ ((65)), $\sigma = \frac{P+\sqrt{P^2 + 4}}{2}$, $\tau = \frac{P-\sqrt{P^2 + 4}}{2}$ ((66)) and $\sigma-\tau=\sqrt{P^2 + 4}=\delta$ (Section 4.1), and "a generalized Fibonacci function $w(x)$ defined by $w(x)=\frac{A\sigma ^x - B\tau ^x}{\sigma - \tau} = \frac{A\sigma ^x - B\tau ^x}{\delta}$, $x\in\mathbb R$" ((80), Section 4.2). Its Theorem 15 reads: "The following identity holds: $\Re\left( \left. \frac{d}{dx}w(x) \right|_{x = j \in \mathbb Z} \right) = \frac{W_{j + 1} + W_{j - 1}}{\delta}\ln\sigma$, where, as usual, $\Re (X)$ denotes the real part of $X$" ((85)).

## Sources

- Kunle Adegoke, *Fibonacci Identities via Fibonacci Functions*, Journal of Integer Sequences 27 (2024), Article 24.6.2, Theorem 15 (`jis-2024-24.6.2-thm-15`).
