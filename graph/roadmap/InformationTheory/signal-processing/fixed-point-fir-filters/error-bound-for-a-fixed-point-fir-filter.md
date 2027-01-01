# Error bound for a fixed-point FIR filter

Fix natural numbers $s$, $m$ and $w$ (in standard two's complement widths $w \ge 1$; the algebraic bound holds for $w = 0$ too under truncated `w - 1`), put $\varepsilon = 2^{-s-1}$, and decode an integer code $c$ at scale $s$ as the
real number $c / 2^s$. The signed $w$-bit codes are the integers of $[K_{\min}, K_{\max}]$, where $K_{\min} = -2^{w-1}$ and
$K_{\max} = 2^{w-1} - 1$. For real coefficients $h_0, \dots, h_{m-1}$ and inputs $x_0, \dots, x_{m-1}$ let
$y = \sum_k h_k x_k$, and let $H_0, \dots, H_{m-1}$ and $X_0, \dots, X_{m-1}$ be integer codes within half a step of them:
$|H_k / 2^s - h_k| \le \varepsilon$ and $|X_k / 2^s - x_k| \le \varepsilon$ for every $k$. The codes may be any integers; they
need not be signed $w$-bit codes.

The fixed-point filter rounds each product of codes half up to scale $s$, $P_k = \lfloor H_k X_k / 2^s + \tfrac12 \rfloor$
(so $P_k = H_k X_k$ when $s = 0$), and adds these in a zero-initialized left fold that saturates each running sum to
$[K_{\min}, K_{\max}]$: $A_0 = 0$ and $A_{k+1} = \max(K_{\min}, \min(K_{\max}, A_k + P_k))$. Its output code is $A_m$, which
decodes to $\hat y = A_m / 2^s$. Its overflow flag is raised when, for some $k < m$, the rounded product $P_k$ or the running
sum $A_k + P_k$ lies outside $[K_{\min}, K_{\max}]$; the flag does not check the codes $H_k$ and $X_k$. If the flag is not
raised, then

$$|\hat y - y| \le \varepsilon \sum_k |h_k| + \varepsilon \sum_k |x_k| + m\,\varepsilon^2 + m\,\varepsilon .$$

When the flag is not raised, no running sum saturates, so $A_{k+1} = A_k + P_k$ exactly and $\hat y = \sum_k \hat p_k$ with
$\hat p_k = P_k / 2^s$. With $\hat h_k = H_k / 2^s$ and $\hat x_k = X_k / 2^s$, $\hat p_k$ is $\hat h_k \hat x_k$ rounded half
up to the grid $2^{-s}\mathbb Z$, so $|\hat p_k - \hat h_k \hat x_k| \le \varepsilon$, and each term satisfies
$|\hat p_k - h_k x_k| \le |h_k|\varepsilon + |x_k|\varepsilon + \varepsilon^2 + \varepsilon$, from
$\hat h_k \hat x_k - h_k x_k = h_k(\hat x_k - x_k) + x_k(\hat h_k - h_k) + (\hat h_k - h_k)(\hat x_k - x_k)$.

## Remarks

One way to obtain such codes is to round the data: with $\rho(u) = 2^{-s} \lfloor 2^s u + \tfrac12 \rfloor$, the rounding to
the grid $2^{-s}\mathbb Z$ half up, so that $|\rho(u) - u| \le \varepsilon$, take $H_k = 2^s \rho(h_k)$ and
$X_k = 2^s \rho(x_k)$. This covers the model of a filter that computes the grid values $\hat h_k = \rho(h_k)$,
$\hat x_k = \rho(x_k)$, the rounded products $\hat p_k = \rho(\hat h_k \hat x_k)$ and the left fold $\hat a_0 = 0$,
$\hat a_{k+1} = \rho(\hat a_k + \hat p_k)$, with output $\hat a_m$, and raises its flag when one of these values has absolute
value greater than a range bound $M > 0$. When $2^s M \le 2^{w-1} - 1$, which holds for $w$ large enough, and that flag is not
raised, the overflow flag above is not raised either, $A_k = 2^s \hat a_k$ for every $k$, and $\hat a_m = \hat y$, so
$\hat a_m$ obeys the same bound.

## Sources

- A. V. Oppenheim and R. W. Schafer, *Discrete-Time Signal Processing*, 3rd edition, Pearson, 2010, Chapter 6 (finite-precision numerical effects in digital filters).
