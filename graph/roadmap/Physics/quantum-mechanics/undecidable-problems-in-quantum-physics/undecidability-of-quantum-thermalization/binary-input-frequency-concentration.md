# Binary-word weights concentrate at the encoded frequency

Fix $0<\beta<1$. Let $|0\rangle,|1\rangle$ be the standard basis vectors of $\mathbb C^2$, and set $q_\beta=\sqrt{1-\beta}\,|0\rangle+\sqrt{\beta}\,|1\rangle$. For each integer $m\ge 1$ and word $w=(w_1,\ldots,w_m)\in\{0,1\}^m$, let $|w\rangle=|w_1\rangle\otimes\cdots\otimes|w_m\rangle$ and let $N_1(w)$ count the entries equal to $1$. Set $n(m)=\lceil \tfrac14\log_2 m\rceil$ and $\delta_m=2^{-(n(m)+1)}$. The total squared coefficient of words whose frequency of ones lies within the shrinking tolerance $\delta_m$ tends to one:

$$
\lim_{m\to\infty}\sum_{\substack{w\in\{0,1\}^m\\ |N_1(w)/m-\beta|<\delta_m}}\bigl|\langle w\mid q_\beta^{\otimes m}\rangle\bigr|^2=1.
$$

## Depends on

None.

## Proof depends on

None.

## Sources

- N. Shiraishi and K. Matsumoto, "Undecidability in quantum thermalization", Nature Communications 12 (2021), article 5084, doi:10.1038/s41467-021-25053-0, arXiv:2012.13889v2, Method, "Decoding from the second and third layers", pp. 6–7, equations (8)–(9) and (11).
