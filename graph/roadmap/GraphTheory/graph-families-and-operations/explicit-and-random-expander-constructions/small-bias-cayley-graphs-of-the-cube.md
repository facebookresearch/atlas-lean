# Cayley graphs of the Boolean cube with small-bias generators are expanders

Let $\ell \ge 0$, $d \ge 1$ and $s_0, \dots, s_{d-1} \in \mathbb{F}_2^\ell$, write $N = 2^\ell$, and let the Cayley graph be the $d$-regular multigraph on $\mathbb{F}_2^\ell$ whose $j$-th edge at $u$ joins $u$ to $u + s_j$. Its normalized walk operator $W$ sends $f : \mathbb{F}_2^\ell \to \mathbb R$ to $(Wf)(u) = \frac1d \sum_j f(u + s_j)$, and its spectral expansion $\lambda$ is the infimum of the $c \ge 0$ with $\mathbb E_u (Wf)(u)^2 \le c^2\, \mathbb E_u f(u)^2$ for every $f$ of mean zero. For $a \in \mathbb{F}_2^\ell$ let $\chi_a(x) = (-1)^{\langle a, x\rangle}$ and $b(a) = \frac1d \sum_j (-1)^{\langle a, s_j\rangle}$. Suppose the uniform distribution on $\{s_0, \dots, s_{d-1}\}$ is $\varepsilon$-biased, $\varepsilon \ge 0$: $|b(a)| \le \varepsilon$ for every nonzero $a \in \mathbb{F}_2^\ell$. Then $W\chi_a = b(a)\,\chi_a$ for every $a$, so the walk operator is diagonal in the character basis, and $\lambda \le \varepsilon$. Moreover, for all $S, T \subseteq \mathbb{F}_2^\ell$, with $e(S, T)$ the number of pairs $(u, j)$ with $u \in S$ and $u + s_j \in T$, $\alpha = |S|/N$ and $\beta = |T|/N$,

$$
\Bigl|\frac{e(S, T)}{Nd} - \alpha\beta\Bigr| \le \varepsilon\sqrt{\alpha(1 - \alpha)\,\beta(1 - \beta)}.
$$

## Sources

- R. O'Donnell, "Analysis of Boolean Functions", Cambridge University Press, 2014.
- S. Hoory, N. Linial, A. Wigderson, "Expander Graphs and Their Applications", Bulletin of the American Mathematical Society, 2006.
