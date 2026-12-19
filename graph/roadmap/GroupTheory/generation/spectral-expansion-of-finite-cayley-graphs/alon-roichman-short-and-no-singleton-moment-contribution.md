# Alon–Roichman moment contribution of short and no-singleton words

**Lemma (Alon and Roichman, Section 2.1, equations (3)–(4) and the final calculation in the proof of Theorem 1).** Let $k\ge 1$ and $m\ge 2$ be integers. In the [free-word experiment](alon-roichman-free-word-experiment.md), draw a word of length $2m$ uniformly from the words in $k$ formal generators and their inverses, and freely reduce it. Set

$$
\alpha=\frac{\ln\ln(2m)}{\ln(2m)},\qquad L=2m(1-\alpha).
$$

Let $A$ be the event that the reduced length is less than $L$. Let $B$ be the event that the reduced length is at least $L$ and no generator occurs exactly once in the reduced word, counting both signs of each generator together. Then

$$
\Pr(A)^{1/(2m)}\le 2(2/k)^{\alpha/2},\qquad
\Pr(B)^{1/(2m)}\le 2^{L/(2m)}(m/k)^{L/(4m)}.
$$

Fix $b,c>0$. Let $(k_n)$ and $(m_n)$ be integer sequences with $k_n\ge 1$ and $m_n\ge 2$ for all sufficiently large $n$, satisfying $k_n\sim c\log_2 n$ and $2m_n\sim (\ln n)/b$ as $n\to\infty$. Write $A_n$ and $B_n$ for the events above in the experiment with parameters $(k_n,m_n)$. Then

$$
\limsup_{n\to\infty} n^{1/(2m_n)}\bigl(\Pr(A_n)^{1/(2m_n)}+\Pr(B_n)^{1/(2m_n)}\bigr)
\le e^b\sqrt{\frac{\ln 4}{cb}}.
$$

## Proof

Since $m\ge 2$, we have $0<\alpha<1$ and $0<L<2m$. The [short reduced-word bound](alon-roichman-short-reduced-word-bound.md), equation (3), gives $\Pr(A)\le 2^{2m}(2/k)^{m\alpha}$. Taking the $2m$-th root gives the first inequality. For any possible reduced length $\ell\ge L$, the [bound for words without a singleton](alon-roichman-no-singleton-word-bound.md), equation (4), bounds the conditional probability of having no singleton by $(2\sqrt{m/k})^\ell$. If the base is at most one, this is at most $(2\sqrt{m/k})^L$ at every such length, so the same bound holds for $\Pr(B)$. If the base is greater than one, $(2\sqrt{m/k})^L\ge 1$, so the bound holds in that case too. Taking the $2m$-th root gives the second inequality. This is the cutoff argument at the end of Lemma 1 on p. 4.

In the logarithmic regime used on p. 5, write $k=k_n$ and $m=m_n$. Then $n^{1/(2m)}\to e^b$ and $m/k\to \ln 2/(2bc)$. Also $\alpha\to 0$, but $\alpha\ln(k/2)\to\infty$: the ratio $\ln(k/2)/\ln(2m)$ tends to one, while $\ln\ln(2m)$ tends to infinity. Thus the upper bound for the $A_n$ root tends to zero. Since $L/(2m)=1-\alpha\to 1$, the upper bound for the $B_n$ root tends to $2\sqrt{\ln 2/(2bc)}=\sqrt{\ln 4/(cb)}$. Multiplying their sum by $n^{1/(2m)}$ gives the claimed limit superior.

## Depends on

- [Alon–Roichman free-word experiment](alon-roichman-free-word-experiment.md)

## Proof depends on

- [Alon–Roichman short reduced-word bound](alon-roichman-short-reduced-word-bound.md)
- [Alon–Roichman bound for words without a singleton](alon-roichman-no-singleton-word-bound.md)

## Sources

- N. Alon and Y. Roichman, *Random Cayley graphs and expanders*, Random Structures & Algorithms 5(2) (1994), 271–284, [DOI: 10.1002/rsa.3240050203](https://doi.org/10.1002/rsa.3240050203), Section 2.1: Lemma 1, equations (3)–(4) and the cutoff argument (p. 4), and the closing calculation of the proof of Theorem 1 (p. 5), using the printed page numbers in the [authors' posted copy](https://www.tau.ac.il/~nogaa/PDFS/exp1.pdf).
