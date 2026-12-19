# Pseudo-calibration

The truncated pseudo-calibrated planted clique moments have the Fourier coefficients of the planted law on every retained term and zero beyond the vertex cutoff, so their average over $G(n, 1/2)$ fools every test whose terms satisfy the degree bound and the cutoff.

Let the edge characters $\chi_T$, the monomials $x_S$ with $|S| \le d$, the null average over $G(n, 1/2)$, the planted expectation over $G(n, 1/2, \omega)$, the truncated coefficients, the moments $\tilde{\mathbb{E}}_G[x_S]$ and the linear pseudo-expectation be as in [character](character.md), [monomial](monomial.md), [null mean](null-mean.md), [planted mean](planted-mean.md), [truncated coefficient](truncated-coefficient.md), [moment](moment.md) and [pseudo-expectation](pseudo-expectation.md), with $V(T)$ the set of vertices touched by $T$. Let $n > 0$ and $0 \le \omega \le n$.

**Theorem (Barak, Hopkins, Kelner, Kothari, Moitra and Potechin).**

1. For every $S$ with $|S| \le d$ and every set $T$ of edges, the Fourier coefficient of $G \mapsto \tilde{\mathbb{E}}_G[x_S]$ at $T$ is $\mathbb{E}_{(G,x) \sim G(n,1/2,\omega)} [\chi_T(G) \, x_S]$ if $|V(T) \cup S| \le \tau$, and $0$ otherwise; the planted expectation $\mathbb{E}_{(G,x) \sim G(n,1/2,\omega)} [\chi_T(G) \, x_S]$ equals $(\omega/n)^{|V(T) \cup S|}$; and the average over $G \sim G(n, 1/2)$ of $\tilde{\mathbb{E}}_G[x_S] \, \chi_T(G)$ equals the truncated coefficient of $(S, T)$.

2. **Exact fooling.** Write a test as $f_G(x) = \sum_S c_S(G) \, x_S$ with $c_S(G) = \sum_T \widehat{c_S}(T) \, \chi_T(G)$, so that $f$ is a combination of test terms $x_S \chi_T$. If every test term with $\widehat{c_S}(T) \ne 0$ satisfies $|S| \le d$ and the vertex cutoff $|V(T) \cup S| \le \tau$, then

$$
\mathbb{E}_{G \sim G(n,1/2)} \, \tilde{\mathbb{E}}_G\, f_G = \mathbb{E}_{(G,x) \sim G(n,1/2,\omega)} \, f_G(x) .
$$

## Remarks

The source's claims beyond the statement above. Of the pseudo-calibration condition (2.2) in §2.1, the authors explain that it forces $\tilde{E}_G f_G = 0$ for every simple strong constraint of the clique problem, that is, every function $f$ with $f(G, x) = 0$ whenever $x$ is the characteristic vector of an ω-clique of $G$; and that, beyond such strong constraints, it also makes the pseudo-expectation respect many weak ones, for instance, that high-degree vertices are likelier to lie in the clique (§2.1, numbering of arXiv:1604.03084v2). In the parameter regime of §5, their Lemma 5.4 says that with high probability $\tilde{E}[1] = 1 \pm n^{-\Omega(\varepsilon)}$ and $\tilde{E}[\sum_{i\in[n]} x_i] = \omega \cdot (1 \pm n^{-\Omega(\varepsilon)})$, and their Lemma 5.5 says that, with probability 1, $\tilde{E}[x_S] = 0$ for every $S \subseteq [n]$ of size at most $d$ that is not a clique of $G$.

## Sources

- Boaz Barak, Samuel B. Hopkins, Jonathan A. Kelner, Pravesh K. Kothari, Ankur Moitra, Aaron Potechin, "A nearly tight sum-of-squares lower bound for the planted clique problem", *SIAM Journal on Computing* 48(2), 2019, 687–735, https://doi.org/10.1137/17M1138236; numbering of arXiv:1604.03084v2 (Section 2.1, the pseudo-calibration equation; Section 5 with its parameter box; Definition 5.1, the vertex cutoff; Lemma 5.2, the moments $(\omega/n)^{|V(T) \cup S|}$ of the independent-inclusion planted law; Lemma 5.3 and its proof in Appendix A.1; Lemmas 5.4 and 5.5; Sections 6 and 7).
