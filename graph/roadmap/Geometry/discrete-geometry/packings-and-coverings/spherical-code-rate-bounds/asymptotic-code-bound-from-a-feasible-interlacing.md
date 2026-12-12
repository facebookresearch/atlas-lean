# Asymptotic code bound from a feasible interlacing, as a statement

This is the statement that, for a fixed level $r$, a fixed cutoff $0<s<1$ and fixed interlacing arrays $a=(a_0,\dots,a_r)$ and $b=(b_0,\dots,b_{r-1})$ of nonnegative reals with $a_\ell>b_\ell>a_{\ell+1}$ for $0\le\ell<r$,

$$2\Gamma(a,b)>s\quad\Longrightarrow\quad\text{there is a sequence }\varepsilon_n\to0\text{ with } M(n,s)\le 2^{(\Phi(a,b)+\varepsilon_n)n}\ \text{ for every }n\ge1,$$

where $M(n,s)$ is the [spherical code cardinality supremum](spherical-code-maximum.md), written $A(n,s)$ by the source and [finite](spherical-code-maximum-lt-top.md) for $0<s<1$. The source indexes its arrays from one and writes $\Gamma_r(a,b)$ and $\Phi_r(a,b)$; with the indices shifted by one these are the $\Gamma(a,b)$ and $\Phi(a,b)$ of the [interlaced objectives](interlaced-spherical-code-objectives.md) page, its $R_\ell$ being that page's $w_\ell$ and its $H_{\rm sph}$ that page's $h_S$. It has been claimed in OpenAI's *Ten Advances in Mathematics and Theoretical Computer Science*, Chapter 2, as Theorem 1.2. The source is a preprint; no published version is listed.

## Depends on

- [Admissible spherical codes](is-spherical-code.md)
- [Spherical code cardinality supremum](spherical-code-maximum.md), with [its finiteness](spherical-code-maximum-lt-top.md)
- [Interlaced variational objectives for spherical codes](interlaced-spherical-code-objectives.md), for $\Gamma$ and $\Phi$.

## Proof depends on

- Two-point linear-programming certificates, in Delsarte's sense, on representation graphs for spherical codes, with the interlacing arrays read as a spectral constraint: the source's spectral calculation giving $2\Gamma$, and its dimension estimate giving $\Phi$, which it states as Lemmas 7.2 and A.1.
- The construction and analysis of the hierarchy in the source's §§4 to 7 and Appendix A, beginning with the representation graphs of its §4, for which this graph has no pages yet.

## Expansion

Break the proof down: state the representation-graph setting and the two-point certificates it admits, then the spectral calculation that turns $2\Gamma(a,b)>s$ into a usable eigenvalue bound, and the dimension estimate that produces the exponent $\Phi(a,b)$, before assembling them into the asymptotic bound.

## Sources

- OpenAI, [*Ten Advances in Mathematics and Theoretical Computer Science*](https://cdn.openai.com/pdf/ten-proofs-oai.pdf), Chapter 2 (version of 6 August 2026; a preprint): §1, Theorem 1.2 with the definitions of $R_\ell$, $\Gamma_r$ and $\Phi_r$ that precede it, p. 31, and the attribution of the spectral calculation and the dimension estimate to Lemmas 7.2 and A.1.
