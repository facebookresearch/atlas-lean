# Polynomial-length three-query locally decodable codes

Do binary 3-query locally decodable codes of polynomial length exist: are there constants $\delta,\varepsilon>0$ and $c$ such that for every $k$ there exists a $(3,\delta,\varepsilon)$-locally decodable code $\mathcal{C}:\{0,1\}^k\to\{0,1\}^n$ with $n\le k^c$? The known length bounds leave an exponential gap.

Let $q\ge1$, $\delta\in(0,1)$ and $\varepsilon\in(0,\tfrac12]$. A map $\mathcal{C}:\{0,1\}^k\to\{0,1\}^n$ is a $(q,\delta,\varepsilon)$-locally decodable code if some randomized algorithm $\mathrm{Dec}$, given $i\in[k]$ and oracle access to a word $y\in\{0,1\}^n$, reads at most $q$ positions of $y$ and satisfies

$$
\Pr\bigl[\mathrm{Dec}^{y}(i)=b_i\bigr]\ge\tfrac12+\varepsilon
$$

for every message $b\in\{0,1\}^k$, every $i\in[k]$ and every $y$ at relative Hamming distance at most $\delta$ from $\mathcal{C}(b)$. The probability is over the coins of $\mathrm{Dec}$ only, the code need not be linear, and the decoder may choose its queries adaptively. Let $N_3(k;\delta,\varepsilon)\in\mathbb{N}\cup\{\infty\}$ be the least $n$ for which a $(3,\delta,\varepsilon)$-locally decodable code $\{0,1\}^k\to\{0,1\}^n$ exists.

The question asks which of the following holds. Either there are constants $\delta,\varepsilon>0$ and $c\ge1$ with

$$
N_3(k;\delta,\varepsilon)\le k^{c}\quad\text{for all }k\ge2,
$$

or, for every fixed $\delta,\varepsilon>0$,

$$
\limsup_{k\to\infty}\frac{\log N_3(k;\delta,\varepsilon)}{\log k}=\infty .
$$

Only the growth in $k$ with $\delta$ and $\varepsilon$ fixed matters; the alphabet is binary.

## What would settle it

A family of 3-query codes with constant $\delta,\varepsilon$ and length $k^{O(1)}$ settles the question positively. A proof that every such family has length $k^{f(k)}$ for some unbounded $f$, that is, a superpolynomial improvement of the near-cubic lower bound linked below, settles it negatively.

## Status

As of 2026-12-12, the cited sources pose this as an open question in the versions cited; this page does not certify its present status.

For constant $\delta$ and $\varepsilon$, Alrabiah, Guruswami, Kothari and Manohar prove $n\ge k^3/\mathrm{polylog}(k)$, improving earlier near-quadratic bounds that go back to Katz and Trevisan. The shortest codes in the cited refereed literature have $n=\exp(\exp(O(\sqrt{\log k\log\log k})))$ (Efremenko, extending Yekhanin's construction). Ball, Podolskii and Prior (arXiv:2612.15483v1, an unrefereed December 2026 preprint) claim binary 3-query codes of constant relative distance and length $\exp(\exp(O((\log\log k)^2)))$; as of 2026-12-12, no refereed acceptance is verified, and this page does not rely on it. With 2 queries the answer is known: length $\exp(\Theta(k))$ is necessary and attained by the Hadamard code.

## Depends on

- [Locally decodable codes and smooth decoders](../../../../TheoryOfComputation/pseudorandomness-and-one-way-functions/locally-decodable-codes/locally-decodable-codes-and-smooth-decoders.md)

## Proof depends on

None.

## Background

- [Katz–Trevisan length lower bound for q-query LDCs](../../../../TheoryOfComputation/pseudorandomness-and-one-way-functions/locally-decodable-codes/katz-trevisan-ldc-length-lower-bound.md)
- [Near-cubic lower bound for 3-query locally decodable codes](../../../../TheoryOfComputation/pseudorandomness-and-one-way-functions/locally-decodable-codes/near-cubic-lower-bound-for-3-query-locally-decodable-codes.md)

## Sources

- Sergey Yekhanin, "Locally Decodable Codes", *Foundations and Trends in Theoretical Computer Science* 6(3) (2012), https://doi.org/10.1561/0400000030 (survey; poses the length of 3-query codes as an open problem).
- Klim Efremenko, "3-Query Locally Decodable Codes of Subexponential Length", *SIAM Journal on Computing* 41(6) (2012), https://doi.org/10.1137/090772721.
- Omar Alrabiah, Venkatesan Guruswami, Pravesh K. Kothari and Peter Manohar, "A Near-Cubic Lower Bound for 3-Query Locally Decodable Codes from Semirandom CSP Refutation", *STOC 2023*, https://doi.org/10.1145/3564246.3585143.
- Jonathan Katz and Luca Trevisan, "On the Efficiency of Local Decoding Procedures for Error-Correcting Codes", *STOC 2000*, https://doi.org/10.1145/335305.335315.
- Marshall Ball, Vladimir Podolskii and Morgan Prior, "Quasipolynomial-size Private Simultaneous Messages, Improved PIR and LDC", arXiv:2612.15483v1 (2026), https://arxiv.org/abs/2612.15483v1 (unrefereed preprint).
