# Guruswami–Umans–Vadhan optimal-seed extractor from unbalanced expanders

Explicit lossless unbalanced bipartite expanders constructed from Parvaresh–Vardy codes yield explicit seeded extractors with seed length $O(\log n + \log(1/\varepsilon))$ that extract any constant fraction of the min-entropy.

**Theorem (Guruswami, Umans and Vadhan).** For every constant $\alpha > 0$ there is an [explicit](seeded-extractors.md) family of functions $\mathrm{Ext}_{n,k,\varepsilon} \colon \{0,1\}^n \times \{0,1\}^d \to \{0,1\}^m$, one for integers $1\le k\le n$ and dyadic errors $\varepsilon=2^{-s}$ with integer $s\ge1$ (round an arbitrary positive error tolerance down to such a value), such that each $\mathrm{Ext}_{n,k,\varepsilon}$ is a [$(k, \varepsilon)$ extractor](seeded-extractors.md) with $d = O(\log n + \log(1/\varepsilon))$ and $m \ge (1 - \alpha) k$.

## Depends on

- [Seeded extractors](seeded-extractors.md)

## Proof depends on

- [Extractors with logarithmic seed extracting half the min-entropy](extractors-with-logarithmic-seed-extracting-half-the-min-entropy.md)
- [Repeated extraction increases the output length](repeated-extraction-increases-the-output-length.md)

## Proof sketch

Fix a rational $\beta$ with $0 < \beta < \min(\alpha, 1)$ and prove the statement with $\beta$ in place of $\alpha$; since $(1 - \beta) k \ge (1 - \alpha) k$ this suffices, and $\beta < 1$ keeps the lengths below positive, which $\lceil (1 - \alpha) k \rceil$ is not for $\alpha \ge 1$. For small $k$, that is $k \le C \log(n/\varepsilon)$ with a constant $C$ depending on $\beta$, output the first $\lceil (1 - \beta) k \rceil$ bits of a seed of that length: these are exactly uniform, so this is an extractor with error zero. For larger $k$, apply repeated extraction $O(1/\beta)$ times, each time with an extractor that outputs half of the remaining min-entropy, and with errors that add up to at most $\varepsilon$. For $C$ large enough the entropy losses $\log(1/\varepsilon_3)$ of all rounds together are a small fraction of $\beta k$, so this extracts a $(1 - \beta)$ fraction of the min-entropy with a constant factor more seed.

## Background

- [Radhakrishnan–Ta-Shma seed-length and entropy-loss lower bounds for extractors](radhakrishnan-ta-shma-extractor-lower-bounds.md): For $m\ge d+1$, $1\le k\le n-\log_2 C$ and $0<\varepsilon<1/2$, the seed-length lower bound $\log_2(n - k) + 2\log_2(1/\varepsilon) - O(1)$.

## Sources

- V. Guruswami, C. Umans and S. Vadhan, "Unbalanced expanders and randomness extractors from Parvaresh–Vardy codes", *Journal of the ACM* 56(4) (2009), article 20, doi:10.1145/1538902.1538904; read as ECCC Report TR06-134, Revision 1, <https://eccc.weizmann.ac.il/report/2006/134/>, in the numbering of that version: Theorem 1.5, and Theorem 4.19 with its proof (applying Lemma 4.18 $O(1/\alpha)$ times with extractors from Theorem 4.17).
- S. P. Vadhan, "Pseudorandomness", *Foundations and Trends in Theoretical Computer Science* 7(1–3) (2012) 1–336, doi:10.1561/0400000010; author copy <https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf>: Corollary 6.39 and the paragraph before it.
