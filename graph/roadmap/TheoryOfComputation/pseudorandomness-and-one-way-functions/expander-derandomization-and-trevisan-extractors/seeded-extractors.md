# Seeded extractors on bit strings and explicit families

Extractors are those of [the page on extractors with an atom cap](../../../InformationTheory/not-yet-classified/part-02/extractor-sampler-tradeoff/extractor.md), used here on bit strings. A *$k$-source* is a random variable with [min-entropy](../../../ComputerScience/cryptography/randomness-extraction/guessing-probability-min-entropy-and-collision.md) at least $k$, so its law has atom cap $b = 2^{-k}$. The distance is the [total variation distance](../../../Probability/convergence-of-measures/distances-between-probability-measures/total-variation-distance/total-variation-dist.md), which on a finite set is half the sum of the absolute differences of the masses, the distance of that page; two random variables are *$\varepsilon$-close* if their laws are at distance at most $\varepsilon$. $U_d$ denotes a uniform random variable on $\{0,1\}^d$, independent of the source.

So a *$(k, \varepsilon)$ extractor* is a function $\mathrm{Ext} \colon \{0,1\}^n \times \{0,1\}^d \to \{0,1\}^m$ that is an extractor in the sense of that page with cap $2^{-k}$ and error $\varepsilon$: $\mathrm{Ext}(X, U_d)$ is $\varepsilon$-close to $U_m$ for every $k$-source $X$ on $\{0,1\}^n$. The second argument is the *seed*, $d$ the *seed length* and $m$ the *output length*.

A family of functions $F_p \colon \{0,1\}^{n_p} \times \{0,1\}^{d_p} \to \{0,1\}^{m_p}$, one for each value $p$ of some parameters (such as $n$, $k$ and $\varepsilon$), is *explicit* if there is one deterministic algorithm that, given $p$ in a fixed encoding, $x \in \{0,1\}^{n_p}$ and $y \in \{0,1\}^{d_p}$, outputs $F_p(x, y)$ in time polynomial in $n_p + d_p$.

## Depends on

- [Extractor with an atom cap](../../../InformationTheory/not-yet-classified/part-02/extractor-sampler-tradeoff/extractor.md)
- [Total variation distance between finite measures](../../../Probability/convergence-of-measures/distances-between-probability-measures/total-variation-distance/total-variation-dist.md)
- [Guessing probability, min-entropy and collision probability](../../../ComputerScience/cryptography/randomness-extraction/guessing-probability-min-entropy-and-collision.md)

## Sources

- S. P. Vadhan, "Pseudorandomness", *Foundations and Trends in Theoretical Computer Science* 7(1–3) (2012) 1–336, doi:10.1561/0400000010; author copy <https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf>: Definitions 6.2, 6.9 and 6.13.
- V. Guruswami, C. Umans and S. Vadhan, "Unbalanced expanders and randomness extractors from Parvaresh–Vardy codes", *Journal of the ACM* 56(4) (2009), article 20, doi:10.1145/1538902.1538904; read as ECCC Report TR06-134, Revision 1, <https://eccc.weizmann.ac.il/report/2006/134/>, in the numbering of that version: Definition 1.4; explicitness as computability in polynomial time in the input length, from Definitions 1.4 and 1.6 and the paragraph before Theorem 1.3.
