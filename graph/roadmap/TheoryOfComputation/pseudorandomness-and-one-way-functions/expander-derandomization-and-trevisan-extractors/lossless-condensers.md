# Condensers and lossless condensers

A map $\mathrm{Con}:\{0,1\}^n\times\{0,1\}^d\to\{0,1\}^m$ is a *$k\to_\varepsilon k'$ condenser* if it satisfies the following requirement. For each input law with atom cap $2^{-k}$, the output with an independent uniform $d$-bit seed must be within [total variation distance](seeded-extractors.md) $\varepsilon$ of a law with every atom at most $2^{-k'}$. The condenser is *lossless* when $k'=k+d$.

## Depends on

- [Seeded extractors](seeded-extractors.md)

## Sources

- S. P. Vadhan, "Pseudorandomness", *Foundations and Trends in Theoretical Computer Science* 7(1–3) (2012) 1–336, doi:10.1561/0400000010; author copy <https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf>: Definition 6.32.
- V. Guruswami, C. Umans and S. Vadhan, "Unbalanced expanders and randomness extractors from Parvaresh–Vardy codes", *Journal of the ACM* 56(4) (2009), article 20, doi:10.1145/1538902.1538904; read as ECCC Report TR06-134, Revision 1, <https://eccc.weizmann.ac.il/report/2006/134/>, in the numbering of that version: Definition 1.6.
