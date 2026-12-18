# Block sources

A random variable $X = (X_1, X_2)$ is a *$(k_1, k_2)$ block source* if $X_1$ is a [$k_1$-source](seeded-extractors.md) and, for every $x_1$ in the support of $X_1$, $X_2$ conditioned on $X_1 = x_1$ is a $k_2$-source.

## Depends on

- [Seeded extractors](seeded-extractors.md)

## Sources

- S. P. Vadhan, "Pseudorandomness", *Foundations and Trends in Theoretical Computer Science* 7(1–3) (2012) 1–336, doi:10.1561/0400000010; author copy <https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf>: Definition 6.26.
- V. Guruswami, C. Umans and S. Vadhan, "Unbalanced expanders and randomness extractors from Parvaresh–Vardy codes", *Journal of the ACM* 56(4) (2009), article 20, doi:10.1145/1538902.1538904; read as ECCC Report TR06-134, Revision 1, <https://eccc.weizmann.ac.il/report/2006/134/>, in the numbering of that version: Definition 4.12.
