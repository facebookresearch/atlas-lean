# Extraction from block sources

A random variable $X = (X_1, X_2)$ is a *$(k_1, k_2)$ block source* if $X_1$ is a $k_1$-source and, for every value $x_1$, $X_2$ conditioned on $X_1 = x_1$ is a $k_2$-source.

Let $\mathrm{Ext}_1 \colon \{0,1\}^{n_1} \times \{0,1\}^{d_1} \to \{0,1\}^{m_1}$ be a [$(k_1, \varepsilon_1)$ extractor](seeded-extractors-condensers-and-unbalanced-expanders.md) and $\mathrm{Ext}_2 \colon \{0,1\}^{n_2} \times \{0,1\}^{d_2} \to \{0,1\}^{m_2}$ a $(k_2, \varepsilon_2)$ extractor with $m_2 \ge d_1$. Define $\mathrm{Ext}'((x_1, x_2), y_2) = (\mathrm{Ext}_1(x_1, y_1), z_2)$, where $y_1$ is the prefix of length $d_1$ and $z_2$ the suffix of length $m_2 - d_1$ of $\mathrm{Ext}_2(x_2, y_2)$. Then for every $(k_1, k_2)$ block source $X = (X_1, X_2)$ on $\{0,1\}^{n_1} \times \{0,1\}^{n_2}$, $\mathrm{Ext}'(X, U_{d_2})$ is $(\varepsilon_1 + \varepsilon_2)$-close to $U_{m_1} \times U_{m_2 - d_1}$.

## Depends on

- [Seeded extractors, lossless condensers and unbalanced vertex expanders](seeded-extractors-condensers-and-unbalanced-expanders.md)

## Proof depends on

None.

## Sources

- S. P. Vadhan, "Pseudorandomness", *Foundations and Trends in Theoretical Computer Science* 7(1–3) (2012) 1–336, doi:10.1561/0400000010; author copy <https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf>: Definition 6.26 and Lemma 6.27 with its proof.
- V. Guruswami, C. Umans and S. Vadhan, "Unbalanced expanders and randomness extractors from Parvaresh–Vardy codes", *Journal of the ACM* 56(4) (2009), article 20, doi:10.1145/1538902.1538904; read as ECCC Report TR06-134, Revision 1, <https://eccc.weizmann.ac.il/report/2006/134/>, in the numbering of that version: Definition 4.12 and Lemma 4.13 with its proof.
