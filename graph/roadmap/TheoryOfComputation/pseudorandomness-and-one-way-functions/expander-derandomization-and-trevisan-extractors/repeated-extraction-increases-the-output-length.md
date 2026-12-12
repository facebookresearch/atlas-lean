# Repeated extraction increases the output length

Let $\mathrm{Ext}_1 \colon \{0,1\}^n \times \{0,1\}^{d_1} \to \{0,1\}^{m_1}$ be a [$(k_1, \varepsilon_1)$ extractor](seeded-extractors-condensers-and-unbalanced-expanders.md), let $\varepsilon_3 > 0$, and let $\mathrm{Ext}_2 \colon \{0,1\}^n \times \{0,1\}^{d_2} \to \{0,1\}^{m_2}$ be a $(k_2, \varepsilon_2)$ extractor for $k_2 = k_1 - m_1 - \log(1/\varepsilon_3)$. Then $\mathrm{Ext}' \colon \{0,1\}^n \times \{0,1\}^{d_1 + d_2} \to \{0,1\}^{m_1 + m_2}$, $\mathrm{Ext}'(x, (y_1, y_2)) = (\mathrm{Ext}_1(x, y_1), \mathrm{Ext}_2(x, y_2))$, is a $(k_1, \varepsilon_1 + \varepsilon_2 + \varepsilon_3)$ extractor.

## Depends on

- [Seeded extractors, lossless condensers and unbalanced vertex expanders](seeded-extractors-condensers-and-unbalanced-expanders.md)

## Proof depends on

None.

## Proof sketch

Conditioned on the output $W = \mathrm{Ext}_1(X, U_{d_1})$, which takes at most $2^{m_1}$ values, a $k_1$-source $X$ is still a $k_2$-source except with probability $\varepsilon_3$ over $W$ (the chain rule for min-entropy, Lemma 6.30 of Vadhan's survey), so $\mathrm{Ext}_2(X, U_{d_2})$ adds $m_2$ almost uniform bits.

## Sources

- S. P. Vadhan, "Pseudorandomness", *Foundations and Trends in Theoretical Computer Science* 7(1–3) (2012) 1–336, doi:10.1561/0400000010; author copy <https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf>: Lemma 6.38 and the paragraph after it, with Lemma 6.30.
