# The exceptional language of the block coding

Let $\Sigma$ be a finite alphabet and $\Gamma = \Sigma \cup \{A, B, 0\}$ the alphabet of the [coding of infinite words by blocks of zeros](coding-of-words-by-blocks-of-zeros.md), with $A$, $B$ and $0$ not in $\Sigma$. Let $\mathcal L \subseteq \Gamma^\omega$ be the union of the following two sets:

- $\mathcal L_1$, the infinite words over $\Gamma$ that do not begin with $A\,0\,a\,B$ for any letter $a \in \Sigma$;
- $\mathcal L_2$, the infinite words over $\Gamma$ that contain a factor $B\,0^n\,a\,A\,0^m\,b$ or a factor $A\,0^n\,a\,B\,0^m\,b$, where $a$ and $b$ are letters of $\Sigma$ and $m$, $n$ are integers with $1 \le m \le n$.

## Depends on

- [The coding of infinite words by blocks of zeros](coding-of-words-by-blocks-of-zeros.md)

## Proof depends on

None.

## Sources

- Olivier Finkel and Michał Skrzypczak, *On the expressive power of non-deterministic and unambiguous Petri nets over infinite words*, Fundamenta Informaticae 183(3–4), 2021, pp. 243–291, doi:10.3233/FI-2021-2088; read as arXiv:2107.04025v2, <https://arxiv.org/abs/2107.04025v2>, which carries the journal page numbers used here: §4, the languages $\mathcal L_1$ and $\mathcal L_2$ defined before Lemma 4.4 (p. 257).
