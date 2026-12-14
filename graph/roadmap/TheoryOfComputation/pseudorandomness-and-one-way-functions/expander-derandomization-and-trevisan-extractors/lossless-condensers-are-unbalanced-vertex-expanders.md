# Lossless condensers are unbalanced vertex expanders

Let $n, d, m \in \mathbb{N}$, let $k$ be such that $K = 2^k$ is an integer, assume $m\ge k+d$, and let $\varepsilon > 0$. A function $\mathrm{Con} \colon \{0,1\}^n \times \{0,1\}^d \to \{0,1\}^m$ is a [$k \to_\varepsilon k + d$ lossless condenser](lossless-condensers.md) if and only if the corresponding bipartite multigraph, with $2^n$ left vertices, $2^m$ right vertices and left degree $D = 2^d$, is an [$(=K, (1 - \varepsilon) D)$ vertex expander](unbalanced-vertex-expanders.md).

## Depends on

- [Condensers and lossless condensers](lossless-condensers.md)
- [Bipartite multigraphs from neighbor functions and unbalanced vertex expanders](unbalanced-vertex-expanders.md)

## Proof depends on

None.

## Remarks

The library proves this equivalence for arbitrary finite alphabets: `MathlibExt.Combinatorics.Coding.LosslessCondenserExpansion.condenser_iff`.

## Sources

- S. P. Vadhan, "Pseudorandomness", *Foundations and Trends in Theoretical Computer Science* 7(1–3) (2012) 1–336, doi:10.1561/0400000010; author copy <https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf>: Proposition 6.33 with its proof.
- V. Guruswami, C. Umans and S. Vadhan, "Unbalanced expanders and randomness extractors from Parvaresh–Vardy codes", *Journal of the ACM* 56(4) (2009), article 20, doi:10.1145/1538902.1538904; read as ECCC Report TR06-134, Revision 1, <https://eccc.weizmann.ac.il/report/2006/134/>, in the numbering of that version: Lemma 4.1, which credits the equivalence to Ta-Shma, Umans and Zuckerman.
