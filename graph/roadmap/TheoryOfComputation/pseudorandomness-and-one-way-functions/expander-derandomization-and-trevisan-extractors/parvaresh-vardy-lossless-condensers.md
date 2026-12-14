# Lossless condensers from Parvaresh–Vardy expanders

For every constant $\alpha \in (0, 1)$ there is an [explicit](seeded-extractors.md) family of functions $\mathrm{Con}_{n,k,\varepsilon} \colon \{0,1\}^n \times \{0,1\}^d \to \{0,1\}^m$, one for integers $1\le k\le n$ and dyadic errors $\varepsilon=2^{-s}$ with integer $s\ge1$ (round an arbitrary positive error tolerance down to such a value), such that each $\mathrm{Con}_{n,k,\varepsilon}$ is a [$k \to_\varepsilon k + d$ lossless condenser](lossless-condensers.md) with $d = (1 + 1/\alpha) \cdot (\log n + \log k + \log(1/\varepsilon)) + O(1)$ and $m \le 2d + (1 + \alpha) k$.

## Depends on

- [Seeded extractors](seeded-extractors.md)
- [Condensers and lossless condensers](lossless-condensers.md)

## Proof depends on

- [Lossless condensers are unbalanced vertex expanders](lossless-condensers-are-unbalanced-vertex-expanders.md)
- [Unbalanced expanders from Parvaresh–Vardy codes](parvaresh-vardy-unbalanced-expanders.md)
- [Deterministic construction of irreducible polynomials over finite fields](../../../FieldTheory/finite-fields/deterministic-construction-of-irreducible-polynomials.md)

## Sources

- V. Guruswami, C. Umans and S. Vadhan, "Unbalanced expanders and randomness extractors from Parvaresh–Vardy codes", *Journal of the ACM* 56(4) (2009), article 20, doi:10.1145/1538902.1538904; read as ECCC Report TR06-134, Revision 1, <https://eccc.weizmann.ac.il/report/2006/134/>, in the numbering of that version: Theorem 1.7, obtained in Section 4.1 from Theorem 3.5 (the parameters of the Parvaresh–Vardy expanders, Theorem 1.3 generalized, whose proof finds the field and the polynomial $E$ deterministically) by Lemmas 4.1 and 4.2, with its generalization Theorem 4.3.
- S. P. Vadhan, "Pseudorandomness", *Foundations and Trends in Theoretical Computer Science* 7(1–3) (2012) 1–336, doi:10.1561/0400000010; author copy <https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf>: Theorem 6.34, obtained from Theorem 5.35 by Proposition 6.33.
