# Extractors with logarithmic seed extracting half the min-entropy

There is an [explicit](seeded-extractors.md) family of functions $\mathrm{Ext}_{n,k,\varepsilon} \colon \{0,1\}^n \times \{0,1\}^d \to \{0,1\}^m$, one for integers $1\le k\le n$ and dyadic errors $\varepsilon=2^{-s}$ with integer $s\ge1$ (round an arbitrary positive error tolerance down to such a value), such that each $\mathrm{Ext}_{n,k,\varepsilon}$ is a [$(k, \varepsilon)$ extractor](seeded-extractors.md) with $d = O(\log n + \log(1/\varepsilon))$ and $m \ge k/2$.

## Depends on

- [Seeded extractors](seeded-extractors.md)

## Proof depends on

- [Lossless condensers from Parvaresh–Vardy expanders](parvaresh-vardy-lossless-condensers.md)
- [Extraction from block sources](block-source-extraction.md)
- [Repeated extraction increases the output length](repeated-extraction-increases-the-output-length.md)
- [Leftover hash lemma as a strong extractor](../derandomization/leftover-hash-lemma-as-a-strong-extractor.md)

## Expansion

The proof is a recursion on the min-entropy: condense the source to min-entropy rate close to $1$, split it into a block source, extract from the blocks with a recursively constructed extractor and a base extractor whose seed is a constant factor shorter than its output, and lengthen the output by repeated extraction. A good expansion adds and links pages for its two remaining ingredients:

- a source of min-entropy rate close to $1$ split into blocks is close to a block source (Guruswami, Umans and Vadhan, Lemma 4.15 and Corollary 4.16; Vadhan's survey, Lemma 6.31);
- for every constant $t > 0$ there is an explicit family of $(k, \varepsilon)$ extractors with $m = \lceil k/2 \rceil$ and $d \le k/t + O(\log(n/\varepsilon))$, built from the lossless condenser, the leftover hash lemma and extraction from block sources with many blocks (Guruswami, Umans and Vadhan, Lemmas 4.11 and 4.14; Vadhan's survey, Lemmas 6.28 and 6.37).

## Sources

- V. Guruswami, C. Umans and S. Vadhan, "Unbalanced expanders and randomness extractors from Parvaresh–Vardy codes", *Journal of the ACM* 56(4) (2009), article 20, doi:10.1145/1538902.1538904; read as ECCC Report TR06-134, Revision 1, <https://eccc.weizmann.ac.il/report/2006/134/>, in the numbering of that version: Theorem 4.17 with its proof, using Lemmas 4.8, 4.11, 4.13, 4.18 and Corollary 4.16 and Theorem 4.3.
- S. P. Vadhan, "Pseudorandomness", *Foundations and Trends in Theoretical Computer Science* 7(1–3) (2012) 1–336, doi:10.1561/0400000010; author copy <https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf>: Theorem 6.36 with its proof.
