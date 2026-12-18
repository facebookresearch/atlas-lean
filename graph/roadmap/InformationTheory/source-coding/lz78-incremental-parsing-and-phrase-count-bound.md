# LZ78 incremental parsing and phrase-count bound

This node collects the Lempel–Ziv 1978 parsing and its code-length bound over an alphabet $\mathcal{A}$ with
$\lvert \mathcal{A} \rvert \ge 2$.

## Expansion

1. **Phrase count.** For each finite alphabet $\mathcal A$ with $|\mathcal A|\ge 2$, prove that there is a sequence $\varepsilon_n\to 0$, independent of the input word, with $1-\varepsilon_n>0$ for every $n\ge 2$, such that the incremental phrase count satisfies $c(n)\le n/((1-\varepsilon_n)\log_{|\mathcal A|}n)$ for every word of length $n\ge 2$. Count the last phrase even when it repeats, relate the incremental count to the maximum distinct-phrase count in Section II, inequality (6), and account for the finite lengths not covered by eventual positivity.
2. **Bit length.** Prove that for each nonempty input word of length $n$ over $\mathcal A$, the binary block encoding has bit length strictly less than $c(n)(\log_2 c(n)+\log_2|\mathcal A|+1)$, counting the final phrase even when it repeats. The estimate is obtained by summing the field widths in Section II, proof of Theorem 2, p. 533.
3. **Statement prerequisite and coding.** State the general computable encoder/decoder contract, including the representations and permitted decoder side information, and verify that the binary LZ78 block encoder and decoder satisfy it when the block length $n$ is known to the decoder.

## Depends on

- [LZ78 incremental parsing](../../ComputerScience/not-yet-classified/lz78/parse.md)
- [LZ78 encoding](../../ComputerScience/not-yet-classified/lz78/encode.md)
- [Binary serialization of LZ78 block tokens](lz78-binary-block-encoding.md)
- [Binary LZ78 decoding with a known block length](lz78-binary-block-decoding.md)

## Proof depends on

- [Proper prefixes of an LZ78 phrase are earlier phrases](../../ComputerScience/not-yet-classified/lz78/prefix-mem-parse.md)
- [Only the final LZ78 phrase can repeat](lz78-terminal-phrase-repetition.md)
- [Binary LZ78 block decoding inverts encoding](lz78-binary-block-round-trip.md)
- [Distinct-parsing inequality for the LZ78 parse](lz78-compression/mul-length-parse-le.md)
- [The Lempel–Ziv correction term tends to zero](lz78-compression/tendsto-phrase-count-eps.md)
- [The phrase-count bound applies for all large lengths](lz78-compression/eventually-one-sub-phrase-count-eps-mul.md)

## Sources

- J. Ziv and A. Lempel, Compression of individual sequences via variable-rate coding, IEEE Trans. Inform. Theory 24(5)
  (1978), 530–536: Section II, inequality (6) (the phrase-count bound, from Lempel and Ziv 1976, Theorem 2), and the proof
  of Theorem 2 (incremental parsing (12), its coding, and the bound $L < (p + 1)(\log (p + 1) + \log (2\alpha))$).
  <http://pzs.dstu.dp.ua/ComputerGraphics/ic/bibl/ziv_lempel_1978.pdf>
