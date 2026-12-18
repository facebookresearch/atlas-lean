# Guruswami–Wang deletion codes in the high-noise and high-rate regimes

There are efficiently decodable binary codes correcting a small delta fraction of deletions at rate one minus roughly the square root of delta, and others correcting nearly half of the bits being deleted at positive rate.

**Theorem (Guruswami–Wang, 2017).** There are absolute constants $c > 0$ and $\delta_0 > 0$ such that:

1. (High rate) For every $\delta \in (0, \delta_0)$ there are explicit binary codes of rate at least $1 - c\sqrt{\delta}\log_2(1/\delta)$ that can be decoded in polynomial time from any pattern of at most $\delta n$ deletions, $n$ the code length.
2. (High noise) For every $\epsilon \in (0, \tfrac12)$ there are explicit binary codes of rate at least $c\, \epsilon^{3}$ that can be decoded in polynomial time from any pattern of at most $(\tfrac12 - \epsilon) n$ deletions.

No binary code family of positive rate corrects a $\tfrac12$ fraction of deletions, since a deletion pattern can reduce every codeword to a constant string of length about $n/2$.

## Expansion

Both constructions concatenate an outer code over a large alphabet that corrects errors and erasures with short inner binary codes designed for deletions, separated by buffers (long runs of zeros) that let the decoder locate inner blocks after deletions. In the high-rate regime, inner codes are found by brute force and the buffer length is tuned to $\sqrt{\delta}$ of the block length; in the high-noise regime, inner codes are chosen to be robust to a $\tfrac12 - \epsilon$ fraction of deletions using strings with balanced run structure, and list-decoding of the outer code handles the remaining ambiguity.

Key unstated prerequisites needed before this node is ready for formalization:

- Concatenation with buffers for the deletion channel.
- Outer codes over large alphabets correcting errors and erasures, including list decoding.
- The trivial $\tfrac12$ deletion barrier for binary codes (deleting all minority symbols).

## Depends on

- [Edit distance algorithm](../../../../ComputerScience/string-algorithms/edit-distance/edit-distance.md)
- [Product distance of concatenated linear codes](../../code-concatenation-and-the-zyablov-bound/concatenation-distance-product.md)

## Proof depends on

- [Edit distance algorithm](../../../../ComputerScience/string-algorithms/edit-distance/edit-distance.md)
- [Product distance of concatenated linear codes](../../code-concatenation-and-the-zyablov-bound/concatenation-distance-product.md)
- [Reed-Solomon code](../../reed-solomon-codes/code.md)
- [Berlekamp-Welch corrects every error of weight at most $\lfloor (n-k)/2 \rfloor$](../../reed-solomon-codes/decode-encode-add.md)

## Sources

- V. Guruswami and C. Wang, "Deletion codes in the high-noise and high-rate regimes", *IEEE Transactions on Information Theory* 63(4) (2017), 1961–1970, [doi:10.1109/TIT.2017.2659765](https://doi.org/10.1109/TIT.2017.2659765) (main theorems).
