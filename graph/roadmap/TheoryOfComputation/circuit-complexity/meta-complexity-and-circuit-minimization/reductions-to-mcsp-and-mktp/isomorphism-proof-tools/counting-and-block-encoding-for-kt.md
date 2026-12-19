# Counting and block encoding for KT estimates

The entropy estimate uses different arguments for its two tails. Its proof breaks down into the low-KT counting bound (Proposition 2.3), the construction of an efficiently decodable encoding from a sampler (Encoding Lemma 4.1), and the amortization of decoding and rounding costs (Blocking Lemma 3.3).

For the counting step, bound the mass of strings with short descriptions using the largest probability of a single string. For the encoding step, the decoder takes an index and returns a sampler input; the sampler outputs the desired string. For blocking, one index describes a tuple of samples rather than a single sample. Corollary 4.5 applies the encoding lemma to the block sampler and then the blocking lemma to the concatenation. These are separate proof prerequisites: a short description without a bound on decoding time does not give the required KT upper bound.

## Depends on

- [KT complexity and the minimum KT problem MKTP](../kt-complexity-and-mktp.md)
- [Uniform polynomial-time sampling within a multiplicative factor](../multiplicative-sampling-of-distribution-ensembles.md)

## Proof depends on

None.

## Sources

- E. Allender, J. A. Grochow, D. van Melkebeek, C. Moore and A. Morgan, [“Minimum Circuit Size, Graph Isomorphism, and Related Problems”](https://doi.org/10.1137/17M1157970), *SIAM Journal on Computing* 47(4), 2018, Proposition 2.3, Definition 2.4, Lemmas 3.3 and 4.1, and the proof of Corollary 4.5.
