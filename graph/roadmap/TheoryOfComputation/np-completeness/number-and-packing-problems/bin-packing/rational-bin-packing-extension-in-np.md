# The binary rational packing extension language belongs to NP

The binary rational packing extension language belongs to $\mathsf{NP}$ in the following model: a witness $w$ is a binary word of length at most a polynomial in the query length $|x|$, and the verifier receives the binary pair word $1^{|x|}0xw$. The verifier returns a bit in time polynomial in the length of that pair word, using finitely many stacks with a finite alphabet on each stack. It accepts a query if and only if some witness within the bound makes the verifier return one.

A witness lists all assigned bin indices. The verifier checks the list lengths, item validity, range of the indices, agreement with every prescribed index and that the sum of item sizes assigned to any one bin is at most one. Only bins that appear in the witness need to be inspected, even when the numerical budget is exponentially large in the input length. Rational arithmetic can use a running denominator that is a product of the input denominators. Its bit length is bounded by the sum of the bit lengths of those denominators; the numerator and intermediate arithmetic also have polynomial bit length. The list of indices has polynomial length in the encoded query, including when the bin budget is zero.

## Depends on

- [Extension of prescribed assignments in rational bin packing](rational-bin-packing-extension.md)

## Sources

- OpenAI Math, [`packingExtensionVerifier`, `packingExtensionVerifier_accepts` and `packingExtension_inNP`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Computability/BinPacking/Search/ExtensionVerifier.lean#L633-L648), with the [capacity verifier and denominator budget](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Computability/BinPacking/Search/ExtensionVerifierPipeline.lean#L29-L100). The verifier theorem is used in `OAI.BinPackingGap.main_results`, for which the repository specifies a [Comparator check](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/BinPackingGap.json).
