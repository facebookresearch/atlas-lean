# The binary rational packing extension language belongs to NP

Encode the bin budget as a natural number in binary, the items as a list of binary numerator–denominator pairs, and the prescriptions as a list of optional binary bin indices. Use the self-delimiting natural and list encodings of the source. The language consists of exactly the fully decoded, valid queries that admit an extension, with malformed words rejected. This language belongs to $\mathsf{NP}$ for the finite-alphabet finite-stack machine model with binary witnesses.

A witness lists all assigned bin indices. The verifier checks the list lengths, item validity, range of the indices, agreement with every prescribed index and that the sum of item sizes assigned to any one bin is at most one. Only bins that appear in the witness need to be inspected, even when the numerical budget has exponentially large value. Rational arithmetic can use a running denominator that is a product of the input denominators. Its bit length is bounded by the sum of the bit lengths of those denominators, not by their numerical product; the numerator and intermediate arithmetic also have polynomial bit length. The list of indices has polynomial length in the encoded query, including when the bin budget is zero.

## Depends on

- [Extension of prescribed assignments in rational bin packing](rational-bin-packing-extension.md)
- [The complexity class NP](../../../complexity-classes/the-classes-p-np-and-conp/np.md)

## Sources

- OpenAI Math, [`packingExtensionVerifier`, `packingExtensionVerifier_accepts` and `packingExtension_inNP`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Computability/BinPacking/Search/ExtensionVerifier.lean#L633-L648), with the [capacity verifier and denominator budget](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Computability/BinPacking/Search/ExtensionVerifierPipeline.lean#L29-L100).
