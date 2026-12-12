# Extension of prescribed assignments in rational bin packing

A raw packing instance is a finite list of pairs of natural numbers $(p_i,q_i)$. It is valid if every pair satisfies $0<p_i\le q_i$; its item sizes are the rationals $p_i/q_i$. Fix a natural bin budget $b$. A prescription list has either no prescription or a prescribed natural bin index at each position.

An extension is a list of bin indices, one per item, that agrees with a prescription list of the same length, uses only indices in $\{0,\ldots,b-1\}$, and has rational load at most one in each bin. An extension query is positive if the instance is valid and an extension exists. A prescription list of a different length cannot be extended. With $b=0$ the empty instance and empty prescription admit the empty extension; a nonempty instance does not. For a valid instance with an unprescribed position for every item, the decision is whether the minimum bin count is at most $b$.

The binary extension language consists of the full encodings of positive queries. Encode the budget first, then the list of items, then the list of prescriptions. Encode a natural by prefixing each canonical little-endian digit with a one, followed by a terminating zero; encode a list by prefixing each element with a one and ending with zero. An item is the concatenation of the encodings of its numerator and denominator. An unprescribed position encodes as zero; a prescribed one encodes as one followed by the encoded index. Both lists must be completely decoded, with no trailing bits left over. Words that fail full decoding or decode to invalid instances or mismatched lists are outside the language.

## Related topics

- [Feasible bin packing instances](bin-packing-feasible.md) uses integer sizes and a capacity parameter instead of rational sizes and capacity one.

## Sources

- OpenAI Math, [extension semantics and agreement](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Computability/BinPacking/Search/SearchInitializeEncoding.lean#L12-L18), [the unprescribed optimum test](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Computability/BinPacking/Search/SearchInitializeEncoding.lean#L344-L353), [query encoding and full decoding](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Computability/BinPacking/Arithmetic/GraphTallyMachine.lean#L12-L39), and [the binary language](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Computability/BinPacking/Search/SearchInitializeEncoding.lean#L728-L731). These definitions and the unprescribed optimum test are used in the proof of `OAI.BinPackingGap.main_results`, for which the repository specifies a [Comparator check](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/BinPackingGap.json).
