# Searching for an optimum rational packing with an extension decider

Suppose a decider for the binary rational packing extension language consumes the raw query bits and returns one bit in time polynomial in the query length. The decider uses finitely many stacks, each with a finite alphabet. There is a polynomial-time computation in the same finite-stack, finite-alphabet model that uses the decider to return an optimum packing for each encoded valid raw instance. It returns a present result with zero bins and the empty assignment on the encoded empty instance. It returns no result on words that fail to decode and on encodings of invalid instances. The output is the binary encoding of an optional bin count and assignment list, not merely a Boolean answer.

On a nonempty valid instance with $n$ items, one bin per item is feasible. Query budgets $1,2,\ldots,n$, with every item initially unprescribed, and stop at the first accepted budget $b$. Fix the assignment of one more item in list order by trying bin indices $0,1,\ldots,b-1$ and keeping the first index for which the enlarged prescription still has an extension. An extension exists initially by the accepted query, so an index survives each step. The completed prescription is a feasible packing at budget $b$; a smaller budget would contradict minimality. The search makes at most $b+nb\le n(n+1)$ extension queries, each of polynomial bit length in the encoded input. Validation and the encoding of the final witness take polynomial time as well.

## Depends on

- [Extension of prescribed assignments in rational bin packing](rational-bin-packing-extension.md)

## Sources

- OpenAI Math, [`SearchSemantics`, including initialization, update and fuel](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Computability/BinPacking/Search/SearchInitializeEncoding.lean#L260-L309), [`search_query_count`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Computability/BinPacking/Search/SearchInitializeEncoding.lean#L689-L695), and [the output guarantees and `SearchOptimalConstruction.ofDecision`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Computability/BinPacking/Search/SearchInitializeEncoding.lean#L1011-L1181). These results are used in `OAI.BinPackingGap.main_results`, for which the repository specifies a [Comparator check](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/BinPackingGap.json).
