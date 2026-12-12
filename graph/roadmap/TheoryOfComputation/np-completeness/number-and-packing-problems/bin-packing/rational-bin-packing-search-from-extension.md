# Searching for an optimum rational packing with an extension decider

If the binary rational packing extension language has a polynomial-time decider in the finite-alphabet finite-stack machine model, then a polynomial-time computation using that decider returns an optimum packing for each valid raw instance with $n$ items. It returns a present result with zero bins and the empty assignment on the encoded empty instance. It returns no result on words that fail to decode and on encodings of invalid instances. The output is the source's binary encoding of an optional bin count and assignment list, not merely a Boolean answer.

On a nonempty valid instance, one bin per item is feasible. Query the budgets from zero through $n$, with every item initially unprescribed, and take the least accepted budget $b$. Fix the assignment of one more item at each step by trying indices below $b$ and keeping an index precisely when the enlarged prescription still has an extension. An extension exists initially by the accepted query, so an index survives every step. The completed prescription is a feasible packing at budget $b$; a smaller budget would contradict minimality. The search makes at most $(n+1)+nb$ extension queries, each of polynomial bit length. Validation and the encoding of the final witness take polynomial time as well.

## Depends on

- [Extension of prescribed assignments in rational bin packing](rational-bin-packing-extension.md)

## Sources

- OpenAI Math, [`SearchOptimalConstruction.ofDecision` as used by `absoluteAdditiveAlgorithm_of_pEqualsNP`, and the four output guarantees](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Computability/BinPacking/Results/OptimalSearch.lean#L25-L56), with the [polynomial machine stages](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Computability/BinPacking/Search/SearchStageMachines.lean#L595-L605).
