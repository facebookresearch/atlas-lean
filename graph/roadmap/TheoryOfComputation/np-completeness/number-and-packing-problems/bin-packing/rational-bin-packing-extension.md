# Extension of prescribed assignments in rational bin packing

A raw packing instance is a finite list of pairs of natural numbers $(p_i,q_i)$. It is valid if every pair satisfies $0<p_i\le q_i$; its item sizes are the rationals $p_i/q_i$. Fix a natural bin budget $b$. A partial assignment is a list of the same length as the instance, with either no prescription or a prescribed natural bin index at each position.

An extension is a list of bin indices, one per item, that agrees with every prescription, uses only indices in $\{0,\ldots,b-1\}$, and has rational load at most one in each bin. An extension query is positive if the instance is valid and an extension exists. With $b=0$ the empty instance and empty prescription admit the empty extension; a nonempty instance does not. In particular, prescribing no bins asks exactly whether there is a packing in at most $b$ bins.

## Depends on

- [Feasible bin packing instances](bin-packing-feasible.md), the related integer model. Here the capacity is one and the sizes are rational.

## Sources

- OpenAI Math, `RawInstance.Valid` and `RawPacking.Feasible` in the [fixed problem interface](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/BinPackingGap.lean#L208-L248); the [all-unprescribed equivalence](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Computability/BinPacking/Search/ExtensionVerifier.lean#L650-L655).
