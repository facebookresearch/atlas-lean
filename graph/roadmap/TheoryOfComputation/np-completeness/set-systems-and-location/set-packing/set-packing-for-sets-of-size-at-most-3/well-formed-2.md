# Well Formed

An instance (`SetPackingInstance`, as for SET PACKING) is a triple $(n, C, K)$: the size $n$ of the universe, a list $C$ of subsets, each a list of natural numbers, and the bound $K$. Well-formedness of an instance: it is a well-formed SET PACKING instance (every set is a
duplicate-free list of elements of the universe), every set has at most three elements, and
`0 < K ≤ |C|`.
