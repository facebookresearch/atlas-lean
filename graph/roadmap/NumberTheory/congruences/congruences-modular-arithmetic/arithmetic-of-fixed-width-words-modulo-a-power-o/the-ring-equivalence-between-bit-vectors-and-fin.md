# The ring equivalence between bit vectors and finite residues

For each natural width $w$, the map sending a $w$-bit vector to its unsigned value is a ring isomorphism onto the integers from $0$ through $2^w-1$ with arithmetic modulo $2^w$. The inverse writes the representative in exactly $w$ bits. Both zero and one are reduced modulo $2^w$; at width zero the ring has one element.

Source: Mathlib, [BitVec, line 106](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Data/BitVec.lean#L106 "BitVec.equivFin").
