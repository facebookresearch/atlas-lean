# Bounded evaluation is primitive recursive

For a partial recursive code $c$ and natural numbers $k,n$, let $E_k(c,n)$ be the [bounded value](bounded-evaluation-of-partial-recursive-codes.md), either a natural number or $\bot$. The function

$$
((k,c),n)\longmapsto E_k(c,n)
$$

is primitive recursive in all its arguments together.

Here a pair has its [natural number code](../../../SetTheory/sets-functions-relations/pairing-two-natural-numbers/definition-of-pairing-two-natural-numbers.md). The code numbers of zero, successor and the two projections are $0,1,2,3$, in that order. If $u,v$ are the numbers of $f,g$, the numbers of their pairing, composition ($f$ after $g$) and primitive recursion (base $f$, step $g$) are respectively

$$
4\langle u,v\rangle+4,\qquad 4\langle u,v\rangle+6,\qquad 4\langle u,v\rangle+5.
$$

The search with test $f$ has number $4u+7$. The output encoding assigns $0$ to $\bot$ and $x+1$ to a returned number $x$. As usual for primitive recursion on encoded types, the numerical map decodes its input, applies the function if decoding succeeds, and encodes the optional result. A failed input decoding has code $0$ and a successful decoding adds one to the output encoding.

## Sources

- Mathlib, [`Nat.Partrec.Code.primrec_evaln`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Computability/PartrecCode.lean#L937-L938), with [the code numbering](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Computability/PartrecCode.lean#L114-L123), [its inverse](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Computability/PartrecCode.lean#L171-L182), [primitive recursion on encoded types](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Computability/Primrec/Basic.lean#L172-L175), [optional values](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Logic/Encodable/Basic.lean#L144-L156) and [pairs](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Logic/Encodable/Basic.lean#L335-L337).
