# Primitive recursion with a parameter

The unary primitive recursive functions on the natural numbers are the least class containing zero, successor and the two projections for the fixed encoding of pairs by natural numbers, closed under pairing outputs, composition and primitive recursion. The recursion takes members $f,g$ to the function on encoded pairs $(a,n)$ whose value $h(a,n)$ satisfies $h(a,0)=f(a)$ and $h(a,n+1)=g(\langle a,\langle n,h(a,n)\rangle\rangle)$, where angle brackets denote the pairing.

Source: Mathlib, [`Nat.Primrec`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Computability/Primrec/Basic.lean#L57 "Nat.Primrec").
