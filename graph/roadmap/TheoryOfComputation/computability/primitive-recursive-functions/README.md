# Primitive recursive functions

The unary primitive recursive functions on the natural numbers are the least class containing zero, successor and the two projections for the fixed encoding of pairs by natural numbers, closed under pairing outputs, composition and primitive recursion. The recursion takes members $f,g$ to the function on encoded pairs $(a,n)$ whose value $h(a,n)$ satisfies $h(a,0)=f(a)$ and $h(a,n+1)=g(\langle a,\langle n,h(a,n)\rangle\rangle)$, where angle brackets denote the pairing.

## Idea

The second input fixes the number of recursive stages before evaluation begins. It is not a search for a stopping condition that might never occur.

## Statements

- [Primitive recursion with a parameter](primitive-recursion-with-a-parameter.md) (`Nat.Primrec`)
