# Forgetting brackets after imposing associativity

Let $A$ be any set. In the free magma on $A$, impose the smallest multiplicative congruence identifying $(xy)z$ with $x(yz)$ for all $x,y,z$. The resulting quotient is isomorphic, by a multiplication-preserving bijection, to the free semigroup of nonempty words over $A$. The forward map reads the letters in order, dropping the brackets; its inverse sends a word to the product of its letters in the quotient.

Source: [Mathlib, `FreeMagmaAssocQuotientEquiv`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Free.lean#L711 "FreeMagmaAssocQuotientEquiv").
