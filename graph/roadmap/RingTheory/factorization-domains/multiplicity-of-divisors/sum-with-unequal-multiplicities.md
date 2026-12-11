# Unequal extended multiplicities give the exact value on a sum

Let $R$ be a unital ring and $p,a,b\in R$. Use the extended multiplicity $v_p(x)$ for divisibility on the left by powers of $p$. If $v_p(a)\ne v_p(b)$, then

$$v_p(a+b)=\min\{v_p(a),v_p(b)\}.$$

One of the two values may be infinite. The divisor $p$ need not be prime, and multiplication in $R$ need not be commutative.

## Sources

- Ross Paterson, [*Introduction to the $p$-adic numbers*](https://ramifiedprime.github.io/Teaching/BristolpAdics/Notes.pdf), February 2024, §1.1, Proposition 1.3(c), pp. 3–4, restricted to integer inputs for a prime $p$. The declaration concerns the divisibility exponent in any ring, not the rational valuation on a field.
- Victor Shoup, [*A Computational Introduction to Number Theory and Algebra*](https://shoup.net/ntb/ntb-v2.pdf), version 2 (2008), §1.3, Exercise 1.29, p. 13, for the unequal case over the integers.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [emultiplicity_add_eq_min](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Multiplicity.lean#L658 "emultiplicity_add_eq_min").
