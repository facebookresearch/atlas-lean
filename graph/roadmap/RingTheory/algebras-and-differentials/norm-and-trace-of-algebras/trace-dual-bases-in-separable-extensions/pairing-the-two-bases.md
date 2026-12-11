# Trace products of the dual and original basis vectors

Let $L/K$ be a finite separable field extension, $(b_i)_{i\in I}$ a $K$-basis indexed by a finite set, and $(b_i^\vee)_{i\in I}$ its trace-dual basis. For every $i,j\in I$,

$$\operatorname{Tr}_{L/K}(b_i^\vee b_j)=\begin{cases}1,&j=i,\\0,&j\ne i.\end{cases}$$

This pairs the two different bases; it is not an assertion that the original basis is orthonormal for the trace form.

## Sources

- Allen Altman and Steven Kleiman, [*A Term of Commutative Algebra*](https://web.mit.edu/18.705/www/13Ed.pdf), September 1, 2013, proof of Theorem (24.17), p. 150, for the Kronecker-delta pairing of the chosen bases in the finite Galois closure.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [Module.Basis.trace_traceDual_mul](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Trace/Basic.lean#L560 "Module.Basis.trace_traceDual_mul").
