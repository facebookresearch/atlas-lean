# Reading coordinates in the trace-dual basis

Let $b=(b_i)_{i\in I}$ be a $K$-basis of a finite separable field extension $L/K$, with $I$ finite. Write $b^\vee$ for the basis dual to $b$ under $(x,y)\mapsto\operatorname{Tr}_{L/K}(xy)$. If $x=\sum_{i\in I}c_i b_i^\vee$, then for each $i\in I$ its coefficient is

$$c_i=\operatorname{Tr}_{L/K}(x b_i).$$

The expansion uses the dual basis; the trace on the right uses the original basis vector.

## Sources

- Allen Altman and Steven Kleiman, [*A Term of Commutative Algebra*](https://web.mit.edu/18.705/www/13Ed.pdf), September 1, 2013, proof of Theorem (24.17), p. 150, for reading the coefficients in their chosen trace-dual basis in the Galois closure. The pinned statement applies to every element of any finite separable extension.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [Module.Basis.traceDual_repr_apply](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Trace/Basic.lean#L555 "Module.Basis.traceDual_repr_apply").
