# The natural numbers are a model of Peano arithmetic

The standard structure $\mathbb{N}$ satisfies every axiom of Peano arithmetic, including the induction
axioms with parameters: fix the values of the parameters, then induct on the induction variable.

## Remarks

For every $\psi$ in the axiom set, $\mathbb N\models\psi$. In the induction case the parameter tuple is fixed throughout the induction. This does not assert that PA axiomatizes all sentences true in $\mathbb N$.

## Sources

- [`Cslib.Logic.FOL.Arithmetic.nat_models_PA`](https://github.com/facebookresearch/atlas-lean/blob/015cad75057dd7a6c49faa00ea11d9cfa10e6a0d/CSLibExt/Logics/FirstOrder/Arithmetic.lean#L350-L382), the formal statement and proof.
- H. B. Enderton, *A Mathematical Introduction to Logic*, 2nd ed. (2001), §3.7, pp. 269–270, the universal closures of the induction formulas for Peano arithmetic. The proof for this arithmetic structure and its encoding is the linked theorem.
