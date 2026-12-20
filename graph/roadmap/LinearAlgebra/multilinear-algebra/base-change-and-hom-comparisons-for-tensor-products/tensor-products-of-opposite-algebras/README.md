# Tensor products of opposite algebras

Let $R$ and $S$ be commutative semirings with $S$ an $R$-algebra. Let $A$ be both an $R$-algebra and an $S$-algebra, and let $B$ be an $R$-algebra. Assume the scalar tower condition (`IsScalarTower R S A`): the given map $R\to A$ agrees with the composite $R\to S\to A$. Then $A^{\mathrm{op}}\otimes_R B^{\mathrm{op}}$ and $(A\otimes_R B)^{\mathrm{op}}$ are equivalent as $S$-algebras, where the opposite algebra reverses multiplication.

## Idea

Reversing multiplication in both factors reverses the order of a product of pure tensors. Reversing just one factor would not do this.

## Statements

- [Passing the opposite through tensoring](passing-the-opposite-through-tensoring.md) (`Algebra.TensorProduct.opAlgEquiv`)
