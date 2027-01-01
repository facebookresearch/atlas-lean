# Bar coalgebra and coderivation characterization of $A_\infty$-algebras

An $A_\infty$-algebra structure on a graded module $A$ is equivalent to a degree-$1$ square-zero coderivation on the reduced tensor coalgebra $T^c(A[1])$, translating all Stasheff identities into the single equation $b^2 = 0$.

Let $R$ be a commutative ring and $A$ a $\mathbb Z$-graded $R$-module. Let $A[1]$ denote its degree shift with $(A[1])^k = A^{k+1}$ (so a homogeneous element $a \in A$ has shifted degree $\|a\| = |a| - 1$ in $A[1]$), and form the **reduced tensor coalgebra**

$$
\overline{T}^c(A[1]) = \bigoplus_{n=1}^{\infty} (A[1])^{\otimes_R n}
$$

equipped with the deconcatenation coproduct $\Delta(a_n | \cdots | a_1) = \sum_{i=1}^{n-1} (a_n | \cdots | a_{i+1}) \otimes (a_i | \cdots | a_1)$.

1. **Universal property of coderivations:** Projection to the cogenerators $(A[1])^{\otimes 1}$ induces a bijection between degree-$1$ coalgebra coderivations $b : \overline{T}^c(A[1]) \to \overline{T}^c(A[1])$ and sequences of degree-$1$ $R$-linear maps $b_d : (A[1])^{\otimes d} \to A[1]$ ($d \ge 1$), via

$$
b(a_n | \cdots | a_1) = \sum_{m=1}^{n} \sum_{j=0}^{n-m} (-1)^{\sum_{i=1}^{j} \|a_i\|} \bigl(a_n | \cdots | a_{j+m+1} | b_m(a_{j+m} | \cdots | a_{j+1}) | a_j | \cdots | a_1\bigr).
$$

2. **Codifferential equivalence:** Under the identification $b_d = \mu^d$ on shifted degrees, the single condition $b \circ b = 0$ on $\overline{T}^c(A[1])$ holds if and only if the family $\{\mu^d\}_{d \ge 1}$ satisfies the Stasheff $A_\infty$-relations for every $d \ge 1$. The resulting dg-coalgebra $BA = (\overline{T}^c(A[1]), b)$ is the **bar construction** of $A$.

3. **Morphisms:** Under the same correspondence, $A_\infty$-algebra morphisms $f = \{f^d\}_{d \ge 1} : A \to A'$ correspond bijectively to dg-coalgebra homomorphisms $Bf : BA \to BA'$.

## Depends on

- [$A_\infty$-algebras and the Stasheff quadratic relations](a-infinity-algebra-and-stasheff-relations.md)
- [Tensor coalgebra of a graded module](../../../../../../CategoryTheory/homological-algebra/homotopy-and-derived-categories/tensor-coalgebra.md)

## Proof depends on

- [$A_\infty$-algebras and the Stasheff quadratic relations](a-infinity-algebra-and-stasheff-relations.md)
- [Cofreeness of the tensor coalgebra among conilpotent coalgebras](../../../../../../CategoryTheory/homological-algebra/homotopy-and-derived-categories/tensor-coalgebra-cofreeness.md)

## Sources

- B. Keller, *Introduction to $A$-infinity algebras and modules*, Homology Homotopy Appl. 3 (2001), 1–35, §3.6, [doi:10.4310/hha.2001.v3.n1.a1](https://doi.org/10.4310/hha.2001.v3.n1.a1).
- J.-L. Loday and B. Vallette, *Algebraic Operads*, Springer, 2012, §9.2.2 (Bar construction and $A_\infty$-algebras), [doi:10.1007/978-3-642-30362-3](https://doi.org/10.1007/978-3-642-30362-3).
- M. Kontsevich and Y. Soibelman, *Notes on $A_\infty$-algebras, $A_\infty$-categories and non-commutative geometry*, Lecture Notes in Physics 757, Springer, 2009, §4.1–4.2, [doi:10.1007/978-3-540-68030-7_6](https://doi.org/10.1007/978-3-540-68030-7_6).
