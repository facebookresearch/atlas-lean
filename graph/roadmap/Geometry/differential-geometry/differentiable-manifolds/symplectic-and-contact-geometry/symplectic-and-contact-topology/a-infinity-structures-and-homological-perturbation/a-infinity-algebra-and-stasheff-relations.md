# $A_\infty$-algebras and the Stasheff quadratic relations

An $A_\infty$-algebra over a commutative ring equips a graded module with a sequence of multilinear operations $\mu^d$ of cohomological degree $2 - d$ obeying the quadratic Stasheff identities, relaxing strict associativity up to coherent higher homotopies.

Let $R$ be a commutative ring with identity and let $A = \bigoplus_{k \in \mathbb Z} A^k$ be a $\mathbb Z$-graded (or $\mathbb Z/2$-graded) $R$-module. For a homogeneous element $a \in A^{|a|}$, write $\|a\| = |a| - 1$ for its reduced degree and set $\maltese_n = \sum_{j=1}^n \|a_j\|$ for any tuple $(a_1, \dots, a_n)$ (with $\maltese_0 = 0$).

1. **$A_\infty$-algebra structure:** A (non-unital) **$A_\infty$-algebra** structure on $A$ over $R$ is a family of $R$-multilinear maps $\mu^d : A^{\otimes_R d} \to A$ of cohomological degree $2 - d$ (one for each integer $d \ge 1$) satisfying for every $d \ge 1$ and all homogeneous $a_1, \dots, a_d \in A$ the **Stasheff $A_\infty$-relations**:

$$
\sum_{m=1}^{d} \sum_{n=0}^{d-m} (-1)^{\maltese_n} \mu^{d-m+1}\bigl(a_d, \dots, a_{n+m+1}, \mu^m(a_{n+m}, \dots, a_{n+1}), a_n, \dots, a_1\bigr) = 0.
$$

2. **Low-arity identities and dg-algebra specialization:** For $d = 1$, $\mu^1(\mu^1(a)) = 0$, so $(A, \mu^1)$ is a cochain complex. For $d = 2$, $\mu^1(\mu^2(a_2, a_1)) + \mu^2(a_2, \mu^1(a_1)) + (-1)^{\|a_1\|} \mu^2(\mu^1(a_2), a_1) = 0$, so $\mu^2$ descends to cohomology $H^*(A, \mu^1)$. For $d = 3$, $\mu^2$ is associative up to the explicit cochain homotopy $\mu^3$. If $\mu^d = 0$ for all $d \ge 3$, then setting $da = (-1)^{|a|}\mu^1(a)$ and $a_2 \cdot a_1 = (-1)^{|a_1|}\mu^2(a_2, a_1)$ recovers an ordinary associative differential graded $R$-algebra.

3. **Unitality:** An $A_\infty$-algebra $A$ is **strictly unital** if there exists $e \in A^0$ with $\mu^1(e) = 0$, $\mu^2(a, e) = (-1)^{|a|}\mu^2(e, a) = a$ for all homogeneous $a \in A$, and $\mu^d(\dots, e, \dots) = 0$ for all $d \ge 3$. It is **cohomologically unital** if the associative graded $R$-algebra $(H^*(A, \mu^1), \cdot)$ has a multiplicative identity.

## Depends on

- [Cochain complexes](../../../../../../CategoryTheory/homological-algebra/complexes-and-homology/cochain-complex.md)
- [Tensor product of homological complexes](../../../../../../CategoryTheory/homological-algebra/complexes-and-homology/bicomplexes-total-complexes-and-tensor-products/tensor-product-chain-complexes.md)
- [Stasheff associahedra](stasheff-associahedra.md)

## Proof depends on

- [Cochain complexes](../../../../../../CategoryTheory/homological-algebra/complexes-and-homology/cochain-complex.md)
- [Tensor product of homological complexes](../../../../../../CategoryTheory/homological-algebra/complexes-and-homology/bicomplexes-total-complexes-and-tensor-products/tensor-product-chain-complexes.md)
- [Stasheff associahedra](stasheff-associahedra.md)

## Sources

- J. D. Stasheff, *Homotopy associativity of H-spaces. II*, Trans. Amer. Math. Soc. 108 (1963), 293–312, §2, [doi:10.2307/1993609](https://doi.org/10.2307/1993609).
- B. Keller, *Introduction to $A$-infinity algebras and modules*, Homology Homotopy Appl. 3 (2001), 1–35, §3.1, [doi:10.4310/hha.2001.v3.n1.a1](https://doi.org/10.4310/hha.2001.v3.n1.a1).
- P. Seidel, *Fukaya Categories and Picard–Lefschetz Theory*, European Mathematical Society, 2008, §1a and §2a, [doi:10.4171/063](https://doi.org/10.4171/063).
