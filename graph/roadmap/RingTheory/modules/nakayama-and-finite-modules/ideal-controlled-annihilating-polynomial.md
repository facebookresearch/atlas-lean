# Cayley–Hamilton with coefficients in powers of an ideal

Let $M$ be a finitely generated module over a commutative ring $A$ with identity, let $I$
be an ideal of $A$, and let $u:M\to M$ be $A$-linear with $u(M)\subseteq IM$.
There is a monic polynomial

$$
p(T)=T^n+a_1T^{n-1}+\cdots+a_n\in A[T]
$$

such that $a_j\in I^j$ for $1\leq j\leq n$ and $p(u)=0$ on $M$.

## Remarks

The pinned theorem [LinearMap.exists_monic_and_natDegree_eq_and_coeff_mem_pow_and_aeval_eq_zero](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/LinearAlgebra/Matrix/Charpoly/LinearMap.lean#L206 "LinearMap.exists_monic_and_natDegree_eq_and_coeff_mem_pow_and_aeval_eq_zero") also specifies the degree: $n$ can be the least number
of generators of $M$. Its coefficient bound at $T^k$ uses the natural-number exponent
$\max(n-k,0)$ and thus imposes no extra condition above degree $n$. The ring may be the zero ring.

## Sources

- The Stacks Project, revision 58aa52616ac4dd2abbe09658e4f090f126371076, [Lemma 10.16.3 (Tag 05G7)](https://stacks.math.columbia.edu/tag/05G7).
- In Mathlib the annihilation identity and ideal-power coefficient bounds are [proved here](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/LinearAlgebra/Matrix/Charpoly/LinearMap.lean#L206-L223 "LinearMap.exists_monic_and_natDegree_eq_and_coeff_mem_pow_and_aeval_eq_zero"), with the degree chosen to equal the minimum number of generators of the module.
