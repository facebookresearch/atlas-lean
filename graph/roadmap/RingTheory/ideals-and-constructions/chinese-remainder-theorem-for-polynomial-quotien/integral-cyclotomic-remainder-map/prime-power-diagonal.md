# Smith entries of the cyclotomic remainder map at a prime power

Let $p$ be a prime number and $e\ge1$ an integer. Form the matrix $A_{p^e}$ of reduction modulo the cyclotomic factors of $X^{p^e}-1$ over $\mathbb Z$, using the power bases in the source and target. The positive entries of its Smith diagonal are precisely the numbers

$$p^i\quad(0\le i\le e),\qquad\text{each occurring }\varphi(p^{e-i})\text{ times}.$$

Here $\varphi$ denotes Euler’s totient function. The list includes entries equal to $1$; those positions give trivial summands in the additive cokernel. The largest entry is $p^e$ and occurs once.

## Depends on

- [Reduction modulo all cyclotomic factors over the integers](residues.md)
- [Prime number](../../../../NumberTheory/primes-primality/prime-number.md)
- [Euler's totient function](../../../../NumberTheory/arithmetic-functions/divisor-totient-functions/euler-s-totient-function/euler-totient.md)
- [Smith normal form](../../../../LinearAlgebra/eigenvalues-and-canonical-forms/canonical-and-normal-forms-of-matrices/smith-normal-form/smith-normal-form.md)

## Proof depends on

- Mahatab–Sampath use the prime-power cyclotomic polynomial in (2.3) to obtain the block matrix in Lemma 2.5 (p. 6). The integral row and column operations on p. 7 reduce the matrix to identity blocks and a block given by $p$ times the previous Smith form.

## Expansion

Formalize the prime-power induction giving the Smith multiplicities in Mahatab–Sampath, Theorem 2.6 (pp. 6–7).

## Related results

- [Invariant factor decomposition of finite abelian groups](../../../../GroupTheory/abelian-groups/structure-of-finitely-generated-abelian-groups/equiv-direct-sum-invariant-factors-of-fi.md)

## Sources

- Kamalakshya Mahatab and Kannappan Sampath, [*Chinese remainder theorem for cyclotomic polynomials in $\mathbb Z[X]$*](https://doi.org/10.1016/j.jalgebra.2015.04.006), *Journal of Algebra* 435 (2015). Locators refer to [arXiv:1401.7696v3](https://arxiv.org/abs/1401.7696v3), the version read: §2.2, (2.3), Lemma 2.5 and Theorem 2.6 with its proof, pp. 6–7; §1, pp. 2–3, for the additive interpretation.
