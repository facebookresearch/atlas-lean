# Collision-Resistant Hash Functions from One-Way Permutations

Does the existence of one-way permutations imply the existence of collision-resistant hash function families? Simon's oracle separation rules out every fully black-box construction, so a positive answer must use the permutation's code or the adversary in a non-black-box way.

A one-way permutation family is a sequence of bijections $f_n : \{0,1\}^n \to \{0,1\}^n$, computable in time polynomial in $n$, such that for every probabilistic polynomial-time algorithm $A$ the probability $\Pr_{x}[A(1^n, f_n(x)) = x]$, over uniform $x \in \{0,1\}^n$ and the coins of $A$, is negligible in $n$. A collision-resistant hash function family consists of length functions $\ell, \ell' : \mathbb{N} \to \mathbb{N}$, computable from $1^n$ in time polynomial in $n$, with $\ell'(n) < \ell(n) \le p(n)$ for some polynomial $p$, a probabilistic polynomial-time key generator $\mathrm{Gen}$, and a deterministic polynomial-time evaluation map $(\sigma, x) \mapsto h_\sigma(x)$ with $h_\sigma : \{0,1\}^{\ell(n)} \to \{0,1\}^{\ell'(n)}$ for keys $\sigma$ output by $\mathrm{Gen}(1^n)$, such that for every probabilistic polynomial-time $A$

$$\Pr\bigl[\sigma \leftarrow \mathrm{Gen}(1^n);\ (x, x') \leftarrow A(1^n, \sigma) :\ x, x' \in \{0,1\}^{\ell(n)},\ x \ne x' \text{ and } h_\sigma(x) = h_\sigma(x')\bigr]$$

is negligible in $n$, a function being negligible when it is eventually below $n^{-c}$ for every constant $c$. An output pair that is not two strings of length exactly $\ell(n)$ counts as a loss for $A$. The polynomial bound on $\ell(n)$ keeps the inputs readable by polynomial-time adversaries, without which collision resistance would hold vacuously.

**Question.** If a one-way permutation family exists, does a collision-resistant hash function family exist? Adversaries are uniform probabilistic polynomial-time algorithms on both sides; the analogous question with non-uniform adversaries is the same question for polynomial-size circuit families.

## Depends on

- [One-way permutation families](../../../complexity-classes/time-and-space-complexity-classes/is-one-way-permutation.md)
- [Collision resistance](../../../../ComputerScience/cryptography/security-games/collision-resistant-and-target-collision-resista/collision-resistant.md)
- [Black-box constructions and oracle separations](../../../../ComputerScience/cryptography/public-key/hardness-assumptions/black-box-constructions-and-oracle-separations.md)

## Proof depends on

- [Naor–Yung: one-way permutations yield universal one-way hash functions](../inaccessible-entropy-and-universal-one-way-hashing/naor-yung-one-way-permutations-yield-uowhfs.md)
- [Compressing collision-resistant hash families are one-way](../one-way-function-transformations/collision-resistance-implies-one-wayness.md)

## What would settle it

A positive answer is a construction of a collision-resistant family from an arbitrary one-way permutation family together with a security reduction; by Simon's separation the construction or the reduction cannot be fully black-box. A negative answer is a proof, under some assumption, that one-way permutations exist while no collision-resistant family does. Constructions from specific permutations, or from stronger primitives, do not settle it.

## Status

As of 2026-12-12, the cited sources pose the question for general one-way permutations as open in the versions cited; this page does not certify its present status. Simon constructs an oracle relative to which one-way permutations exist but collision-resistant hash functions do not, which rules out fully black-box constructions in the sense of Impagliazzo and Rudich. One-way permutations do yield universal one-way hash functions (Naor and Yung), the weaker target-collision notion.

## Sources

- D. R. Simon, "Finding collisions on a one-way street: can secure hash functions be based on general assumptions?", *Advances in Cryptology, EUROCRYPT 1998*, LNCS 1403, Springer, 1998, doi:10.1007/BFb0054137.
- R. Impagliazzo and S. Rudich, "Limits on the provable consequences of one-way permutations", *Proceedings of the 21st ACM STOC*, 1989, doi:10.1145/73007.73012.
