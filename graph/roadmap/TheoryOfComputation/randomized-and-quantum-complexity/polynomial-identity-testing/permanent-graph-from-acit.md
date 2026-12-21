# Graph of 0-1 permanent from arithmetic circuits and ACIT

Define the *graph of 0-1 Permanent* to be the language

$$
\{(M, v) \mid M \text{ is a square 0-1 matrix and } v = \mathrm{Perm}(M)\},
$$

with $v$ encoded in binary. Suppose the permanent $\mathrm{Perm}$ of integer matrices is computable by polynomial-size arithmetic circuits over $\mathbb{Q}$ with divisions. If $\mathrm{ACIT}$ over $\mathbb{Z}$ belongs to $\mathsf{NP}$ (respectively, $\mathsf{NSUBEXP}$), then the graph of 0-1 Permanent belongs to $\mathsf{NP}$ (respectively, $\mathsf{NSUBEXP}$).

## Depends on

- [Polynomial identity testing problems (ACIT, AFIT, SDIT, and hitting sets)](polynomial-identity-testing-problems.md)
- [Subexponential time classes and infinitely-often classes](subexponential-and-infinitely-often-classes.md)
- [The complexity class NP](../../complexity-classes/the-classes-p-np-and-conp/np.md)
- [Permanent of a square matrix](../../../LinearAlgebra/determinants-and-matrix-identities/matrix-permanents/the-unsigned-permutation-sum.md): for the permanent of integer matrices in the hypothesis
- [Permanent of an encoded 0-1 matrix](../../counting-complexity/complexity-of-the-permanent/perm-fun.md): for the restricted graph of 0-1 Permanent in the conclusion

## Proof depends on

- [Division-free scaled arithmetic circuits for the permanent](division-free-scaled-permanent-circuits.md): gives polynomial-size division-free integer circuits $(C_1, C_2)$ with $C_2$ computing a nonzero constant $c$ and $C_1 \equiv c\,\mathrm{Perm}$
- [Testing permanent circuits reduces many-one to ACIT](permanent-circuit-testing-reduces-to-acit.md): adapted to the scaled identities $C^1(x) \equiv c x$ and $C^i(X) \equiv \sum_{j=1}^i x_{1,j} C^{i-1}(X_j)$ to verify $C_1 \equiv c\,\mathrm{Perm}$ by a polynomial-time many-one reduction to $\mathrm{ACIT}$ over $\mathbb{Z}$
- [NP membership pulls back along polynomial many-one reductions](../../complexity-classes/time-and-space-complexity-classes/mem-np-of-poly-many-one-red.md): gives the $\mathsf{NP}$ pullback (the analogous closure of $\mathsf{NSUBEXP}$ under polynomial-time many-one reductions follows by composing the reduction with the subexponential verifier)
- [PRIMES is in P](../../polynomial-time-problems/aks-primality-test/primes-in-p.md): verifies a guessed prime $2^{n^2} \le m \le 2^{|C_2|^2 + n^2}$ with $c \not\equiv 0 \pmod{m}$ so that $C_1(M) / c \pmod{m}$ recovers $\mathrm{Perm}(M)$ (Kabanets and Impagliazzo, footnote 1, p. 22, note that guessing Pratt primality certificates works instead)
- [Prime number theorem](../../../NumberTheory/distribution-of-primes/prime-number-theorem/prime-number-theorem/prime-number-theorem.md): guarantees that for nonzero $c$ bounded by $|C_2|^{2^{|C_2|}}$ a prime $m$ in $[2^{n^2}, 2^{|C_2|^2 + n^2}]$ with $c \not\equiv 0 \pmod{m}$ exists for sufficiently large inputs

## Sources

- V. Kabanets and R. Impagliazzo, "Derandomizing Polynomial Identity Tests Means Proving Circuit Lower Bounds", *Computational Complexity* 13(1–2) (2004), 1–46, <https://doi.org/10.1007/s00037-004-0182-6> (not read; unverified), read as the author's copy dated 12 December 2003 (<https://www2.cs.sfu.ca/~kabanets/papers/poly_derand.pdf>), whose page numbers are used: §2.1, Definition 2.4, p. 9; §3.2, Theorem 3.10 and footnote 1, pp. 21–22 (footnote 1 citing Pratt 1975 (not read; unverified)).
