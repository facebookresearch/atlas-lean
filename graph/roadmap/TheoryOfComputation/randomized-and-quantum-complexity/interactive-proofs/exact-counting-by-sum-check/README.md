# Interactive proofs for exact model counts

- [Arithmetization of a 3-CNF formula](arithmetize-three-cnf.md)
- [The Boolean sum of a 3-CNF polynomial counts its models](boolean-sum-counts-models.md)
- [An interactive proof for the exact number of 3-CNF models](exact-three-cnf-count-in-ip.md)

## Exact counting for arbitrary Boolean formulas

The decision version of $\#\mathrm{SAT}$ is in
[$\mathsf{IP}$](../../../complexity-classes/time-and-space-complexity-classes/ip.md),
for arbitrary Boolean formulas and hence for CNF of unrestricted clause
width. Here the instance is $\langle 1^n,\varphi,k\rangle$: the unary header
declares $n$ variables, $\varphi$ is a formula over those variables, and the
binary natural number $k$ is the claimed number of satisfying assignments
in $\{0,1\}^n$. Unused declared variables still contribute choices.
Thaler's §4.2 gives the Boolean-formula counting protocol; it does not fix
the particular CNF normalization and prime interval below.

## The 3-CNF case

For $m$ clauses of width at most three, the polynomial in the Arora–Barak
construction has total degree at most $3m$. Their January 2007 draft,
Theorem 8.18, describes a prover-supplied prime $2^n<p\le 2^{2n}$ and a
primality test. This lower bound prevents wraparound of a valid integer
count. It is not a uniform soundness bound. Their recursive presentation
checks the last variable at both Boolean values; the
[general sum-check protocol](../the-sum-check-protocol.md) instead uses a
random-point check in its last round.

## Arbitrary CNF: verifier obligations

The following is a proposed verifier for the unrestricted-CNF membership
statement above. Its parameters are not those of Theorem 8.18:

1. For $n$ variables and $m$ clauses, reject $k>2^n$. With
   $Q=\max(2^n,3nm)$, ask for a prime $Q<q\le 2Q$ and check both its range
   and its primality. The prime-existence and computational ingredients are
   [Bertrand's postulate](../../../../NumberTheory/distribution-of-primes/prime-gaps-short-intervals/bertrand-postulate.md)
   and [polynomial-time primality testing](../../../polynomial-time-problems/aks-primality-test/primes-in-p.md).
2. Remove repeated literals within each clause and delete clauses containing
   a variable and its negation. The required normalization lemma must keep
   the assignments over the original $n$ variables, not just those still
   occurring, and must not increase the number of clauses.
3. With $\widehat{x}=x$ and $\widehat{\neg x}=1-x$, assign each remaining
   clause $C$ the factor $1-\prod_{\ell\in C}(1-\hat\ell)$ and let $g$ be
   the product of the factors. Establish that the individual degree is at
   most $m$ after normalization and that the Boolean sum in $\mathbb F_q$
   represents the exact count because $q>2^n$.
4. Instantiate [sum-check](../the-sum-check-protocol.md) on $g$. The target
   bounds for this choice of $q$ are perfect completeness and soundness error
   at most $nm/q<1/3$, with a polynomial-time verifier and a prime of
   polynomial bit length. These are obligations for the arbitrary-width
   protocol, not a new bound for the 3-CNF protocol above.

For the surrounding counting problem, see [the counting class $\#P$](../../../complexity-classes/time-and-space-complexity-classes/sharp-p.md).

## Sources

- J. Thaler, [*Proofs, Arguments, and Zero-Knowledge*](https://people.cs.georgetown.edu/jthaler/ProofsArgsAndZK.pdf), author's July 18, 2023 edition, §4.2, “First Application of Sum-Check: #SAT ∈ IP,” especially equation (4.8) and footnote 46 for the integer count.
- S. Arora and B. Barak, [*Computational Complexity: A Modern Approach*, January 2007 web draft](https://theory.cs.princeton.edu/complexity/book.pdf), §§8.5.1–8.5.2. The [published book](https://doi.org/10.1017/CBO9780511804090.011) is Cambridge University Press, 2009, Chapter 8.
- C. Lund, L. Fortnow, H. Karloff and N. Nisan, [“Algebraic Methods for Interactive Proof Systems”](https://lance.fortnow.com/papers/files/ip.pdf), *Journal of the ACM* 39(4), 859–868, 1992 (background on algebraic interactive proofs).
