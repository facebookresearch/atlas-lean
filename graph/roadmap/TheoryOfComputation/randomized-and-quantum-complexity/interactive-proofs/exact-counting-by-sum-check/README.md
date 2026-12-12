# Interactive proofs for exact model counts

- [Arithmetization of a 3-CNF formula](arithmetize-three-cnf.md)
- [The Boolean sum of a 3-CNF polynomial counts its models](boolean-sum-counts-models.md)
- [An interactive proof for the exact number of 3-CNF models](exact-three-cnf-count-in-ip.md)

For a 3-CNF formula on $n$ variables with $m$ clauses, Arora and Barak use a
polynomial of total degree at most $3m$. In the proof of Theorem 8.18 in the
January 2007 draft the prover sends a prime $p$ with $2^n<p\le 2^{2n}$, and
the verifier tests primality. Because the integer count is at most $2^n$,
the field sum determines it. The recursive protocol ends by evaluating the
last univariate polynomial at both Boolean inputs. This is a different
last round from the random-point check in the [general sum-check protocol](../the-sum-check-protocol.md).

## Arbitrary CNF: proof obligations

The more general target asks for an interactive proof for pairs
$\langle\varphi,k\rangle$ in which an arbitrary CNF formula $\varphi$, not
necessarily of width three, has exactly $k$ satisfying assignments. The
following is the proposed proof for that target, not the statement or
choice of parameters of Theorem 8.18:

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

- S. Arora and B. Barak, [*Computational Complexity: A Modern Approach*, January 2007 web draft](https://theory.cs.princeton.edu/complexity/book.pdf), §§8.5.1–8.5.2. The [published book](https://doi.org/10.1017/CBO9780511804090.011) is Cambridge University Press, 2009, Chapter 8.
- C. Lund, L. Fortnow, H. Karloff and N. Nisan, [“Algebraic Methods for Interactive Proof Systems”](https://lance.fortnow.com/papers/files/ip.pdf), *Journal of the ACM* 39(4), 859–868, 1992 (background on algebraic interactive proofs).
