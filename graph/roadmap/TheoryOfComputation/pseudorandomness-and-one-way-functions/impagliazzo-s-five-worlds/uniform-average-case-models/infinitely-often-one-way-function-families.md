# Infinitely-often one-way function families

Let $f=(f_n)_{n\ge 1}$ be a family of functions from $m(n)$-bit strings to $\ell(n)$-bit strings, where $m$ and $\ell$ are polynomial lengths. The family is **infinitely-often one-way** if it is uniformly polynomial-time computable and has the following inversion property.

For every uniform probabilistic polynomial-time algorithm $A$, there is a negligible function $\varepsilon$ such that for infinitely many security parameters $n$,

$$
\Pr_{r,A}\!\left[A(1^n,f_n(r))\in f_n^{-1}(f_n(r))\right]<\varepsilon(n).
$$

Here $1^n$ is the unary encoding of $n$, $r$ is a uniformly random $m(n)$-bit string, and the remaining randomness is that of $A$. Any $m(n)$-bit preimage of $f_n(r)$ counts as a success; it need not equal $r$. A nonnegative bound is negligible if it is eventually smaller than the reciprocal of every positive polynomial. The infinite set of parameters may depend on $A$; security is not required at all sufficiently large parameters.

## Depends on

- [Probabilistic polynomial-time Turing machines](../../../../ComputerScience/cryptography/security-games/asymptotic-security/probabilistic-polynomial-time-turing-machines.md)
- [Negligible functions](../../../complexity-classes/time-and-space-complexity-classes/negligible.md)

## Proof depends on

None.

## Sources

- S. Hirahara and M. Nanashima, *A Sharp Characterization of Pessiland*, STOC 2026; [ECCC TR26-052, revision 1](https://eccc.weizmann.ac.il/report/2026/052/revision/1/download/), §3.1, Definition 3.1, for the security-parameter formulation.
- S. Hirahara, Z. Lu and I. C. Oliveira, *One-Way Functions and pKt Complexity*, TCC 2024, [accepted version](https://wrap.warwick.ac.uk/187935/1/WRAP-One-way-functions-pKt-complexity-24.pdf), Definition 10, for the inverter-dependent set of lengths (with $m(n)=n$ there).
