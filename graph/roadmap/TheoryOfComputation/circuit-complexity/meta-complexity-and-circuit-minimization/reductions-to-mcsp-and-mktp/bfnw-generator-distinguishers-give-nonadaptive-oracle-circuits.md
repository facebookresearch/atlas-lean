# Distinguishers for the BFNW generator give non-adaptive oracle circuits

A language $A$ is *PSPACE-robust* if $\mathrm{PSPACE}^A = \mathrm{P}^A$. For a function $f$ and $\epsilon > 0$, Babai, Fortnow, Nisan and Wigderson construct a generator $G^{\mathrm{BFNW}}_f : \{0,1\}^{n^\epsilon} \to \{0,1\}^n$ such that for every $x$ of length $n^\epsilon$, $G^{\mathrm{BFNW}}_f(x)$ is computable in space $O(n^\epsilon)$ given access to $f$ on inputs of length at most $n^\epsilon$; moreover, for a constant $c$ independent of $\epsilon$, if $f$ is PSPACE-robust then each bit of $G^{\mathrm{BFNW}}_f(x)$ is computable in time $n^{\epsilon c}$ with [oracle](../../../complexity-classes/time-and-space-complexity-classes/pwith-oracle.md) access to $f$.

**Theorem.** Let $f$ be a function, $\epsilon > 0$, $T$ a set and $p$ a polynomial. If for all large $n$

$$\Bigl|\Pr_{r \in U_n}[r \in T] - \Pr_{x \in U_{n^\epsilon}}[G^{\mathrm{BFNW}}_f(x) \in T]\Bigr| \ge \frac{1}{p(n)},$$

then there is a polynomial-size [oracle circuit](../../hardness-magnification/oracle-circuits-and-local-circuit-classes.md) family $\{C_n\}_{n \in \mathbb N}$ with oracle $T$ that computes $f$ and queries $T$ non-adaptively. Here $U_m$ is the uniform distribution on $\{0,1\}^m$.

## Remarks

The source's claims beyond the statement above. Allender et al. write: "The preceding two theorems provide the key derandomization techniques that are required to prove our completeness results. They are stated in the contrapositive of their original formulations since that is the way we will use them." (Section 4.1).

## Expansion

A good expansion defines the generator $G^{\mathrm{BFNW}}_f$ as Babai, Fortnow, Nisan and Wigderson do, proves its space and time bounds, and proves the reconstruction in the contrapositive form above, including that the oracle circuits query $T$ non-adaptively.

## Depends on

- [Oracle circuits and local circuit classes](../../hardness-magnification/oracle-circuits-and-local-circuit-classes.md)
- [Polynomial time with an oracle](../../../complexity-classes/time-and-space-complexity-classes/pwith-oracle.md)
- [PSPACE](../../../complexity-classes/time-and-space-complexity-classes/pspace.md)

## Sources

- Eric Allender, Harry Buhrman, Michal Koucký, Dieter van Melkebeek, Detlef Ronneburger, "Power from Random Strings", *SIAM Journal on Computing* 35(6), 2006, https://doi.org/10.1137/050628994; read in ECCC TR02-028 revision 1 (May 16, 2002), <https://eccc.weizmann.ac.il/report/2002/028/revision/1/>, whose numbering the locators follow: Section 4.1, the description of $G^{\mathrm{BFNW}}_f$ and Theorem 17; Section 3.1 for PSPACE-robustness.
- L. Babai, L. Fortnow, N. Nisan and A. Wigderson, "BPP has subexponential time simulations unless EXPTIME has publishable proofs", *Computational Complexity* 3(4) (1993), 307–318, https://doi.org/10.1007/BF01275486; cited by Allender et al. as [BFNW93]; not read.
- A. R. Klivans and D. van Melkebeek, "Graph nonisomorphism has subexponential size proofs unless the polynomial-time hierarchy collapses", *SIAM Journal on Computing* 31(5) (2002), 1501–1526, https://doi.org/10.1137/S0097539700389652; cited by Allender et al. as [KvM99], the STOC 1999 version; not read.
