# Babai–Fortnow–Lund theorem: $\mathrm{MIP}=\mathrm{NEXP}$

Every language in nondeterministic exponential time has a two-prover interactive proof system with perfect completeness and soundness at most $1/3$. Conversely, every language with a classical multi-prover interactive proof is in nondeterministic exponential time. Therefore

$$
\mathrm{MIP}=\mathrm{NEXP}.
$$

For the forward inclusion, reduce a language in $\mathrm{NEXP}$ to Oracle 3-SAT, use the robust interactive oracle protocol for that problem, and compile its fixed oracle into a second prover by checking one randomly selected oracle answer for consistency. Polynomial repetition reduces the consistency and oracle-protocol errors to at most $1/3$ without changing perfect completeness. The reverse inclusion guesses the exponential-size deterministic strategy tables of all provers and evaluates the verifier on every random string in nondeterministic exponential time.

## Depends on

- [$\mathrm{NEXP}$-completeness of Oracle 3-SAT](oracle-3sat-nexp-completeness.md)
- [Robust oracle protocol for Oracle 3-SAT](robust-oracle-protocol-for-oracle-3sat.md)
- [Fortnow–Rompel–Sipser oracle characterization of $\mathrm{MIP}$](mip-equals-oracle-proof-systems.md)
- [Upper bound $\mathrm{MIP}\subseteq\mathrm{NEXP}$](mip-contained-in-nexp.md)

## Proof depends on

- [$\mathrm{NEXP}$-completeness of Oracle 3-SAT](oracle-3sat-nexp-completeness.md)
- [Robust oracle protocol for Oracle 3-SAT](robust-oracle-protocol-for-oracle-3sat.md)
- [Fortnow–Rompel–Sipser oracle characterization of $\mathrm{MIP}$](mip-equals-oracle-proof-systems.md)
- [Upper bound $\mathrm{MIP}\subseteq\mathrm{NEXP}$](mip-contained-in-nexp.md)

## Sources

- L. Babai, L. Fortnow, and C. Lund, “Non-deterministic exponential time has two-prover interactive protocols”, *Computational Complexity* 1(1):3–40, 1991, Theorem 1.1 and Sections 2 and 4.5, [https://doi.org/10.1007/BF01200056](https://doi.org/10.1007/BF01200056).
