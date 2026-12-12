# Barrington's theorem: NC¹ equals polynomial-size width-5 branching programs

Bounded-width branching programs of constant width $5$ capture all of logarithmic-depth bounded fan-in Boolean circuits.

**Theorem (Barrington, 1989).** Let $f : \{0, 1\}^n \to \{0, 1\}$ be a Boolean function computed by a fan-in-2 Boolean circuit (equivalently, Boolean formula) of depth $d$ over $\{\land, \lor, \neg\}$. Then $f$ is computed by a permutation branching program of width $5$ and length at most $4^d$.

Consequently, a language belongs to non-uniform $\mathsf{NC}^1$ if and only if it is recognized by a family of polynomial-size width-$5$ branching programs (and the corresponding DLOGTIME-uniform equivalence holds by Barrington, Immerman, and Straubing, 1990).

## Depends on

- [NC^1 is contained in L](nc1-subset-logspace.md)
- [Boolean formula](../boolean-circuits/boolean-formulas-substitution-depth-and-size/boolean-formula.md)
- [Depth](../boolean-circuits/boolean-formulas-substitution-depth-and-size/depth.md)

## Proof depends on

- [Depth](../boolean-circuits/boolean-formulas-substitution-depth-and-size/depth.md)

## Expansion

Define layered branching programs of width $w$ and permutation branching programs over a finite group $G$. Prove that the alternating group $A_5$ contains two $5$-cycles $\sigma, \tau \in A_5$ whose commutator $[\sigma, \tau] = \sigma \tau \sigma^{-1} \tau^{-1}$ is also a $5$-cycle, and that all $5$-cycles are conjugate in $S_5$. Induct on formula depth $d$ to represent any depth-$d$ formula by a $5$-cycle $S_5$-program of length at most $4^d$ (negation multiplies by $\sigma^{-1}$; AND uses the commutator identity on four sub-programs). Prove the converse simulation of polynomial-size width-$5$ branching programs in $\mathsf{NC}^1$ via divide-and-conquer multiplication of $5 \times 5$ Boolean transition matrices in depth $O(\log n)$.

## Sources

- D. A. Barrington, "Bounded-width polynomial-size branching programs recognize exactly those languages in NC¹", *Journal of Computer and System Sciences* 38(1) (1989), 150–164 (conference version: *STOC 1986*, 1–5).
- D. A. Mix Barrington, N. Immerman, and H. Straubing, "On uniformity within NC¹", *Journal of Computer and System Sciences* 41(3) (1990), 274–306.
