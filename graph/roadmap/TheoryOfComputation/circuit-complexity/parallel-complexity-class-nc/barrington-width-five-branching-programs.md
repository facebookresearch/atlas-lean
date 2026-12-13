# Barrington's theorem: $\mathsf{NC}^1$ equals polynomial-size width-5 branching programs

Bounded-width branching programs of constant width $5$ capture logarithmic-depth bounded fan-in Boolean circuits.

**Theorem (Barrington, 1989).** Let $f : \{0, 1\}^n \to \{0, 1\}$ be a Boolean function computed by a fan-in-2 Boolean circuit (equivalently, Boolean formula) of depth $d$ over $\{\land, \lor, \neg\}$. Then $f$ is computed by a layered width-$5$ permutation branching program of length at most $4^d$.

Consequently, a language belongs to non-uniform $\mathsf{NC}^1$ if and only if it is recognized by a family of polynomial-size layered width-$5$ branching programs. (Note that the linked `nck.md` page defines logspace-uniform $\mathsf{NC}^k$; the DLOGTIME-uniform analogue of Barrington's theorem is proved in Barrington, Immerman, and Straubing, 1990.)

## Depends on

- [Boolean formula](../boolean-circuits/boolean-formulas-substitution-depth-and-size/boolean-formula.md)
- [Depth](../boolean-circuits/boolean-formulas-substitution-depth-and-size/depth.md)
- [Branching Program](../../complexity-classes/catalytic-space-and-tree-evaluation/space-efficient-circuit-and-tree-evaluation/branching-program.md)
- [The class NC^k](../../complexity-classes/time-and-space-complexity-classes/nck.md)

## Proof depends on

None.

## Expansion

Add planned prerequisite pages for layered width-$w$ permutation branching programs over a finite group $G$, non-uniform $\mathsf{NC}^1$, and the $A_5$ $5$-cycle commutator lemma (there exist $5$-cycles $\sigma, \tau \in A_5$ whose commutator $[\sigma, \tau] = \sigma \tau \sigma^{-1} \tau^{-1}$ is a $5$-cycle, and all $5$-cycles are conjugate in $S_5$). Induct on formula depth $d$ to represent any depth-$d$ formula by a $5$-cycle $S_5$-program of length at most $4^d$ (negation multiplies by $\sigma^{-1}$; conjunction uses the commutator identity on four sub-programs). Prove the converse simulation of polynomial-size width-$5$ branching programs in $\mathsf{NC}^1$ via divide-and-conquer multiplication of $5 \times 5$ Boolean transition matrices in depth $O(\log n)$.

## Sources

- D. A. Barrington, "Bounded-width polynomial-size branching programs recognize exactly those languages in NC¹", *Journal of Computer and System Sciences* 38(1) (1989), 150–164 (conference version: *STOC 1986*, 1–5).
- D. A. Mix Barrington, N. Immerman, and H. Straubing, "On uniformity within NC¹", *Journal of Computer and System Sciences* 41(3) (1990), 274–306.
