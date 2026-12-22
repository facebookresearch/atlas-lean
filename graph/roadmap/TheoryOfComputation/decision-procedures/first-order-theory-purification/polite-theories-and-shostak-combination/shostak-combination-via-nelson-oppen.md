# Reduction of Shostak theory combination to Nelson–Oppen

Every Shostak theory without trivial $1$-element models is stably infinite, disjoint convex theories with computable canonizers admit a computable combined canonizer (Krstić–Conchon), and Barrett–Dill–Stump Algorithm S2 combines a Shostak theory with a disjoint convex theory equipped with a satisfiability procedure $\mathrm{Sat}_2$, provided neither admits trivial $1$-element models.

Let $T_1$ be a Shostak theory over signature $\Sigma_1$ (with canonizer $\mathrm{canon}$ and solver $\mathrm{solve}$).

**Theorem (Barrett–Dill–Stump; Krstić–Conchon).**

1. *Stable infiniteness (Barrett–Dill–Stump 2002, Theorem 4):* Because a Shostak theory $T_1$ is convex, if $T_1$ admits no trivial $1$-element model then $T_1$ is stably infinite.
2. *Combination of canonizers (Krstić–Conchon 2005, Section 2 and Theorem 2):* If $T_1$ and $T_2$ are signature-disjoint convex theories equipped with **computable** canonizers $\sigma_1$ and $\sigma_2$ satisfying the five Krstić–Conchon structural canonizer axioms (`can-1`–`can-5`), then $T_1 \cup T_2$ admits a computable combined canonizer $\sigma_1 * \sigma_2$.
3. *Generalization via Nelson–Oppen (Barrett–Dill–Stump 2002, Theorem 5):* If $T_1$ is a Shostak theory with signature $\Sigma_1$ and $T_2$ is a convex theory with signature $\Sigma_2$ disjoint from $\Sigma_1$ and satisfiability procedure $\mathrm{Sat}_2$, and neither $T_1$ nor $T_2$ admits trivial $1$-element models, then Algorithm S2 (combining $1$-solved-form updates for $T_1$ with Nelson–Oppen arrangement consistency checks via $\mathrm{Sat}_2$ in $T_2$) is a terminating, sound, and complete decision procedure for finite sets of $(\Sigma_1 \cup \Sigma_2)$-literals in $T_1 \cup T_2$.

## Depends on

- [Shostak theories: canonizers and algebraic solvers](shostak-canonizer-and-algebraic-solver.md)
- [Deterministic Nelson–Oppen combination for convex theories](../../satisfiability-modulo-theories/nelson-oppen-for-convex-theories.md)

## Proof depends on

- [Deterministic Nelson–Oppen combination for convex theories](../../satisfiability-modulo-theories/nelson-oppen-for-convex-theories.md)
- [Convex theories without trivial models are stably infinite](../../satisfiability-modulo-theories/convex-theories-are-stably-infinite.md)

## Sources

- C. W. Barrett, D. L. Dill, and A. Stump, "A generalization of Shostak's method for combining decision procedures", in *FroCoS 2002*, LNCS 2309, Springer, 2002, pp. 132–146, [doi:10.1007/3-540-45988-X_11](https://doi.org/10.1007/3-540-45988-X_11), author's copy [https://theory.stanford.edu/~barrett/pubs/BDS02-FROCOS02.pdf](https://theory.stanford.edu/~barrett/pubs/BDS02-FROCOS02.pdf) (Theorems 4 and 5: stable infiniteness of non-trivial convex theories and correctness of Algorithm S2 combining $T_1$ and $T_2$ with $\mathrm{Sat}_2$).
- S. Krstić and S. Conchon, "Canonization for disjoint unions of theories", *Information and Computation* 199(1–2):87–106, 2005, [doi:10.1016/j.ic.2004.11.001](https://doi.org/10.1016/j.ic.2004.11.001), author's copy [https://programatica.cs.pdx.edu/P/canonization.pdf](https://programatica.cs.pdx.edu/P/canonization.pdf) (Section 2 and Theorem 2: structural canonizer axioms vs. computability, and combined canonizers for disjoint unions of convex theories).
