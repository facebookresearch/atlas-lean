# Shostak theories: canonizers and algebraic solvers

Following Barrett, Dill, and Stump, a Shostak theory is a satisfiable, convex first-order theory over a predicate-free signature equipped with a computable canonizer and a computable algebraic solver converting single equations into solved form or false.

Let $\Sigma$ be a first-order signature containing no predicate symbols other than equality $=$, and let $T$ be a satisfiable $\Sigma$-theory. A finite set of equations $S = \{x_1 = u_1, \dots, x_k = u_k\}$ is in *solved form* if each left-hand side $x_i$ is a variable occurring nowhere else in $S$.

**Definition (Barrett–Dill–Stump, Definition 2; Ruess–Shankar).** A satisfiable $\Sigma$-theory $T$ is a *Shostak theory* if the following four conditions hold:

1. $\Sigma$ contains no predicate symbols (other than equality $=$).
2. $T$ is *convex* (no conjunction of $\Sigma$-literals entails a disjunction of equalities between variables without entailing one of those equalities).
3. $T$ admits a *canonizer* $\mathrm{canon}$, a computable function from $\Sigma$-terms to $\Sigma$-terms satisfying $T \models a = b \iff \mathrm{canon}(a) \equiv \mathrm{canon}(b)$ (syntactic identity).
4. $T$ admits an *algebraic solver* $\mathrm{solve}$, a computable function mapping each $\Sigma$-equation $a = b$ to a set of formulas such that:
   - if $T \models a \ne b$, then $\mathrm{solve}(a = b) = \{\mathit{false}\}$;
   - otherwise, $\mathrm{solve}(a = b)$ returns a set $S$ of $\Sigma$-equations in solved form such that $T \models (a = b) \leftrightarrow \exists \bar{x}\, S$, where $\bar{x}$ consists of fresh variables occurring in $S$ but not in $a$ or $b$.

In Ruess–Shankar (2001/2002) and Krstić–Conchon (2005, Section 2), canonizers additionally satisfy idempotence, variable non-introduction $\mathrm{vars}(\mathrm{canon}(s)) \subseteq \mathrm{vars}(s)$, and subterm canonicity (every proper subterm of a canonical compound term is canonical). Linear rational arithmetic is a canonical example of a Shostak theory (Barrett–Dill–Stump 2002, Section 3.1).

## Depends on

- [Convex theories](../../satisfiability-modulo-theories/convex-theories.md)

## Proof depends on

- [Convex theories](../../satisfiability-modulo-theories/convex-theories.md)

## Sources

- C. W. Barrett, D. L. Dill, and A. Stump, "A generalization of Shostak's method for combining decision procedures", in *FroCoS 2002*, LNCS 2309, Springer, 2002, pp. 132–146, [doi:10.1007/3-540-45988-X_11](https://doi.org/10.1007/3-540-45988-X_11), author's copy [https://theory.stanford.edu/~barrett/pubs/BDS02-FROCOS02.pdf](https://theory.stanford.edu/~barrett/pubs/BDS02-FROCOS02.pdf) (Definition 2: Shostak theories with convexity, canonizers, and solvers; Section 3.1: linear rational arithmetic example).
- H. Ruess and N. Shankar, "Deconstructing Shostak", in *LICS 2001*, IEEE, 2001, pp. 19–28, [doi:10.1109/LICS.2001.932479](https://doi.org/10.1109/LICS.2001.932479), author's copy [https://www.csl.sri.com/papers/lics01/shostak2001.pdf](https://www.csl.sri.com/papers/lics01/shostak2001.pdf), expanded CSL Technical Report (2002) [https://www.csl.sri.com/people/shankar/shostakTR.pdf](https://www.csl.sri.com/people/shankar/shostakTR.pdf) (Section 2.3: canonizable and solvable theories).
- S. Krstić and S. Conchon, "Canonization for disjoint unions of theories", *Information and Computation* 199(1–2):87–106, 2005, [doi:10.1016/j.ic.2004.11.001](https://doi.org/10.1016/j.ic.2004.11.001), author's copy [https://programatica.cs.pdx.edu/P/canonization.pdf](https://programatica.cs.pdx.edu/P/canonization.pdf) (Section 2: canonizer axioms).
