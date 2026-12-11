# Frege p-simulates AC^0-Frege and TC^0-Frege

Unrestricted Frege polynomially simulates both $\mathrm{AC}^0$-Frege (bounded-depth Frege) and $\mathrm{TC}^0$-Frege (constant-depth threshold logic).

Let $\mathcal{F}$ denote a standard (unrestricted-depth) Frege proof system over a complete finite binary connective basis, let $\mathrm{AC}^0$-Frege denote bounded-depth Frege over $\{\neg, \bigvee, \bigwedge\}$, and let $\mathrm{TC}^0$-Frege denote constant-depth threshold logic.

**Theorem (Beame–Pitassi; Müller–Tzameret; Cook–Nguyen).** Unrestricted Frege polynomially simulates both $\mathrm{AC}^0$-Frege and $\mathrm{TC}^0$-Frege.

For the exponential lower bound on bounded-depth Frege refutations of $\mathrm{PHP}^{n+1}_n$ alongside polynomial-size Frege proofs, see [Polynomial-size Frege proofs of the pigeonhole principle](../../extended-frege-and-bounded-arithmetic/extended-and-substitution-frege/polynomial-size-frege-proofs-of-the-pigeonhole-principle.md) and [PHP switching lemma and k-evaluations for bounded-depth Frege](php-switching-lemma-and-k-evaluations.md).

## Depends on

- [Frege proof systems](../../extended-frege-and-bounded-arithmetic/extended-and-substitution-frege/frege-system.md)
- [Bounded-depth Frege proofs](../../bounded-depth-frege-and-resk/bounded-depth-frege-systems/bounded-depth-frege-proofs.md)
- [TC^0-Frege (threshold logic)](../../bounded-depth-frege-and-resk/bounded-depth-frege-systems/tc0-frege-systems.md)

## Proof depends on

- [Frege proof systems](../../extended-frege-and-bounded-arithmetic/extended-and-substitution-frege/frege-system.md)
- [TC^0-Frege (threshold logic)](../../bounded-depth-frege-and-resk/bounded-depth-frege-systems/tc0-frege-systems.md)

## Sources

- P. Beame and T. Pitassi, "Propositional proof complexity: past, present, and future", *Bulletin of the EATCS* 65:66–89, 1998, author's copy [http://www.math.ucsd.edu/~sbuss/CourseWeb/Math268_2014W/BeamePitassi_pastpresentfuture.pdf](http://www.math.ucsd.edu/~sbuss/CourseWeb/Math268_2014W/BeamePitassi_pastpresentfuture.pdf) (Sections 2.3 and 3.6: $\mathrm{AC}^0$-Frege and $\mathrm{TC}^0$-Frege as restricted fragments of Frege).
- S. Müller and I. Tzameret, "Short propositional refutations for dense random 3CNF formulas", *Annals of Pure and Applied Logic* 165(12):1864–1918, 2014, [doi:10.1016/j.apal.2014.08.001](https://doi.org/10.1016/j.apal.2014.08.001), author's copy [https://pure.royalholloway.ac.uk/ws/files/23615316/3CNF_EF.pdf](https://pure.royalholloway.ac.uk/ws/files/23615316/3CNF_EF.pdf) (Section 1.1: Frege p-simulates $\mathrm{TC}^0$-Frege and bounded-depth Frege).
- S. Cook and P. Nguyen, *Logical Foundations of Proof Complexity*, Cambridge University Press, 2010, [doi:10.1017/CBO9780511676277](https://doi.org/10.1017/CBO9780511676277) (Chapter X: propositional proof systems corresponding to $\mathrm{AC}^0$, $\mathrm{TC}^0$, and $\mathrm{NC}^1$).
