# AC^0-Frege p-simulates general resolution

Constant-depth Frege ($\mathrm{AC}^0$-Frege) polynomially simulates general resolution: every resolution refutation $\pi$ of a CNF formula $F$ translates in polynomial time into a constant-depth Frege refutation of $F$ of size polynomial in $|\pi|$.

Let $F$ be an unsatisfiable CNF formula and let $\pi = (C_1, \dots, C_m)$ be a general (DAG-like) resolution refutation of $F$ with $C_m = \bot$.

**Theorem (Buss–Nordström; Müller–Tzameret; Krajíček).** There is a deterministic polynomial-time algorithm translating every resolution refutation $\pi$ of $F$ into a bounded-depth Frege refutation $\pi'$ of $F$ (identifying each clause with a depth-$0$ $\mathrm{LK}$ sequent of literals and each resolution step with a depth-$0$ cut, so $\pi'$ has constant formula depth) of size polynomial in $|\pi|$. Hence $\mathrm{AC}^0$-Frege p-simulates general resolution.

## Depends on

- [Bounded-depth Frege proofs](../../bounded-depth-frege-and-resk/bounded-depth-frege-systems/bounded-depth-frege-proofs.md)
- [Resolution refutation](../../../../propositional-logic/resolution-size-and-width/is-resolution-refutation.md)
- [Polynomial-time translation of proofs](../../../../propositional-logic/propositional-proof-complexity/polynomial-time-translation-of-proofs.md)

## Proof depends on

- [Bounded-depth Frege proofs](../../bounded-depth-frege-and-resk/bounded-depth-frege-systems/bounded-depth-frege-proofs.md)
- [Resolution refutation](../../../../propositional-logic/resolution-size-and-width/is-resolution-refutation.md)

## Sources

- S. R. Buss and J. Nordström, "Proof complexity and SAT solving", in *Handbook of Satisfiability* (2nd ed.), IOS Press, 2021, pp. 233–350, [doi:10.3233/FAIA200990](https://doi.org/10.3233/FAIA200990), author's copy [https://mathweb.ucsd.edu/~sbuss/ResearchWeb/ProofComplexitySAT/FinalGalleys.pdf](https://mathweb.ucsd.edu/~sbuss/ResearchWeb/ProofComplexitySAT/FinalGalleys.pdf) (Section 7.10: resolution identified with depth-$0$ $\mathrm{LK}$ and polynomially simulated by $d\text{-}\mathrm{LK}$ for all $d \ge 0$).
- S. Müller and I. Tzameret, "Short propositional refutations for dense random 3CNF formulas", *Annals of Pure and Applied Logic* 165(12):1864–1918, 2014, [doi:10.1016/j.apal.2014.08.001](https://doi.org/10.1016/j.apal.2014.08.001), author's copy [https://pure.royalholloway.ac.uk/ws/files/23615316/3CNF_EF.pdf](https://pure.royalholloway.ac.uk/ws/files/23615316/3CNF_EF.pdf) (Section 1.1: resolution as depth-$1$ Frege inside bounded-depth Frege).
- J. Krajíček, *Proof Complexity*, Encyclopedia of Mathematics and Its Applications 170, Cambridge University Press, 2019, [doi:10.1017/9781108242066](https://doi.org/10.1017/9781108242066) (constant-depth Frege simulation of resolution).
