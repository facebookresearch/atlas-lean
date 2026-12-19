# Superpolynomial TC^0-Frege, AC^0[p]-Frege, and Extended Frege lower-bound frontier

Open frontier: proving superpolynomial proof-size lower bounds for $\mathrm{AC}^0[p]$-Frege, $\mathrm{TC}^0$-Frege, or Extended Frege, and deciding whether Frege polynomially bounds Extended Frege in proof size.

This frontier umbrella collects the major open lower-bound and separation problems at the top of the classical propositional proof-complexity hierarchy (complementing existing pages on feasible-interpolation barriers and unrestricted Frege lower bounds):

1. **Lower bounds for $\mathrm{AC}^0[p]$-Frege, $\mathrm{TC}^0$-Frege, and $EF$:** Prove a superpolynomial proof-size lower bound for an explicit family of tautologies in $\mathrm{AC}^0[p]$-Frege (for prime $p$), $\mathrm{TC}^0$-Frege, or Extended Frege (for unrestricted Frege, see [Superpolynomial lower bounds for Frege proofs](../../superpolynomial-lower-bounds-for-frege-proofs.md)). Beame and Pitassi (1998, Sections 3.5–3.6) and Buss and Nordström (2021, Section 7.9, Open Problem 7.20, and Section 7.10, Open Problem 7.22) pose superpolynomial lower bounds for these systems as open.
2. **Frege versus Extended Frege:** Buss (1987, Section 2, p. 918) poses as open whether Frege polynomially bounds Extended Frege in proof size (whether there exists a polynomial $q$ such that every $EF$-proof of size $n$ has an $\mathcal{F}$-proof of the same conclusion of size at most $q(n)$), and Buss and Nordström (2021, Section 7.9, Open Problem 7.19) pose finding new combinatorial candidates for exponentially separating Frege from Extended Frege. (Krajíček–Pudlák 1989, Section 1, distinguish proof-size simulation from polynomial-time p-simulation; their Theorem 5.1 shows that every proof system whose soundness is provable in $S^1_2$ is p-simulated by Extended Resolution $ER$, which is p-equivalent to $EF$.)

## Expansion

Replace this umbrella with focused settled nodes as they are added:

1. A dedicated node proving Krajíček and Pudlák's (1989, Theorem 5.1) $S^1_2$-soundness criterion for polynomial-time simulation by Extended Resolution ($ER$) and Extended Frege ($EF$).
2. A dedicated node formalizing the Alekhnovich–Ben-Sasson–Razborov–Wigderson (2004, *SIAM J. Comput.* 34(1):67–88) pseudorandom generator tautologies as candidate hard tautologies for strong proof systems.

## Depends on

- [The classical propositional p-simulation hierarchy](propositional-p-simulation-hierarchy.md)
- [Extended Frege p-simulates Frege](extended-frege-p-simulates-frege.md)
- [Reflection principle of a propositional proof system](../../extended-frege-and-bounded-arithmetic/optimal-proof-systems-and-incompleteness/reflection-principle-of-a-proof-system.md)
- [Krajíček–Pudlák: extended Frege has no feasible interpolation if RSA is secure](../../automatability-of-proof-systems/krajicek-pudlak-ef-no-feasible-interpolation.md)
- [Bonet–Pitassi–Raz: Frege and TC^0-Frege lack feasible interpolation unless Blum integers are easy to factor](../../automatability-of-proof-systems/bpr-frege-non-automatable.md)
- [Superpolynomial lower bounds for Frege proofs](../../superpolynomial-lower-bounds-for-frege-proofs.md)

## Proof depends on

- [The classical propositional p-simulation hierarchy](propositional-p-simulation-hierarchy.md)

## Sources

- S. R. Buss, "Polynomial size proofs of the propositional pigeonhole principle", *Journal of Symbolic Logic* 52(4):916–927, 1987, [doi:10.2307/2273826](https://doi.org/10.2307/2273826), author's copy [https://mathweb.ucsd.edu/~sbuss/ResearchWeb/php_PolyFrege/FregePHP_OCR.pdf](https://mathweb.ucsd.edu/~sbuss/ResearchWeb/php_PolyFrege/FregePHP_OCR.pdf) (Section 2, p. 918: open question whether Frege polynomially bounds Extended Frege in proof size).
- P. Beame and T. Pitassi, "Propositional proof complexity: past, present, and future", *Bulletin of the EATCS* 65:66–89, 1998, author's copy [http://www.math.ucsd.edu/~sbuss/CourseWeb/Math268_2014W/BeamePitassi_pastpresentfuture.pdf](http://www.math.ucsd.edu/~sbuss/CourseWeb/Math268_2014W/BeamePitassi_pastpresentfuture.pdf) (Sections 3.5–3.6: open lower bounds for $\mathrm{AC}^0[p]$-Frege, $\mathrm{TC}^0$-Frege, and Frege).
- J. Krajíček and P. Pudlák, "Propositional proof systems, the consistency of first order theories and the complexity of computations", *Journal of Symbolic Logic* 54(3):1063–1079, 1989, [doi:10.2307/2274765](https://doi.org/10.2307/2274765), author's copy [https://www.karlin.mff.cuni.cz/~krajicek/scan10.pdf](https://www.karlin.mff.cuni.cz/~krajicek/scan10.pdf) (Section 1, p. 1066, and Theorem 5.1, pp. 1074–1075: distinction between size simulation and polynomial-time p-simulation, and p-simulation by $ER$ from $S^1_2$-provable soundness).
- S. R. Buss and J. Nordström, "Proof complexity and SAT solving", in *Handbook of Satisfiability* (2nd ed.), IOS Press, 2021, pp. 233–350, [doi:10.3233/FAIA200990](https://doi.org/10.3233/FAIA200990), author's copy [https://mathweb.ucsd.edu/~sbuss/ResearchWeb/ProofComplexitySAT/FinalGalleys.pdf](https://mathweb.ucsd.edu/~sbuss/ResearchWeb/ProofComplexitySAT/FinalGalleys.pdf) (Section 7.9, Open Problems 7.19–7.20, and Section 7.10, Open Problem 7.22: open Frege vs. $EF$ separation and $\mathrm{LK}(\oplus)$ lower bounds).
- M. Alekhnovich, E. Ben-Sasson, A. A. Razborov, and A. Wigderson, "Pseudorandom generators in propositional proof complexity", *SIAM Journal on Computing* 34(1):67–88, 2004, [doi:10.1137/S0097539701389944](https://doi.org/10.1137/S0097539701389944) (candidate hard tautologies for strong proof systems).
