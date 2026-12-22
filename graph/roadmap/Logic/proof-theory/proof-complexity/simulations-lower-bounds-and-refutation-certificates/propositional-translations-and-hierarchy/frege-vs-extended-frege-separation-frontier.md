# Superpolynomial TC^0-Frege, AC^0[p]-Frege, and Extended Frege lower-bound frontier

Open frontier: proving superpolynomial proof-size lower bounds for $\mathrm{AC}^0[p]$-Frege and $\mathrm{TC}^0$-Frege, finding hard candidate tautologies for Frege and Extended Frege (or conditional exponential lower bounds for Frege), and deciding whether Frege polynomially bounds Extended Frege in proof size.

This frontier umbrella collects the major open lower-bound and separation problems at the top of the classical propositional proof-complexity hierarchy (complementing existing pages on feasible-interpolation barriers, unrestricted Frege lower bounds, and the $S^1_2$/Extended Frege correspondence):

1. **Lower bounds for $\mathrm{AC}^0[p]$-Frege and $\mathrm{TC}^0$-Frege, and candidate hard tautologies for Frege / $EF$:** Beame and Pitassi (1998, Sections 3.5–3.6 and Section 4, Open Problems, author's copy pp. 16–17) pose superpolynomial proof-size lower bounds for $\mathrm{AC}^0[p]$-Frege (for prime $p$) and finding hard candidate tautologies for $\mathrm{TC}^0$-Frege, Frege, and Extended Frege as open (for unrestricted Frege lower bounds, see [Superpolynomial lower bounds for Frege proofs](../../superpolynomial-lower-bounds-for-frege-proofs.md)). Buss and Nordström (2021) pose giving a **conditional** exponential lower bound for **Frege** proofs under an assumption weaker than $\mathrm{NP} \ne \mathrm{coNP}$ (Section 7.9, Open Problem 7.20) and proving superpolynomial or exponential lower bounds for bounded-depth $\mathrm{LK}(\oplus)$ ($\mathrm{AC}^0[2]$-Frege; Section 7.10, Open Problem 7.22).
2. **Frege versus Extended Frege:** Buss (1987, Section 2, p. 918) poses as open whether Frege polynomially bounds Extended Frege in proof size (whether there exists a polynomial $q$ such that every $EF$-proof of size $n$ has an $\mathcal{F}$-proof of the same conclusion of size at most $q(n)$), and Buss and Nordström (2021, Section 7.9, Open Problem 7.19) pose finding new combinatorial candidates for exponentially separating Frege from Extended Frege. (Krajíček–Pudlák 1989, Section 1, p. 1066, distinguish proof-size simulation from polynomial-time p-simulation; for their Theorem 5.1 criterion that $EF$ / $ER$ p-simulates every proof system whose soundness is provable in $S^1_2$, see [Extended Frege is the proof system of S^1_2](../../extended-frege-and-bounded-arithmetic/bounded-arithmetic-correspondences/extended-frege-corresponds-to-s21.md) and [Extended resolution and extended Frege are p-equivalent](../../extended-frege-and-bounded-arithmetic/extended-and-substitution-frege/extended-resolution-p-equivalent-to-extended-frege.md).)

## Expansion

Replace this umbrella with focused settled nodes as they are added:

1. A dedicated node formalizing the Alekhnovich–Ben-Sasson–Razborov–Wigderson (2004, Sections 1–2) combinatorial pseudorandom generator tautologies as candidate hard tautologies for propositional proof systems.
2. Focused open-problem nodes separating $\mathrm{AC}^0[p]$-Frege lower bounds (Beame–Pitassi, Section 4; Buss–Nordström, Open Problem 7.22), $\mathrm{TC}^0$-Frege lower bounds (Beame–Pitassi, Sections 3.6 and 4), and conditional exponential lower bounds for Frege (Buss–Nordström, Open Problem 7.20).

## Depends on

- [The classical propositional p-simulation hierarchy](propositional-p-simulation-hierarchy.md)
- [Extended Frege p-simulates Frege](extended-frege-p-simulates-frege.md)
- [Extended Frege is the proof system of S^1_2](../../extended-frege-and-bounded-arithmetic/bounded-arithmetic-correspondences/extended-frege-corresponds-to-s21.md)
- [Extended resolution and extended Frege are p-equivalent](../../extended-frege-and-bounded-arithmetic/extended-and-substitution-frege/extended-resolution-p-equivalent-to-extended-frege.md)
- [Reflection principle of a propositional proof system](../../extended-frege-and-bounded-arithmetic/optimal-proof-systems-and-incompleteness/reflection-principle-of-a-proof-system.md)
- [Krajíček–Pudlák: extended Frege has no feasible interpolation if RSA is secure](../../automatability-of-proof-systems/krajicek-pudlak-ef-no-feasible-interpolation.md)
- [Bonet–Pitassi–Raz: Frege and TC^0-Frege lack feasible interpolation unless Blum integers are easy to factor](../../automatability-of-proof-systems/bpr-frege-non-automatable.md)
- [Superpolynomial lower bounds for Frege proofs](../../superpolynomial-lower-bounds-for-frege-proofs.md)

## Proof depends on

- [The classical propositional p-simulation hierarchy](propositional-p-simulation-hierarchy.md)

## Sources

- S. R. Buss, "Polynomial size proofs of the propositional pigeonhole principle", *Journal of Symbolic Logic* 52(4):916–927, 1987, [doi:10.2307/2273826](https://doi.org/10.2307/2273826), author's copy [https://mathweb.ucsd.edu/~sbuss/ResearchWeb/php_PolyFrege/FregePHP_OCR.pdf](https://mathweb.ucsd.edu/~sbuss/ResearchWeb/php_PolyFrege/FregePHP_OCR.pdf) (Section 2, p. 918: open question whether Frege polynomially bounds Extended Frege in proof size).
- P. Beame and T. Pitassi, "Propositional proof complexity: past, present, and future", *Bulletin of the EATCS* 65:66–89, 1998, author's copy [http://www.math.ucsd.edu/~sbuss/CourseWeb/Math268_2014W/BeamePitassi_pastpresentfuture.pdf](http://www.math.ucsd.edu/~sbuss/CourseWeb/Math268_2014W/BeamePitassi_pastpresentfuture.pdf) (Sections 3.5–3.6 and Section 4, Open Problems, author's copy pp. 16–17: open superpolynomial lower bounds for $\mathrm{AC}^0[p]$-Frege and hard candidate tautologies for $\mathrm{TC}^0$-Frege, Frege, and Extended Frege).
- J. Krajíček and P. Pudlák, "Propositional proof systems, the consistency of first order theories and the complexity of computations", *Journal of Symbolic Logic* 54(3):1063–1079, 1989, [doi:10.2307/2274765](https://doi.org/10.2307/2274765), author's copy [https://www.karlin.mff.cuni.cz/~krajicek/scan10.pdf](https://www.karlin.mff.cuni.cz/~krajicek/scan10.pdf) (Section 1, p. 1066, and Theorem 5.1, pp. 1074–1075: distinction between size simulation and polynomial-time p-simulation, and p-simulation by $ER$ from $S^1_2$-provable soundness).
- S. R. Buss and J. Nordström, "Proof complexity and SAT solving", in *Handbook of Satisfiability* (2nd ed.), IOS Press, 2021, pp. 233–350, [doi:10.3233/FAIA200990](https://doi.org/10.3233/FAIA200990), author's copy [https://mathweb.ucsd.edu/~sbuss/ResearchWeb/ProofComplexitySAT/FinalGalleys.pdf](https://mathweb.ucsd.edu/~sbuss/ResearchWeb/ProofComplexitySAT/FinalGalleys.pdf) (Section 7.9, Open Problem 7.19: combinatorial candidates separating Frege and $EF$; Section 7.9, Open Problem 7.20: conditional exponential lower bound for Frege; Section 7.10, Open Problem 7.22: superpolynomial/exponential lower bounds for bounded-depth $\mathrm{LK}(\oplus)$).
- M. Alekhnovich, E. Ben-Sasson, A. A. Razborov, and A. Wigderson, "Pseudorandom generators in propositional proof complexity", *SIAM Journal on Computing* 34(1):67–88, 2004, [doi:10.1137/S0097539701389944](https://doi.org/10.1137/S0097539701389944), author's copy [https://www.math.ias.edu/~avi/PUBLICATIONS/MYPAPERS/RAZBOROV/GENERATOR/FINAL/abrw00.pdf](https://www.math.ias.edu/~avi/PUBLICATIONS/MYPAPERS/RAZBOROV/GENERATOR/FINAL/abrw00.pdf) (Sections 1–2: combinatorial pseudorandom generator tautologies as candidate hard formulas for propositional proof systems).
