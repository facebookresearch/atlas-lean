# The classical propositional p-simulation hierarchy

Standard propositional proof systems form a preordered simulation hierarchy (a partial order modulo mutual simulation) from tree-like resolution through general resolution, Cutting Planes, Polynomial Calculus, $\mathrm{AC}^0$-Frege, $\mathrm{TC}^0$-Frege, Frege, and Extended Frege.

Fix a common conclusion encoding for comparing refutation and tautology systems: unsatisfiable CNF formulas $F$ (equivalently, their dual DNF tautologies $\neg F$, translated in polynomial time into each system's native format such as clauses, linear inequalities, polynomial equations, or sequents; Buss–Nordström 2021, Section 7.2.2). Write $P \le_p Q$ (*polynomial-time p-simulation*) when a polynomial-time algorithm maps every $P$-refutation of $F$ to a $Q$-refutation of $F$ (hence of polynomial size), and $P \le Q$ (*polynomial size simulation*, the convention noted in Buss–Nordström 2021, Section 7.2.2, footnote 5) when every $P$-refutation of $F$ has a $Q$-refutation of polynomially bounded size. Both $\le_p$ and $\le$ are preorders on proof systems, inducing partial orders only modulo mutual simulation; the strict part of the size preorder is $P < Q$ ($P \le Q$ and $Q \not\le P$). Below, $P <_p Q$ denotes the stronger mixed separation asserting both that $P \le_p Q$ (a polynomial-time translation from $P$ to $Q$ exists) and that $Q \not\le P$ (no polynomial proof-size simulation from $Q$ to $P$ exists, so in particular $Q \not\le_p P$).

**Theorem (Beame–Pitassi; Müller–Tzameret; Buss–Nordström).** Over the common CNF-refutation / dual-tautology encoding, the following polynomial-time simulations and strict proof-size separations hold among the principal Cook–Reckhow propositional proof systems:

1. $\mathrm{Tree\text{-}Res} <_p \mathrm{Res}$ (Buss–Nordström 2021, Section 7.3).
2. $\mathrm{Res} <_p \mathrm{CP}$ (Buss–Nordström 2021, Section 7.7.2) and $\mathrm{Res} \le_p \mathrm{PCR}(\mathbb{F})$ for every field $\mathbb{F}$, with $\mathrm{Res} <_p \mathrm{PCR}(\mathbb{F}_2)$ (Buss–Nordström 2021, Section 7.5.3).
3. Inside the Frege hierarchy:

    $$
    \mathrm{Res} <_p \mathrm{AC}^0\text{-Frege} <_p \mathrm{TC}^0\text{-Frege} \le_p \mathrm{Frege} \le_p \mathrm{EF},
    $$

    together with $\mathrm{CP} \le_p \mathrm{Frege}$ and $\mathrm{AC}^0\text{-Frege} <_p \mathrm{Frege}$ (Buss–Nordström 2021, Sections 7.9–7.10; Müller–Tzameret 2014, Section 1.1; Beame–Pitassi 1998, Sections 2.3 and 3.6).

Buss (1987, Section 2, p. 918) poses as open whether $\mathrm{Frege}$ polynomially bounds $\mathrm{EF}$ in proof size, Buss and Nordström (2021, Section 7.9, Open Problem 7.19) pose finding new combinatorial candidates for exponentially separating $\mathrm{Frege}$ from $\mathrm{EF}$, and Müller and Tzameret (2014, Section 1.1) record that properness of the hierarchy from $\mathrm{TC}^0$-Frege through $\mathrm{Frege}$ and $\mathrm{EF}$ remains open.

## Depends on

- [Tree vs DAG Resolution Exponential Separation](../../resolution-separations-and-supercritical-tradeoffs/biw-tree-vs-dag.md)
- [AC^0-Frege p-simulates general resolution](ac0-frege-p-simulates-resolution.md)
- [AC^0-Frege p-simulates k-DNF resolution Res(k) for every fixed k](bounded-depth-frege-p-simulates-res-k.md)
- [Frege p-simulates Cutting Planes and mutual p-simulation of threshold logic](tc0-frege-p-simulates-cutting-planes.md)
- [Frege p-simulates AC^0-Frege and TC^0-Frege](frege-p-simulates-ac0-frege.md)
- [Extended Frege p-simulates Frege](extended-frege-p-simulates-frege.md)
- [Separations between Cutting Planes and algebraic proof systems](pcr-and-cp-incomparability.md)

## Proof depends on

- [Tree vs DAG Resolution Exponential Separation](../../resolution-separations-and-supercritical-tradeoffs/biw-tree-vs-dag.md)
- [Polynomial-size TC^0-Frege proofs of the pigeonhole principle](tc0-frege-polynomial-proofs-of-pigeonhole.md)
- [Frege p-simulates AC^0-Frege and TC^0-Frege](frege-p-simulates-ac0-frege.md)
- [Separations between Cutting Planes and algebraic proof systems](pcr-and-cp-incomparability.md)

## Sources

- S. R. Buss and J. Nordström, "Proof complexity and SAT solving", in *Handbook of Satisfiability* (2nd ed.), IOS Press, 2021, pp. 233–350, [doi:10.3233/FAIA200990](https://doi.org/10.3233/FAIA200990), author's copy [https://mathweb.ucsd.edu/~sbuss/ResearchWeb/ProofComplexitySAT/FinalGalleys.pdf](https://mathweb.ucsd.edu/~sbuss/ResearchWeb/ProofComplexitySAT/FinalGalleys.pdf) (Section 7.2.2 and footnote 5: proof systems, CNF/DNF duality, and simulation conventions; Section 7.3: tree-like vs. DAG resolution; Section 7.5.3: resolution vs. $\mathrm{PCR}(\mathbb{F})$; Section 7.7.2: resolution vs. Cutting Planes; Sections 7.9–7.10 and Open Problem 7.19: Frege, $EF$, bounded-depth $\mathrm{LK}$, Cutting Planes, and candidates separating Frege from $EF$).
- P. Beame and T. Pitassi, "Propositional proof complexity: past, present, and future", *Bulletin of the EATCS* 65:66–89, 1998, author's copy [http://www.math.ucsd.edu/~sbuss/CourseWeb/Math268_2014W/BeamePitassi_pastpresentfuture.pdf](http://www.math.ucsd.edu/~sbuss/CourseWeb/Math268_2014W/BeamePitassi_pastpresentfuture.pdf) (Sections 2.3 and 3.6: circuit-based Frege hierarchy).
- S. Müller and I. Tzameret, "Short propositional refutations for dense random 3CNF formulas", *Annals of Pure and Applied Logic* 165(12):1864–1918, 2014, [doi:10.1016/j.apal.2014.08.001](https://doi.org/10.1016/j.apal.2014.08.001), author's copy [https://pure.royalholloway.ac.uk/ws/files/23615316/3CNF_EF.pdf](https://pure.royalholloway.ac.uk/ws/files/23615316/3CNF_EF.pdf) (Section 1.1: Frege hierarchy, strict separation of $\mathrm{TC}^0$-Frege from resolution and bounded-depth Frege, and open properness above $\mathrm{TC}^0$-Frege).
- S. R. Buss, "Polynomial size proofs of the propositional pigeonhole principle", *Journal of Symbolic Logic* 52(4):916–927, 1987, [doi:10.2307/2273826](https://doi.org/10.2307/2273826), author's copy [https://mathweb.ucsd.edu/~sbuss/ResearchWeb/php_PolyFrege/FregePHP_OCR.pdf](https://mathweb.ucsd.edu/~sbuss/ResearchWeb/php_PolyFrege/FregePHP_OCR.pdf) (Section 2, p. 918: open question whether Frege polynomially bounds Extended Frege in proof size).
