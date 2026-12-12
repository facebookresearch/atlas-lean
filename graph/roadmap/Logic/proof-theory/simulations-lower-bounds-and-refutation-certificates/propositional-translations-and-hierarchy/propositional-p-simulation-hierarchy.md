# The classical propositional p-simulation hierarchy

Standard propositional proof systems form a partially ordered p-simulation hierarchy from tree-like resolution through general resolution, Cutting Planes, Polynomial Calculus, $\mathrm{AC}^0$-Frege, $\mathrm{TC}^0$-Frege, Frege, and Extended Frege.

Write $P \le_p Q$ when proof system $Q$ polynomially simulates $P$, and $P <_p Q$ when $Q$ p-simulates $P$ while $P$ does not p-simulate $Q$.

**Theorem (Beame–Pitassi; Müller–Tzameret; Krajíček; Buss–Nordström).** The following p-simulations and strict separations hold among the principal Cook–Reckhow propositional proof systems:

1. $\mathrm{Tree\text{-}Res} <_p \mathrm{Res}$.
2. $\mathrm{Res} <_p \mathrm{CP}$ and $\mathrm{Res} \le_p \mathrm{PCR}(\mathbb{F})$ for every field $\mathbb{F}$ (with $\mathrm{Res} <_p \mathrm{PCR}(\mathbb{F}_2)$).
3. Inside the Frege hierarchy:

    $$
    \mathrm{Res} <_p \mathrm{AC}^0\text{-Frege} <_p \mathrm{TC}^0\text{-Frege} \le_p \mathrm{Frege} \le_p \mathrm{EF},
    $$

    together with $\mathrm{CP} \le_p \mathrm{Frege}$ and $\mathrm{AC}^0\text{-Frege} <_p \mathrm{Frege}$.

Buss (1987, Section 2) poses as open whether $\mathrm{Frege} \le_p \mathrm{EF}$ is strict, and Müller–Tzameret (2014, Section 1.1) and Buss–Nordström (2021) record that it is open whether the Frege hierarchy is proper.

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

- P. Beame and T. Pitassi, "Propositional proof complexity: past, present, and future", *Bulletin of the EATCS* 65:66–89, 1998, author's copy [http://www.math.ucsd.edu/~sbuss/CourseWeb/Math268_2014W/BeamePitassi_pastpresentfuture.pdf](http://www.math.ucsd.edu/~sbuss/CourseWeb/Math268_2014W/BeamePitassi_pastpresentfuture.pdf) (Sections 2–3: simulation chain and separations).
- S. Müller and I. Tzameret, "Short propositional refutations for dense random 3CNF formulas", *Annals of Pure and Applied Logic* 165(12):1864–1918, 2014, [doi:10.1016/j.apal.2014.08.001](https://doi.org/10.1016/j.apal.2014.08.001), author's copy [https://pure.royalholloway.ac.uk/ws/files/23615316/3CNF_EF.pdf](https://pure.royalholloway.ac.uk/ws/files/23615316/3CNF_EF.pdf) (Section 1.1: Frege hierarchy, strict separation of $\mathrm{TC}^0$-Frege from resolution and bounded-depth Frege, and open properness above $\mathrm{TC}^0$-Frege).
- J. Krajíček, *Proof Complexity*, Cambridge University Press, 2019, [doi:10.1017/9781108242066](https://doi.org/10.1017/9781108242066) (comparative hierarchy of propositional proof systems).
- S. R. Buss and J. Nordström, "Proof complexity and SAT solving", in *Handbook of Satisfiability* (2nd ed.), IOS Press, 2021, pp. 233–350, [doi:10.3233/FAIA200990](https://doi.org/10.3233/FAIA200990) (overview of the propositional p-simulation hierarchy).
- S. R. Buss, "Polynomial size proofs of the propositional pigeonhole principle", *Journal of Symbolic Logic* 52(4):916–927, 1987, [doi:10.2307/2273826](https://doi.org/10.2307/2273826) (Section 2: open question whether Frege p-simulates Extended Frege).
