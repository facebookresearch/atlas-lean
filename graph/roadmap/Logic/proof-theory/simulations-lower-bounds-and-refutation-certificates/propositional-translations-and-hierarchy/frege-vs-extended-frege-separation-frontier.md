# Superpolynomial TC^0-Frege, AC^0[p]-Frege, and Extended Frege lower-bound frontier

Open frontier: proving superpolynomial proof-size lower bounds for $\mathrm{AC}^0[p]$-Frege, $\mathrm{TC}^0$-Frege, or Extended Frege, and deciding whether Frege p-simulates Extended Frege.

This frontier umbrella collects the major open lower-bound and separation problems at the top of the classical propositional proof-complexity hierarchy (complementing existing pages on feasible-interpolation barriers and unrestricted Frege lower bounds):

1. **Lower bounds for $\mathrm{AC}^0[p]$-Frege, $\mathrm{TC}^0$-Frege, and $EF$:** Prove a superpolynomial proof-size lower bound for an explicit family of tautologies in $\mathrm{AC}^0[p]$-Frege (for prime $p$), $\mathrm{TC}^0$-Frege, or Extended Frege (for unrestricted Frege, see [Superpolynomial lower bounds for Frege proofs](../../superpolynomial-lower-bounds-for-frege-proofs.md)). Beame and Pitassi (1998, Sections 3.5–3.6) and Krajíček (2019) pose superpolynomial lower bounds for these systems as open.
2. **Frege versus Extended Frege ($\mathcal{F} \stackrel{?}{<_p} EF$):** Buss (1987, Section 2) poses as open whether Frege p-simulates Extended Frege; Krajíček and Pudlák (1989) characterize p-simulation of $EF$ by $\mathcal{F}$ via polynomial-size $\mathcal{F}$-proofs of propositional reflection tautologies for $EF$.

## Expansion

Replace this umbrella with focused settled nodes as they are added:

1. A dedicated node proving the Krajíček–Pudlák (1989) reflection-principle equivalence between $\mathcal{F}$ p-simulating $EF$ and polynomial-size $\mathcal{F}$-proofs of $\mathrm{RFN}(EF)_n$, together with the $VNC^1$ sufficiency criterion (Cook–Nguyen 2010).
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

- S. R. Buss, "Polynomial size proofs of the propositional pigeonhole principle", *Journal of Symbolic Logic* 52(4):916–927, 1987, [doi:10.2307/2273826](https://doi.org/10.2307/2273826) (Section 2: open question whether Frege p-simulates Extended Frege).
- P. Beame and T. Pitassi, "Propositional proof complexity: past, present, and future", *Bulletin of the EATCS* 65:66–89, 1998, author's copy [http://www.math.ucsd.edu/~sbuss/CourseWeb/Math268_2014W/BeamePitassi_pastpresentfuture.pdf](http://www.math.ucsd.edu/~sbuss/CourseWeb/Math268_2014W/BeamePitassi_pastpresentfuture.pdf) (Sections 3.5–3.6: open lower bounds for $\mathrm{AC}^0[p]$-Frege, $\mathrm{TC}^0$-Frege, and Frege).
- J. Krajíček and P. Pudlák, "Propositional proof systems, the consistency of first order theories and the complexity of computations", *Journal of Symbolic Logic* 54(3):1063–1079, 1989, [doi:10.2307/2274765](https://doi.org/10.2307/2274765) (reflection-principle characterization of Frege p-simulating $EF$).
- M. Alekhnovich, E. Ben-Sasson, A. A. Razborov, and A. Wigderson, "Pseudorandom generators in propositional proof complexity", *SIAM Journal on Computing* 34(1):67–88, 2004, [doi:10.1137/S0097539701389944](https://doi.org/10.1137/S0097539701389944) (candidate hard tautologies for strong proof systems).
- S. Cook and P. Nguyen, *Logical Foundations of Proof Complexity*, Cambridge University Press, 2010, [doi:10.1017/CBO9780511676277](https://doi.org/10.1017/CBO9780511676277) (reflection principles and open lower bounds for Frege and $EF$).
- J. Krajíček, *Proof Complexity*, Cambridge University Press, 2019, [doi:10.1017/9781108242066](https://doi.org/10.1017/9781108242066) (open lower bounds for $\mathrm{AC}^0[p]$-Frege, $\mathrm{TC}^0$-Frege, Frege, and $EF$).
