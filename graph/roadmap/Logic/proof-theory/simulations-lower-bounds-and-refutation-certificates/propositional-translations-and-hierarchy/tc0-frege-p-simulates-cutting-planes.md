# Frege p-simulates Cutting Planes and mutual p-simulation of threshold logic

Unrestricted Frege polynomially simulates Cutting Planes with binary-encoded integer coefficients (Goerdt) and Cutting Planes with limited extension $\mathrm{CPLE}^+$ (Buss–Clote, Theorem 18), while standard constant-depth threshold logic formulations mutually p-simulate one another.

Let $\mathrm{CP}$ denote the Cutting Planes proof system (with integer linear inequalities $\sum_i a_i x_i \ge b$ where coefficients $a_i, b \in \mathbb{Z}$ are encoded in binary, and rules of positive integer linear combination and division with rounding), let $\mathrm{CPLE}^+$ denote Cutting Planes extended with limited extension as in Buss and Clote (1996, Section 9), and let $\mathrm{PTK}$, $\mathrm{PTK}_0$, and $F_C$ denote the propositional threshold-logic systems of Buss–Clote (1996, Section 10) and Krajíček.

**Theorem (Goerdt; Buss–Clote).**

1. *Frege p-simulates Cutting Planes (Goerdt 1991; Buss 1999, Theorem 33):* Every Cutting Planes refutation $\pi$ of a CNF formula $F$ translates in polynomial time into an unrestricted Frege refutation of $F$ of size polynomial in $|\pi|$.
2. *Frege p-simulates $\mathrm{CPLE}^+$ (Buss–Clote 1996, Section 9, Theorem 18):* Frege systems polynomially simulate $\mathrm{CPLE}^+$.
3. *Mutual p-simulation of threshold-logic systems (Buss–Clote 1996, Section 10, Propositions 28–30):* The threshold-logic systems $F_C$, $\mathrm{PTK}$, and $\mathrm{PTK}_0$ polynomially simulate one another with polynomial size overhead and an additive constant increase $c + d(n)$ in formula depth.

## Remarks

The source's claims beyond the statement above. Beame and Pitassi (1998, Section 3.6) write: "Loosely speaking, $\mathrm{TC}^0$-Frege proofs are proofs where the underlying class of formulas are small-weight, constant-depth threshold formulas. Thus, for example, Cutting Planes proofs can be viewed as a special case of restricted $\mathrm{TC}^0$-Frege proofs."

## Depends on

- [TC^0-Frege (threshold logic)](../../bounded-depth-frege-and-resk/bounded-depth-frege-systems/tc0-frege-systems.md)
- [Frege proof systems](../../extended-frege-and-bounded-arithmetic/extended-and-substitution-frege/frege-system.md)
- [Cutting planes equals facelike stabbing planes](../../resolution-tradeoffs-lifting-and-qbf/lifting-and-branch-and-cut/cutting-planes-equal-facelike-stabbing-planes.md)
- [Cook–Reckhow propositional proof systems](../../../propositional-logic/propositional-proof-complexity/cookreckhow-propositional-proof-systems.md)
- [Polynomial-time translation of proofs](../../../propositional-logic/propositional-proof-complexity/polynomial-time-translation-of-proofs.md)

## Proof depends on

- [TC^0-Frege (threshold logic)](../../bounded-depth-frege-and-resk/bounded-depth-frege-systems/tc0-frege-systems.md)
- [Frege proof systems](../../extended-frege-and-bounded-arithmetic/extended-and-substitution-frege/frege-system.md)

## Sources

- A. Goerdt, "Cutting plane versus Frege proof systems", in *CSL 1990*, LNCS 533, Springer, 1991, pp. 174–194, [doi:10.1007/3-540-54487-9_59](https://doi.org/10.1007/3-540-54487-9_59) (Frege p-simulates Cutting Planes).
- S. R. Buss, "Propositional proof complexity: an introduction", in *Computational Logic*, NATO ASI Series F 165, Springer, 1999, pp. 127–178, author's copy [https://mathweb.ucsd.edu/~sbuss/ResearchWeb/marktoberdorf97/paper.pdf](https://mathweb.ucsd.edu/~sbuss/ResearchWeb/marktoberdorf97/paper.pdf) (Section 15.2, Theorem 33: Frege p-simulates Cutting Planes).
- S. R. Buss and P. Clote, "Cutting planes, connectivity, and threshold logic", *Archive for Mathematical Logic* 35(1):33–62, 1996, [doi:10.1007/BF01845704](https://doi.org/10.1007/BF01845704), author's copy [https://math.ucsd.edu/~sbuss/ResearchWeb/cuttingplanes/paper.pdf](https://math.ucsd.edu/~sbuss/ResearchWeb/cuttingplanes/paper.pdf) (Section 9, Theorem 18: Frege p-simulates $\mathrm{CPLE}^+$; Section 10, Propositions 28–30: mutual p-simulation of $F_C$, $\mathrm{PTK}$, and $\mathrm{PTK}_0$ with depth $c + d(n)$).
- P. Beame and T. Pitassi, "Propositional proof complexity: past, present, and future", *Bulletin of the EATCS* 65:66–89, 1998, author's copy [http://www.math.ucsd.edu/~sbuss/CourseWeb/Math268_2014W/BeamePitassi_pastpresentfuture.pdf](http://www.math.ucsd.edu/~sbuss/CourseWeb/Math268_2014W/BeamePitassi_pastpresentfuture.pdf) (Section 3.6: Cutting Planes viewed as a special case of restricted $\mathrm{TC}^0$-Frege).
