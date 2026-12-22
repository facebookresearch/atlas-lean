# Frege p-simulates Cutting Planes and mutual p-simulation of threshold logic

Unrestricted Frege polynomially simulates Cutting Planes with binary-encoded integer coefficients (Buss, Theorem 33, crediting Goerdt) and Cutting Planes with limited extension $\mathrm{CPLE}^+$ (Buss–Clote, Theorem 18), while the constant-depth threshold-logic systems $F_C$, $\mathrm{PTK}$, and $\mathrm{PTK}'$ mutually p-simulate one another with additive depth increase.

Let $\mathrm{CP}$ denote the Cutting Planes proof system (with integer linear inequalities $\sum_i a_i x_i \ge b$ whose coefficients $a_i, b \in \mathbb{Z}$ are encoded in binary, and rules of positive integer linear combination and division with rounding), let $\mathrm{CPLE}^+$ denote Cutting Planes extended with limited extension as in Buss and Clote (1996, Section 9), and let $\mathrm{PTK}$, $\mathrm{PTK}'$, and $F_C$ denote the propositional threshold-logic systems of Buss–Clote (1996, Section 10) and Krajíček. Under Buss–Clote's formula translations (Section 10, Definitions 26–27, author's copy p. 30):

- Each $F_C$-formula $A$ translates to a $\mathrm{PTK}'$-formula $\underline{A}$ by replacing $\bigwedge_{i=1}^n A_i$, $\bigvee_{i=1}^n A_i$, implication, equivalence, and exact-count connectives $C_{n,k}$ with threshold connectives $T^n_k$ (Definition 26).
- Each $\mathrm{PTK}$-formula $A$ translates to an $F_C$-formula $\tilde{A}$ by replacing each threshold connective $T^n_k$ with a disjunction of exact-count formulas $C_{n,j}$ for $j \ge k$ (Definition 27).

**Theorem (Buss; Buss–Clote).**

1. *Frege p-simulates Cutting Planes (Buss 1999, Section 15.2, Theorem 33; Buss–Nordström 2021, Section 7.9, crediting Goerdt 1991):* Every Cutting Planes refutation $\pi$ of a CNF formula $F$ translates in polynomial time into an unrestricted Frege refutation of $F$ of size polynomial in $|\pi|$.
2. *Frege p-simulates $\mathrm{CPLE}^+$ (Buss–Clote 1996, Section 9, Theorem 18):* Frege systems polynomially simulate $\mathrm{CPLE}^+$.
3. *Mutual p-simulation of threshold-logic systems (Buss–Clote 1996, Section 10, Propositions 28–30, author's copy pp. 30–31):* For every family of proofs $\langle P_n : n \ge 1 \rangle$ of depth $d(n)$ and size $s(n)$ proving $\varphi_n$, there exists a constant $c$ (an additive depth increase $c$) such that:
   - $\mathrm{PTK}$-proofs of $\varphi_n$ translate into $F_C$-proofs of the translated formulas $\tilde{\varphi}_n$ of depth $d(n) + c$ and size $s(n)^c$ (Proposition 28);
   - $\mathrm{PTK}'$-proofs of $\varphi_n$ translate into $\mathrm{PTK}$-proofs of $\varphi_n$ of depth $d(n) + c$ and size $s(n)^c$ (Proposition 29); and
   - $F_C$-proofs of $\varphi_n$ translate into $\mathrm{PTK}'$-proofs of the translated formulas $\underline{\varphi}_n$ of depth $d(n) + c$ and size $c \cdot s(n)$ (Proposition 30).

## Remarks

The source's claims beyond the statement above. Beame and Pitassi (1998, Section 3.6) informally note that $\mathrm{TC}^0$-Frege operates over small-weight, constant-depth threshold formulas, so Cutting Planes proofs can be viewed as a restricted fragment of $\mathrm{TC}^0$-Frege.

## Depends on

- [TC^0-Frege (threshold logic)](../../bounded-depth-frege-and-resk/bounded-depth-frege-systems/tc0-frege-systems.md)
- [Frege proof systems](../../extended-frege-and-bounded-arithmetic/extended-and-substitution-frege/frege-system.md)
- [Cutting planes equals facelike stabbing planes](../../resolution-tradeoffs-lifting-and-qbf/lifting-and-branch-and-cut/cutting-planes-equal-facelike-stabbing-planes.md)
- [Cook–Reckhow propositional proof systems](../../../../propositional-logic/propositional-proof-complexity/cookreckhow-propositional-proof-systems.md)
- [Polynomial-time translation of proofs](../../../../propositional-logic/propositional-proof-complexity/polynomial-time-translation-of-proofs.md)

## Proof depends on

- [TC^0-Frege (threshold logic)](../../bounded-depth-frege-and-resk/bounded-depth-frege-systems/tc0-frege-systems.md)
- [Frege proof systems](../../extended-frege-and-bounded-arithmetic/extended-and-substitution-frege/frege-system.md)

## Sources

- S. R. Buss, "Propositional proof complexity: an introduction", in *Computational Logic*, NATO ASI Series F 165, Springer, 1999, pp. 127–178, author's copy [https://mathweb.ucsd.edu/~sbuss/ResearchWeb/marktoberdorf97/paper.pdf](https://mathweb.ucsd.edu/~sbuss/ResearchWeb/marktoberdorf97/paper.pdf) (Section 15.2, Theorem 33: Frege p-simulates Cutting Planes, crediting Goerdt 1991).
- S. R. Buss and J. Nordström, "Proof complexity and SAT solving", in *Handbook of Satisfiability* (2nd ed.), IOS Press, 2021, pp. 233–350, [doi:10.3233/FAIA200990](https://doi.org/10.3233/FAIA200990), author's copy [https://mathweb.ucsd.edu/~sbuss/ResearchWeb/ProofComplexitySAT/FinalGalleys.pdf](https://mathweb.ucsd.edu/~sbuss/ResearchWeb/ProofComplexitySAT/FinalGalleys.pdf) (Section 7.9: Frege polynomially simulates Cutting Planes, crediting Goerdt 1991).
- S. R. Buss and P. Clote, "Cutting planes, connectivity, and threshold logic", *Archive for Mathematical Logic* 35(1):33–62, 1996, [doi:10.1007/BF01845704](https://doi.org/10.1007/BF01845704), author's copy [https://math.ucsd.edu/~sbuss/ResearchWeb/cuttingplanes/paper.pdf](https://math.ucsd.edu/~sbuss/ResearchWeb/cuttingplanes/paper.pdf) (Section 9, Theorem 18: Frege p-simulates $\mathrm{CPLE}^+$; Section 10, Definitions 26–27 and Propositions 28–30, author's copy pp. 30–31: translations and mutual p-simulation of $F_C$, $\mathrm{PTK}$, and $\mathrm{PTK}'$ with output depth $d(n) + c$).
- P. Beame and T. Pitassi, "Propositional proof complexity: past, present, and future", *Bulletin of the EATCS* 65:66–89, 1998, author's copy [http://www.math.ucsd.edu/~sbuss/CourseWeb/Math268_2014W/BeamePitassi_pastpresentfuture.pdf](http://www.math.ucsd.edu/~sbuss/CourseWeb/Math268_2014W/BeamePitassi_pastpresentfuture.pdf) (Section 3.6: Cutting Planes viewed informally as a restricted case of $\mathrm{TC}^0$-Frege).
