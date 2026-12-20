# AC^0-Frege p-simulates k-DNF resolution Res(k) for every fixed k

For every fixed integer $k \ge 1$, constant-depth Frege ($\mathrm{AC}^0$-Frege) polynomially simulates $k$-DNF resolution $\mathrm{Res}(k)$ at constant formula depth, measured with respect to the encoded proof length (total symbol size of all lines).

For each integer $k \ge 1$, let $\mathrm{Res}(k)$ denote $k$-DNF resolution (whose lines are disjunctions of conjunctions of at most $k$ literals, with $\mathrm{Res}(1)$ equal to ordinary resolution; Buss–Nordström 2021, Section 7.10). Here $|\pi|$ denotes the *encoded proof length* (total symbol size summed over all $k$-DNF lines in $\pi$), as distinguished from the *line count* convention used on [k-DNF resolution Res(k)](../../bounded-depth-frege-and-resk/k-dnf-resolution-and-random-cnf/k-dnf-resolution.md) for lower bounds.

**Theorem (Buss–Nordström, Section 7.10).** For every fixed $k \ge 1$, $\mathrm{Res}(k)$ is the subsystem of depth-$1$ $\mathrm{LK}$ whose formulas are disjunctions or conjunctions of at most $k$ literals; hence every $\mathrm{Res}(k)$ refutation $\pi$ of a CNF formula $F$ translates in polynomial time into a constant-depth Frege refutation (a depth-$1$ $\mathrm{LK}$ or depth-$2$ bounded-depth Frege refutation) of $F$ of symbol size polynomial in the encoded proof length $|\pi|$.

For the exponential separation between $\mathrm{Res}(k)$ and $\mathrm{Res}(k+1)$, see [Res(k+1) is exponentially stronger than Res(k)](../resolution-switching-and-proof-length/res-k-plus-one-separates-from-res-k.md).

## Depends on

- [k-DNF resolution Res(k)](../../bounded-depth-frege-and-resk/k-dnf-resolution-and-random-cnf/k-dnf-resolution.md)
- [Bounded-depth Frege proofs](../../bounded-depth-frege-and-resk/bounded-depth-frege-systems/bounded-depth-frege-proofs.md)
- [AC^0-Frege p-simulates general resolution](ac0-frege-p-simulates-resolution.md)

## Proof depends on

- [k-DNF resolution Res(k)](../../bounded-depth-frege-and-resk/k-dnf-resolution-and-random-cnf/k-dnf-resolution.md)
- [Bounded-depth Frege proofs](../../bounded-depth-frege-and-resk/bounded-depth-frege-systems/bounded-depth-frege-proofs.md)

## Sources

- S. R. Buss and J. Nordström, "Proof complexity and SAT solving", in *Handbook of Satisfiability* (2nd ed.), IOS Press, 2021, pp. 233–350, [doi:10.3233/FAIA200990](https://doi.org/10.3233/FAIA200990), author's copy [https://mathweb.ucsd.edu/~sbuss/ResearchWeb/ProofComplexitySAT/FinalGalleys.pdf](https://mathweb.ucsd.edu/~sbuss/ResearchWeb/ProofComplexitySAT/FinalGalleys.pdf) (Section 7.10: $\mathrm{Res}(k)$ defined as the subsystem of depth-$1$ $\mathrm{LK}$ whose formulas are disjunctions or conjunctions of at most $k$ literals).
