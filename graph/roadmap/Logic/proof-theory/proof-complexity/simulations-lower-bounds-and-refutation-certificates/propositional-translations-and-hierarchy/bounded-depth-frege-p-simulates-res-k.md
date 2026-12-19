# AC^0-Frege p-simulates k-DNF resolution Res(k) for every fixed k

For every fixed integer $k \ge 1$, constant-depth Frege ($\mathrm{AC}^0$-Frege) polynomially simulates $k$-DNF resolution $\mathrm{Res}(k)$ at constant formula depth, measured with respect to the encoded proof length (total symbol size of all lines).

For each integer $k \ge 1$, let $\mathrm{Res}(k)$ denote Krajíček's $k$-DNF resolution refutation system (whose lines are disjunctions of conjunctions of at most $k$ literals, with $\mathrm{Res}(1)$ equal to ordinary resolution; Krajíček 2001, Section 1, Definition 1.1; Buss–Nordström 2021, Section 7.10). Here $|\pi|$ denotes the *encoded proof length* (total symbol size summed over all $k$-DNF lines in $\pi$), as distinguished from the *line count* convention used on [k-DNF resolution Res(k)](../../bounded-depth-frege-and-resk/k-dnf-resolution-and-random-cnf/k-dnf-resolution.md) for lower bounds.

**Theorem (Krajíček; Segerlind–Buss–Impagliazzo; Buss–Nordström).** For every fixed $k \ge 1$, every $\mathrm{Res}(k)$ refutation $\pi$ of a CNF formula $F$ translates in polynomial time into a constant-depth Frege refutation (in particular, a depth-$1$ $\mathrm{LK}$ or depth-$2$ bounded-depth Frege refutation) of $F$ of symbol size polynomial in the encoded proof length $|\pi|$.

For the exponential separation between $\mathrm{Res}(k)$ and $\mathrm{Res}(k+1)$, see [Res(k+1) is exponentially stronger than Res(k)](../resolution-switching-and-proof-length/res-k-plus-one-separates-from-res-k.md).

## Depends on

- [k-DNF resolution Res(k)](../../bounded-depth-frege-and-resk/k-dnf-resolution-and-random-cnf/k-dnf-resolution.md)
- [Bounded-depth Frege proofs](../../bounded-depth-frege-and-resk/bounded-depth-frege-systems/bounded-depth-frege-proofs.md)
- [AC^0-Frege p-simulates general resolution](ac0-frege-p-simulates-resolution.md)

## Proof depends on

- [k-DNF resolution Res(k)](../../bounded-depth-frege-and-resk/k-dnf-resolution-and-random-cnf/k-dnf-resolution.md)
- [Bounded-depth Frege proofs](../../bounded-depth-frege-and-resk/bounded-depth-frege-systems/bounded-depth-frege-proofs.md)

## Sources

- J. Krajíček, "On the weak pigeonhole principle", *Fundamenta Mathematicae* 170(1–2):123–140, 2001, [doi:10.4064/fm170-1-8](https://doi.org/10.4064/fm170-1-8) (Section 1, Definition 1.1: definition of $\mathrm{Res}(k)$ as a constant-depth subsystem of bounded-depth Frege).
- N. Segerlind, S. R. Buss, and R. Impagliazzo, "A switching lemma for small restrictions and lower bounds for $k$-DNF resolution", *SIAM Journal on Computing* 33(5):1171–1200, 2004, [doi:10.1137/S0097539703428555](https://doi.org/10.1137/S0097539703428555) (Section 1: $\mathrm{Res}(k)$ as a constant-depth subsystem of bounded-depth Frege).
- S. R. Buss and J. Nordström, "Proof complexity and SAT solving", in *Handbook of Satisfiability* (2nd ed.), IOS Press, 2021, pp. 233–350, [doi:10.3233/FAIA200990](https://doi.org/10.3233/FAIA200990), author's copy [https://mathweb.ucsd.edu/~sbuss/ResearchWeb/ProofComplexitySAT/FinalGalleys.pdf](https://mathweb.ucsd.edu/~sbuss/ResearchWeb/ProofComplexitySAT/FinalGalleys.pdf) (Section 7.10: $\mathrm{Res}(k)$ as the subsystem of depth-$1$ $\mathrm{LK}$ whose formulas are disjunctions or conjunctions of at most $k$ literals).
