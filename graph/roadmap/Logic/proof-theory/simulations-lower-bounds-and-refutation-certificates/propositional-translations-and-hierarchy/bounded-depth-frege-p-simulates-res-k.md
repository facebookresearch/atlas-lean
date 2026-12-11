# AC^0-Frege p-simulates k-DNF resolution Res(k) for every fixed k

For every fixed integer $k \ge 1$, constant-depth Frege ($\mathrm{AC}^0$-Frege) polynomially simulates $k$-DNF resolution $\mathrm{Res}(k)$ at constant formula depth.

For each integer $k \ge 1$, let $\mathrm{Res}(k)$ denote Krajíček's $k$-DNF resolution refutation system (whose lines are disjunctions of conjunctions of at most $k$ literals, with $\mathrm{Res}(1)$ equal to ordinary resolution).

**Theorem (Krajíček; Segerlind–Buss–Impagliazzo).** For every fixed $k \ge 1$, every $\mathrm{Res}(k)$ refutation $\pi$ of a CNF formula $F$ translates in polynomial time into a constant-depth Frege refutation of $F$ of size polynomial in $|\pi|$ (and constant depth, since $\mathrm{Res}(k)$ is a depth-$2$ fragment of bounded-depth Frege).

For the exponential separation between $\mathrm{Res}(k)$ and $\mathrm{Res}(k+1)$, see [Res(k+1) is exponentially stronger than Res(k)](../resolution-switching-and-proof-length/res-k-plus-one-separates-from-res-k.md).

## Depends on

- [k-DNF resolution Res(k)](../../bounded-depth-frege-and-resk/k-dnf-resolution-and-random-cnf/k-dnf-resolution.md)
- [Bounded-depth Frege proofs](../../bounded-depth-frege-and-resk/bounded-depth-frege-systems/bounded-depth-frege-proofs.md)
- [AC^0-Frege p-simulates general resolution](ac0-frege-p-simulates-resolution.md)

## Proof depends on

- [k-DNF resolution Res(k)](../../bounded-depth-frege-and-resk/k-dnf-resolution-and-random-cnf/k-dnf-resolution.md)
- [Bounded-depth Frege proofs](../../bounded-depth-frege-and-resk/bounded-depth-frege-systems/bounded-depth-frege-proofs.md)

## Sources

- J. Krajíček, "On the weak pigeonhole principle", *Fundamenta Mathematicae* 170(1–2):123–140, 2001, [doi:10.4064/fm170-1-8](https://doi.org/10.4064/fm170-1-8) (Section 2: $\mathrm{Res}(k)$ as a depth-$2$ fragment of bounded-depth Frege).
- N. Segerlind, S. R. Buss, and R. Impagliazzo, "A switching lemma for small restrictions and lower bounds for $k$-DNF resolution", *SIAM Journal on Computing* 33(5):1171–1200, 2004, [doi:10.1137/S0097539703428555](https://doi.org/10.1137/S0097539703428555) (Section 1: $\mathrm{Res}(k)$ as a constant-depth subsystem of bounded-depth Frege).
