# Polynomial-size Frege and AC^0[2]-Frege proofs of Tseitin contradictions

For every bounded-degree graph $G$ with odd vertex-charge sum, the propositional Tseitin contradiction $\mathrm{Tseitin}(G, f)$ admits polynomial-size constant-depth $\mathrm{LK}(\oplus)$ ($\mathrm{AC}^0[2]$-Frege) proofs and polynomial-size $O(\log n)$-depth Frege proofs.

Let $G = (V, E)$ be a finite undirected graph of constant maximum degree $\Delta = O(1)$ with $|V| = n$, and let $f : V \to \mathbb{F}_2$ be an odd-charge labeling ($\sum_{v \in V} f(v) \equiv 1 \pmod 2$). The *Tseitin contradiction* $\mathrm{Tseitin}(G, f)$ is the unsatisfiable $\Delta$-CNF formula over edge variables $\{x_e : e \in E\}$ asserting $\bigoplus_{e \ni v} x_e = f(v)$ for every vertex $v \in V$.

**Theorem (Urquhart; Håstad; Buss–Nordström).**

1. *Polynomial-size constant-depth $\mathrm{LK}(\oplus)$ ($\mathrm{AC}^0[2]$-Frege) proofs (Buss–Nordström 2021, Section 7.10):* Extending bounded-depth $\mathrm{LK}$ with the unbounded-fan-in parity connective $\oplus$ (forming $d\text{-}\mathrm{LK}(\oplus)$, i.e., $\mathrm{AC}^0[2]$-Frege), Tseitin formulas admit constant-depth proofs of size polynomial in $n$.
2. *Polynomial-size $O(\log n)$-depth Frege proofs (Urquhart 1987, Section 5; Håstad 2020, Section 1, author's copy p. 2):* For every constant-degree graph $G$ on $n$ vertices with odd total charge, $\mathrm{Tseitin}(G, f)$ admits a polynomial-size, $O(\log n)$-depth Frege proof.

## Depends on

- [Frege proof systems](../../extended-frege-and-bounded-arithmetic/extended-and-substitution-frege/frege-system.md)
- [AC^0[p]-Frege (modular counting Frege)](../../bounded-depth-frege-and-resk/bounded-depth-frege-systems/ac0p-frege-systems.md)

## Proof depends on

- [Frege proof systems](../../extended-frege-and-bounded-arithmetic/extended-and-substitution-frege/frege-system.md)
- [AC^0[p]-Frege (modular counting Frege)](../../bounded-depth-frege-and-resk/bounded-depth-frege-systems/ac0p-frege-systems.md)

## Sources

- S. R. Buss and J. Nordström, "Proof complexity and SAT solving", in *Handbook of Satisfiability* (2nd ed.), IOS Press, 2021, pp. 233–350, [doi:10.3233/FAIA200990](https://doi.org/10.3233/FAIA200990), author's copy [https://mathweb.ucsd.edu/~sbuss/ResearchWeb/ProofComplexitySAT/FinalGalleys.pdf](https://mathweb.ucsd.edu/~sbuss/ResearchWeb/ProofComplexitySAT/FinalGalleys.pdf) (Section 7.10: polynomial-size bounded-depth $\mathrm{LK}(\oplus)$ proofs of Tseitin formulas).
- J. Håstad, "On small-depth Frege proofs for Tseitin for grids", *Journal of the ACM* 68(1):1–31, 2020, [doi:10.1145/3425606](https://doi.org/10.1145/3425606), author's copy [https://people.kth.se/~johanh/jhgridfull.pdf](https://people.kth.se/~johanh/jhgridfull.pdf) (Section 1, author's copy p. 2: polynomial-size $O(\log n)$-depth Frege proofs for Tseitin contradictions on any constant-degree graph).
- A. Urquhart, "Hard examples for resolution", *Journal of the ACM* 34(1):209–219, 1987, [doi:10.1145/7531.8928](https://doi.org/10.1145/7531.8928) (Section 5: polynomial-size Frege proofs of Tseitin contradictions).
