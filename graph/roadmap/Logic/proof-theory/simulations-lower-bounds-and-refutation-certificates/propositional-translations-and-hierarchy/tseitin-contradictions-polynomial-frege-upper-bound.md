# Polynomial-size Frege and AC^0[2]-Frege proofs of Tseitin contradictions

For every bounded-degree graph $G$ with odd vertex-charge sum, the propositional Tseitin contradiction $\mathrm{Tseitin}(G, f)$ admits polynomial-size proofs in $\mathrm{AC}^0[2]$-Frege and in unrestricted Frege.

Let $G = (V, E)$ be a finite undirected graph of maximum degree $\Delta = O(1)$ with $|V| = n$, and let $f : V \to \mathbb{F}_2$ be an odd-charge labeling ($\sum_{v \in V} f(v) \equiv 1 \pmod 2$). The *Tseitin contradiction* $\mathrm{Tseitin}(G, f)$ is the unsatisfiable $\Delta$-CNF formula over edge variables $\{x_e : e \in E\}$ asserting $\bigoplus_{e \ni v} x_e = f(v)$ for every vertex $v \in V$.

**Theorem (Urquhart; Krajíček).**

1. *Polynomial-size $\mathrm{AC}^0[2]$-Frege refutation (Krajíček 2019):* Using unbounded-fan-in parity connectives $\oplus$, $\mathrm{Tseitin}(G, f)$ admits a constant-depth $\mathrm{AC}^0[2]$-Frege refutation of size polynomial in $n$.
2. *Polynomial-size Frege refutation (Urquhart 1987, Section 5):* $\mathrm{Tseitin}(G, f)$ admits a polynomial-size unrestricted Frege refutation.

## Depends on

- [Frege proof systems](../../extended-frege-and-bounded-arithmetic/extended-and-substitution-frege/frege-system.md)
- [AC^0[p]-Frege (modular counting Frege)](../../bounded-depth-frege-and-resk/bounded-depth-frege-systems/ac0p-frege-systems.md)

## Proof depends on

- [Frege proof systems](../../extended-frege-and-bounded-arithmetic/extended-and-substitution-frege/frege-system.md)
- [AC^0[p]-Frege (modular counting Frege)](../../bounded-depth-frege-and-resk/bounded-depth-frege-systems/ac0p-frege-systems.md)

## Sources

- A. Urquhart, "Hard examples for resolution", *Journal of the ACM* 34(1):209–219, 1987, [doi:10.1145/7531.8928](https://doi.org/10.1145/7531.8928) (Section 5: polynomial-size Frege proofs of Tseitin contradictions).
- J. Krajíček, *Proof Complexity*, Cambridge University Press, 2019, [doi:10.1017/9781108242066](https://doi.org/10.1017/9781108242066) ($\mathrm{AC}^0[2]$-Frege and Frege proofs of Tseitin formulas).
