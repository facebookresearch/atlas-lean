# Ajtai's superpolynomial lower bound for bounded-depth Frege proofs of PHP

No constant-depth Frege system admits polynomial-size proofs of the propositional pigeonhole principle $\mathrm{PHP}^{n+1}_n$, and $I\Delta_0(R)$ does not prove the relational pigeonhole principle $\mathrm{PHP}(R)$.

For every integer $n \ge 1$, let $\mathrm{PHP}^{n+1}_n$ denote the propositional tautology expressing that no relation $R \subseteq \{1, \dots, n+1\} \times \{1, \dots, n\}$ is an injection from $n + 1$ pigeons into $n$ holes.

**Theorem (Ajtai; Bellantoni–Pitassi–Urquhart).**

1. *Superpolynomial lower bound (Ajtai 1988):* For every fixed formula depth $d \ge 1$ and every polynomial $p(n)$, for all sufficiently large $n$, there is no depth-$d$ Frege proof of $\mathrm{PHP}^{n+1}_n$ of size at most $p(n)$.
2. *Explicit depth threshold (Bellantoni–Pitassi–Urquhart 1992):* Any polynomial-size bounded-depth Frege proof of $\mathrm{PHP}^{n+1}_n$ requires formula depth at least $\Omega(\log^* n)$.
3. *Independence from $I\Delta_0(R)$ (Ajtai 1988):* The bounded arithmetic theory $I\Delta_0(R)$ does not prove the first-order relational pigeonhole principle $\forall n\, \mathrm{PHP}(R, n)$.

## Depends on

- [Bounded-depth Frege proofs](../../bounded-depth-frege-and-resk/bounded-depth-frege-systems/bounded-depth-frege-proofs.md)
- [Paris–Wilkie translation theorem for IΔ_0(R) into bounded-depth Frege](paris-wilkie-translation-theorem.md)
- [Haken's lower bound for the pigeonhole principle](../../../../propositional-logic/propositional-proof-complexity/haken-s-lower-bound-for-the-pigeonhole-principle.md)

## Proof depends on

- [Paris–Wilkie translation theorem for IΔ_0(R) into bounded-depth Frege](paris-wilkie-translation-theorem.md)
- [Bounded-depth Frege proofs](../../bounded-depth-frege-and-resk/bounded-depth-frege-systems/bounded-depth-frege-proofs.md)

## Sources

- M. Ajtai, "The complexity of the pigeonhole principle", in *FOCS 1988*, IEEE, 1988, pp. 346–355, [doi:10.1109/SFCS.1988.21951](https://doi.org/10.1109/SFCS.1988.21951), journal version *Combinatorica* 14(4):417–433, 1994, [doi:10.1007/BF01302964](https://doi.org/10.1007/BF01302964) (Theorem 1: superpolynomial bounded-depth Frege lower bound for $\mathrm{PHP}^{n+1}_n$ and independence from $I\Delta_0(R)$).
- S. Bellantoni, T. Pitassi, and A. Urquhart, "Approximation and small-depth Frege proofs", *SIAM Journal on Computing* 21(6):1161–1179, 1992, [doi:10.1137/0221068](https://doi.org/10.1137/0221068) (combinatorial simplification and $\Omega(\log^* n)$ depth bound).
