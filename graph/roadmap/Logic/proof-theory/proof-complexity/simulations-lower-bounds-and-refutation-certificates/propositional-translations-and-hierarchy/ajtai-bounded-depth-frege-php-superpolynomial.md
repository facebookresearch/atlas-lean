# Ajtai's superpolynomial lower bound for bounded-depth Frege proofs of PHP

No constant-depth Frege system admits polynomial-size proofs of the propositional pigeonhole principle $\mathrm{PHP}^{n+1}_n$, and $I\Delta_0(P)$ does not prove the onto-functional pigeonhole principle $\mathrm{onto\text{-}FPHP}(P)$ (hence also not the relational pigeonhole principle).

For every integer $n \ge 1$, let $\mathrm{PHP}^{n+1}_n$ denote the propositional tautology expressing that no relation $P \subseteq \{1, \dots, n+1\} \times \{1, \dots, n\}$ is an injection from $n + 1$ pigeons into $n$ holes.

**Theorem (Pitassi–Beame–Impagliazzo, Section 1; Krajíček–Pudlák–Woods, Introduction; crediting Ajtai and Bellantoni–Pitassi–Urquhart).**

1. *Superpolynomial lower bound (Pitassi–Beame–Impagliazzo 1993, Section 1, p. 97; Krajíček–Pudlák–Woods 1995, Introduction, author's copy p. 2; crediting Ajtai 1988 and Bellantoni–Pitassi–Urquhart 1992):* For every fixed formula depth $d \ge 1$ and every polynomial $p(n)$, for all sufficiently large $n$, there is no depth-$d$ Frege proof of $\mathrm{PHP}^{n+1}_n$ of size at most $p(n)$ (proved originally by Ajtai using nonstandard model theory, with a direct combinatorial proof without nonstandard models given by Bellantoni, Pitassi, and Urquhart).
2. *Independence from $I\Delta_0(P)$ (Krajíček–Pudlák–Woods 1995, Introduction, author's copy p. 3, crediting Ajtai 1988):* The bounded arithmetic theory $I\Delta_0(P)$ does not prove the first-order onto-functional pigeonhole principle $\forall x\, \mathrm{onto\text{-}FPHP}(P, x)$ (KPW Introduction (1), author's copy pp. 2–3), hence also not the stronger relational pigeonhole principle.

## Depends on

- [Bounded-depth Frege proofs](../../bounded-depth-frege-and-resk/bounded-depth-frege-systems/bounded-depth-frege-proofs.md)
- [Paris–Wilkie translation theorem for IΔ_0(R) into bounded-depth Frege](paris-wilkie-translation-theorem.md)
- [Haken's lower bound for the pigeonhole principle](../../../../propositional-logic/propositional-proof-complexity/haken-s-lower-bound-for-the-pigeonhole-principle.md)

## Proof depends on

- [Paris–Wilkie translation theorem for IΔ_0(R) into bounded-depth Frege](paris-wilkie-translation-theorem.md)
- [Bounded-depth Frege proofs](../../bounded-depth-frege-and-resk/bounded-depth-frege-systems/bounded-depth-frege-proofs.md)

## Sources

- T. Pitassi, P. Beame, and R. Impagliazzo, "Exponential lower bounds for the pigeonhole principle", *Computational Complexity* 3(2):97–140, 1993, [doi:10.1007/BF01200117](https://doi.org/10.1007/BF01200117), author's copy [https://www.cs.washington.edu/homes/beame/papers/php.pdf](https://www.cs.washington.edu/homes/beame/papers/php.pdf) (Section 1, p. 97: superpolynomial constant-depth Frege lower bound for $\mathrm{PHP}^{n+1}_n$, crediting Ajtai 1988 and Bellantoni–Pitassi–Urquhart 1992).
- J. Krajíček, P. Pudlák, and A. Woods, "An exponential lower bound to the size of bounded depth Frege proofs of the pigeonhole principle", *Random Structures and Algorithms* 7(1):15–39, 1995, [doi:10.1002/rsa.3240070103](https://doi.org/10.1002/rsa.3240070103), author's copy [https://www.karlin.mff.cuni.cz/~krajicek/php.ps](https://www.karlin.mff.cuni.cz/~krajicek/php.ps) (Introduction, author's copy pp. 2–3: Ajtai's superpolynomial constant-depth Frege lower bound and unprovability of $\mathrm{PHP}$ in $I\Delta_0(P)$).
