# Conjugacy of cellular automata is undecidable

It is undecidable whether two given one-dimensional cellular automata are topologically conjugate, whether the first is a factor of the second, and whether the first embeds into the second, already for one-sided automata, and the same holds for reversible two-dimensional automata.

**Theorem.** Let $\mathbb M = \mathbb N$ or $\mathbb M = \mathbb Z$, and let factors, subsystems, conjugacy and their strong forms be as in [homomorphisms, conjugacy and entropy of cellular automata](homomorphisms-conjugacy-and-entropy-of-cellular-automata.md). There is no algorithm that decides, given two cellular automata $F$ and $G$ on a common configuration space $A^{\mathbb M}$ by their local rules:

1. whether $F$ and $G$ are conjugate, and whether they are strongly conjugate;
2. whether $F$ is a factor of $G$, and whether it is a strong factor of $G$;
3. whether $F$ is a subsystem of $G$, that is, whether $(A^{\mathbb M}, F)$ embeds into $(A^{\mathbb M}, G)$, and whether it is a strong subsystem of $G$.

The same three statements hold for reversible two-sided cellular automata $F$ and $G$ on $A^{\mathbb Z^2}$.

That no algorithm decides a relation means that no [decidable](../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md) set of pairs agrees with it on every pair of the class considered: all pairs of automata on a common space $A^{\mathbb M}$ in the one-dimensional statements, and all pairs of reversible automata on $A^{\mathbb Z^2}$ in the two-dimensional ones.

## Depends on

- [Homomorphisms, conjugacy and entropy of cellular automata](homomorphisms-conjugacy-and-entropy-of-cellular-automata.md)
- [Decidability by multi-stack machines](../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Factors and subsystems of cellular automata do not increase entropy](factors-and-subsystems-do-not-increase-entropy.md): none of the relations holds for a pair whose first automaton has the larger entropy.
- [Higher entropy and strong conjugacy of one-sided automata are recursively inseparable](entropy-gap-and-strong-conjugacy-are-recursively-inseparable.md): the one-dimensional statements.
- [Higher entropy and strong conjugacy of reversible two-dimensional automata are recursively inseparable](reversible-two-dimensional-entropy-gap-and-strong-conjugacy-are-recursively-inseparable.md): the statements for reversible two-dimensional automata.

## Remarks

The source's claims beyond the statement above. Conjugacy is decidable for periodic automata acting on subshifts of finite type, one- or two-sided (Theorem 3 of the source, which recalls J. Epperlein, *Topological conjugacies between cellular automata*, dissertation, Technische Universität Dresden, 2017, Corollary 5.17 (not read; unverified)), and for positively expansive automata acting on full shifts, one- or two-sided (Proposition 7). It is undecidable whether two subshifts of finite type $X, Y \subseteq (A \times A)^{\mathbb M}$ are conjugate by a conjugacy of the form $\varphi \times \varphi$ (Proposition 8).

## Sources

- J. Jalonen and J. Kari, *On the conjugacy problem of cellular automata*, Information and Computation 274 (2020), article 104531, [doi:10.1016/j.ic.2020.104531](https://doi.org/10.1016/j.ic.2020.104531) (not read; unverified); read in [arXiv:1906.00796v1](https://arxiv.org/abs/1906.00796v1), whose numbering and pages are used: Corollary 1 with its proof and the sentence after Theorem 2 on the two-sided case (pp. 11–12); the opening of Section 3 (p. 5); Theorem 3, Proposition 7 and Proposition 8 (pp. 12–13); Theorem 4 and Corollary 2 (p. 17).
