# Replacement of equivalents in public announcement logic

Fix a nonempty set $P$ of propositional letters and a finite nonempty set $A$ of agents. Work in the [PAL grammar](../pal-formulas.md) and the [public announcement calculus $\mathrm{PAL}$ over multi-agent $K_n$](../pal-derivable.md).

An occurrence of a subformula $\varphi$ inside a formula $\psi$ is a *non-modality occurrence* if it does not lie inside the announcement formula $F$ of any subformula $[F!]G$ of $\psi$ (occurrences inside negation, conjunction, knowledge operators $K_a$, and the postcondition $G$ of an announcement $[F!]G$ are non-modality occurrences, provided they do not lie inside an enclosing announcement condition).

If $\mathrm{PAL} \vdash \varphi \leftrightarrow \chi$, and $\psi'$ is obtained from $\psi$ by replacing one or more non-modality occurrences of $\varphi$ in $\psi$ with $\chi$, then

$$
\mathrm{PAL} \vdash \psi \leftrightarrow \psi'.
$$

## Depends on

- [Formulas of public announcement logic](../pal-formulas.md)
- [Theorems of public announcement logic](../pal-derivable.md)

## Proof depends on

None.

## Sources

- Y. Wang and Q. Cao, "On axiomatizations of public announcement logic", *Synthese* 190(Suppl 1) (2013), 103-134, doi:10.1007/s11229-012-0233-5 (not read; unverified); read in the authors' copy (<https://staff.fnwi.uva.nl/j.vanbenthem/delbook/docs/LORIJowncopy.pdf>, dated 10 October 2012): §1.1, p. 2, fn. 1 (multi-agent generalization); §1.2, p. 4 (the rule RE and the definition of non-modality occurrences); §2, Proposition 3, p. 7 (derivability of congruence rules for negation, conjunction, knowledge, and announcement postconditions in PA + NEC! + DIST!), Proposition 5, p. 8 (admissibility of RE in PA + NEC! + DIST!), and Proposition 8, p. 9.
