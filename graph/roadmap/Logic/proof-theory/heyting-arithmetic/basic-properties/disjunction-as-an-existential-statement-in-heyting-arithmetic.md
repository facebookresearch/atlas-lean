# Disjunction as an existential statement in Heyting arithmetic

Let $\varphi$ and $\psi$ be formulas of the language of [Heyting arithmetic](../heyting-arithmetic.md) and let $x$ be a variable. The page assumes that $x$ is free in neither $\varphi$ nor $\psi$. Then

$$\mathrm{HA} \vdash (\varphi \vee \psi) \leftrightarrow \exists x\, ((x = 0 \to \varphi) \wedge (\neg (x = 0) \to \psi)),$$

where $\neg \chi$ abbreviates $\chi \to \bot$ and $\chi \leftrightarrow \theta$ abbreviates $(\chi \to \theta) \wedge (\theta \to \chi)$.

## Remarks

The source states this equivalence for all formulas $\varphi$ and $\psi$, with no condition on $x$ (Sørensen–Urzyczyn, Theorem 11.4.1(3), p. 174); the page adds the assumption that $x$ is free in neither formula.

The source's proof of this part says only that it follows from part 2 (p. 175), part 2 being the [existence property](existence-property-of-heyting-arithmetic/existence-property-of-heyting-arithmetic.md); the page lists part 1, [decidability of equality](decidable-equality-in-heyting-arithmetic.md), under `## Proof depends on` instead.

## Depends on

- [Heyting arithmetic](../heyting-arithmetic.md)

## Proof depends on

- [Decidability of equality in Heyting arithmetic](decidable-equality-in-heyting-arithmetic.md)

## Sources

- M. H. B. Sørensen and P. Urzyczyn, *Lectures on the Curry–Howard Isomorphism*, lecture notes, University of Copenhagen, May 1998: Theorem 11.4.1(3), p. 174, and its proof, p. 175; Convention 2.2.1, p. 25, for $\neg$ and $\leftrightarrow$ as abbreviations.
