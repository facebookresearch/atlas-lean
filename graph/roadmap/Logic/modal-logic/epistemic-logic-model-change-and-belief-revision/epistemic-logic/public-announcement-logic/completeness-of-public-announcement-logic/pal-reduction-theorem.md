# Reduction theorem for public announcement logic

Fix a nonempty set $P$ of propositional letters and a finite nonempty set $A$ of agents. Work in the [PAL grammar](../pal-formulas.md) and the [public announcement calculus $\mathrm{PAL}$ over multi-agent $K_n$](../pal-derivable.md).

For every formula $G$ of the PAL grammar, there exists an announcement-free formula $G^\circ$ of the basic modal fragment of the same grammar such that

$$
\mathrm{PAL} \vdash G \leftrightarrow G^\circ.
$$

## Depends on

- [Formulas of public announcement logic](../pal-formulas.md)
- [Theorems of public announcement logic](../pal-derivable.md)

## Proof depends on

- [Replacement of equivalents in public announcement logic](replacement-of-equivalents-in-pal.md)

## Sources

- Y. Wang and Q. Cao, "On axiomatizations of public announcement logic", *Synthese* 190(Suppl 1) (2013), 103-134, doi:10.1007/s11229-012-0233-5 (not read; unverified); read in the authors' copy (<https://staff.fnwi.uva.nl/j.vanbenthem/delbook/docs/LORIJowncopy.pdf>, dated 10 October 2012): §1.1, p. 2, fn. 1 (multi-agent generalization); §2, Theorem 10, p. 9, Theorem 11, p. 10 (inside-out reduction translation $t$ to the announcement-free fragment and provable equivalence $\vdash \phi \leftrightarrow t(\phi)$ using RE), and Corollary 12, p. 10 (transfer to PA + DIST! + NEC! via Proposition 8; the authors' copy also includes a primitive constant $\top$).
