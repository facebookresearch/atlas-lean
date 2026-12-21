# Soundness of public announcement logic

Fix a nonempty set $P$ of propositional letters and a finite nonempty set $A$ of agents. Work in the [PAL grammar](../pal-formulas.md), with [PAL satisfaction](pal-satisfaction.md) over nonempty [epistemic models](../../model.md) with arbitrary accessibility relations, and the [public announcement calculus $\mathrm{PAL}$ over multi-agent $K_n$](../pal-derivable.md).

For every formula $G$ of this language, if $\mathrm{PAL} \vdash G$, then $M, w \models G$ for every nonempty epistemic model $M = (W, R, V)$ over $P$ and $A$ and every world $w \in W$.

## Depends on

- [Epistemic models](../../model.md)
- [Formulas of public announcement logic](../pal-formulas.md)
- [Satisfaction in public announcement logic](pal-satisfaction.md)
- [Theorems of public announcement logic](../pal-derivable.md)

## Proof depends on

None.

## Sources

- Y. Wang and Q. Cao, "On axiomatizations of public announcement logic", *Synthese* 190(Suppl 1) (2013), 103-134, doi:10.1007/s11229-012-0233-5 (not read; unverified); read in the authors' copy (<https://staff.fnwi.uva.nl/j.vanbenthem/delbook/docs/LORIJowncopy.pdf>, dated 10 October 2012): §1.1, p. 2, fn. 1 (multi-agent generalization); §2, Propositions 1 and 2, p. 7 (soundness of PA and validity of DIST! and NEC! for standard PAL semantics), and Corollary 12, p. 10 (soundness of PA + DIST! + NEC!).
