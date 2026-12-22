# Soundness and completeness of public announcement logic

Fix a nonempty set $P$ of propositional letters and a finite nonempty set $A$ of agents of size $n$. Work in the [PAL grammar](../pal-formulas.md), with [PAL satisfaction](pal-satisfaction.md) over nonempty [epistemic models](../../model.md) with arbitrary accessibility relations, and the [public announcement calculus $\mathrm{PAL}$ over multi-agent $K_n$](../pal-derivable.md).

For every formula $G$ of this language, $\mathrm{PAL} \vdash G$ if and only if $M, w \models G$ for every nonempty epistemic model $M = (W, R, V)$ over $P$ and $A$ and every world $w \in W$.

## Depends on

- [Epistemic models](../../model.md)
- [Formulas of public announcement logic](../pal-formulas.md)
- [Satisfaction in public announcement logic](pal-satisfaction.md)
- [Theorems of public announcement logic](../pal-derivable.md)

## Proof depends on

- [Soundness of public announcement logic](soundness-of-pal.md)
- [Reduction theorem for public announcement logic](pal-reduction-theorem.md)
- [Soundness and completeness of multi-agent K](../soundness-and-completeness-of-multi-agent-k.md)

## Sources

- Y. Wang and Q. Cao, "On axiomatizations of public announcement logic", *Synthese* 190(Suppl 1) (2013), 103-134, doi:10.1007/s11229-012-0233-5 (not read; unverified); read in the authors' copy (<https://staff.fnwi.uva.nl/j.vanbenthem/delbook/docs/LORIJowncopy.pdf>, dated 10 October 2012): §1.1, p. 2, fn. 1 (multi-agent generalization); §2, Theorem 10, p. 9, Theorem 11, p. 10, and Corollary 12, p. 10 (soundness and weak completeness of PA + DIST! + NEC! with respect to standard PAL semantics, deduced from soundness, the reduction translation, and completeness of multi-modal $K$; the authors' copy also includes a primitive constant $\top$).
