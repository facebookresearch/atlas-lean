# Goldblatt–Thomason theorem

An elementary class of Kripke frames is the class of frames of some set of modal formulas exactly when it is closed under bounded morphic images, generated subframes and disjoint unions, and its complement is closed under ultrafilter extensions.

**Theorem (Goldblatt and Thomason, 1975).** Let $\mathsf K$ be a class of Kripke frames $(W, R)$ that is elementary, i.e. axiomatized by a set of first-order sentences in the language of one binary relation. Then $\mathsf K$ is modally definable, $\mathsf K = \{ \mathfrak F : \mathfrak F \models \Gamma \}$ for some set $\Gamma$ of modal formulas, if and only if $\mathsf K$ is closed under bounded morphic images, generated subframes and disjoint unions, and reflects ultrafilter extensions: whenever the ultrafilter extension $\mathfrak{ue}\, \mathfrak F$ belongs to $\mathsf K$, so does $\mathfrak F$.

## Expansion

Necessity follows from the preservation of modal validity under the three frame constructions and its reflection by ultrafilter extensions. For sufficiency, take $\Gamma$ to be the modal logic of $\mathsf K$; given a frame $\mathfrak F$ validating $\Gamma$, one shows that the ultrafilter extension of $\mathfrak F$ is a bounded morphic image of an ultrapower-saturated disjoint union of generated subframes of frames in $\mathsf K$, using the duality between frames and complex algebras and the closure of the elementary class under ultraproducts.

Key unstated prerequisites needed before this node is ready for formalization:

- Ultrafilter extensions of Kripke frames and their relation to canonical frames of complex algebras
- Preservation of modal validity under bounded morphisms, generated subframes and disjoint unions

## Depends on

- [Global validity in a Kripke model](valid.md)
- [First-order language of Kripke frames](../standard-translation-of-modal-logic/frame-language.md)

## Proof depends on

- [Global validity in a Kripke model](valid.md)

## Sources

- R. I. Goldblatt and S. K. Thomason, "Axiomatic classes in propositional modal logic", in *Algebra and Logic*, Lecture Notes in Mathematics 450, Springer (1975), 163–173, [doi:10.1007/BFb0062855](https://doi.org/10.1007/BFb0062855) (main theorem).
