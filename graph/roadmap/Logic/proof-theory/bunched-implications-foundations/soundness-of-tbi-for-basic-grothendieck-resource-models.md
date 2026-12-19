# Soundness of TBI for basic Grothendieck resource models

**Theorem (Galmiche, Méry and Pym, Theorem 4.1, §4.1, p. 22).** If a BI formula $\phi$ has a TBI proof, then $\phi$ is forced at the monoidal unit of every basic Grothendieck resource model. The hypothesis is a finite closed, admissible tableau derivation, not a derivation in the sequent calculus LBI.

In a basic model the resource monoid has a greatest world $\pi$ that absorbs multiplication. The covers of a world $m$ are the nonempty sets of worlds preorder-equivalent to $m$, together with the empty cover if $m$ is preorder-equivalent to $\pi$. Two worlds are preorder-equivalent when each is below the other (§2.2, Definition 2.8, Lemma 2.1 and Definition 2.11).

## Proof idea

A realization maps the labels in a branch's domain to worlds. It sends the unit label to the monoidal unit, respects label products and asserted inequalities, and makes every positively signed formula forced and every negatively signed formula unforced at its assigned world (Definition 4.1). If a basic model refuted $\phi$ at its unit, this would realize the initial one-node tableau $\mathsf F\phi:1$. Lemma 4.3 preserves the existence of a branch realizable in a basic model at each admissible expansion. But Lemma 4.2 excludes realizable branches from a closed tableau. Thus the final tableau of a TBI proof cannot be reached from such a refutation.

## Depends on

- [Proofs in the resource tableau calculus TBI](proofs-in-the-resource-tableau-calculus-tbi.md)
- [Grothendieck resource models](grothendieck-resource-models.md)

## Sources

- D. Galmiche, D. Méry and D. Pym, “The semantics of BI and resource tableaux”, *Mathematical Structures in Computer Science* 15(6) (2005), 1033–1088, <https://doi.org/10.1017/S0960129505004858>; [author copy](https://www.cantab.net/users/david.pym/sem-res-tab.pdf), §2.2, Definition 2.8 (pp. 9–10), Lemma 2.1 and Definition 2.11 (pp. 10–12); §4.1, Definition 4.1, Lemmas 4.2–4.3 and Theorem 4.1 (pp. 20–22).
