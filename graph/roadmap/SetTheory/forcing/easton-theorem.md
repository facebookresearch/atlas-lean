# Easton's theorem on the continuum function at regular cardinals

Let $M$ be a countable transitive model of ZFC + GCH. In $M$, let $F \in M$ be a function whose
domain is a set of infinite regular cardinals and whose values are cardinals, such that for all
$\kappa, \lambda \in \mathrm{dom}(F)$:

1. $F(\kappa) > \kappa$;
2. $F(\kappa) \le F(\lambda)$ whenever $\kappa \le \lambda$;
3. $\mathrm{cf}(F(\kappa)) > \kappa$.

Then there is a generic extension $M[G]$ of $M$ such that $M$ and $M[G]$ have the same cardinals and
the same cofinalities, and $M[G] \models 2^\kappa = F(\kappa)$ for every $\kappa \in \mathrm{dom}(F)$.

Here $F$ is a set in $M$, so the theorem controls $2^\kappa$ on a set of infinite regular cardinals at once;
it says nothing about singular cardinals.

## Depends on

- [The generic model theorem](generic-extensions/generic-model-theorem.md)
- [ZFC: Zermelo–Fraenkel set theory with the axiom of choice](../axiomatic-set-theory/zermelo-fraenkel-axioms/zfc-axioms.md)
- [The generalized continuum hypothesis as a sentence of the language of set theory](../axiomatic-set-theory/zermelo-fraenkel-axioms/gch-sentence.md)

## Proof depends on

- [The Δ-system lemma for small sets](../infinitary-combinatorics/delta-systems/delta-system-lemma-for-small-sets.md): in the ground model, the chain-condition argument uses the cardinal-arithmetic hypothesis of the generalized Δ-system lemma.
- [The generic model theorem](generic-extensions/generic-model-theorem.md): the Easton product yields a generic extension of ZFC. The closure, product and name-counting lemmas still needed for the proof are identified below.

## Expansion

The source forces with the Easton product of the forcings
$P_\kappa = \mathrm{Fn}(F(\kappa) \times \kappa, 2, \kappa)$, $\kappa \in \mathrm{dom}(F)$: conditions
are functions $p$ on $\mathrm{dom}(F)$ with $p(\kappa) \in P_\kappa$ whose support has fewer than
$\lambda$ elements below each regular $\lambda$. A good expansion links pages for regular cardinals and cofinality, as computed inside $M$, among
the statement prerequisites, and has separate pages for: the
$\theta$-chain condition and $\theta$-closure, and the preservation of cardinals by $\theta$-cc and
by $\theta$-closed forcing (Koepke, Definition 90, Lemmas 92–93 and 95–97); the product lemma
(Theorem 102); the general Δ-system lemma under the hypothesis
$\forall \alpha < \theta\ |\alpha^{<\kappa}| < \theta$ (Lemma 112), which belongs to infinitary
combinatorics; the splitting of the Easton product at a regular $\lambda$ into a
$\lambda^+$-closed part and a part with the $\lambda^+$-chain condition (Lemmas 111 and 113); the
lemma that functions $\lambda \to M$ in the product extension already lie in the extension by the
chain-condition part (Lemma 114); and the counting of names giving $2^\kappa \le F(\kappa)$.

## Sources

- Peter Koepke, *Models of Set Theory I*, lecture notes, University of Bonn, summer semester 2013,
  Section 18, Theorem 110 (attributed to Easton) and Lemmas 111–114, with Sections 15–16 for the
  chain condition, closure and product lemmas,
  <http://www.math.uni-bonn.de/ag/logik/teaching/2013SS/models_of_set_theory_1/Skript.pdf>.
