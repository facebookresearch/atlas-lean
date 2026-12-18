# Persistence of forcing in Kripke models

Fix a nonempty partially ordered set of worlds and a valuation assigning an upward-closed set of worlds to every propositional letter. For every IPC formula $\varphi$ built from letters, $\bot$, $\wedge$, $\vee$ and $\to$, and all worlds $c\le c'$, if $c\Vdash\varphi$ then $c'\Vdash\varphi$ in this [Kripke model](kripke-models-for-ipc.md). Here $\to$ in a formula is intuitionistic implication: at $c$, its clause tests every future world. The theorem is about forcing at two worlds of one model; it has no derivability premise.

**Proof.** By induction on $\varphi$: atoms by the persistence condition, $\bot$ trivially, $\wedge$ and $\vee$ from the induction hypothesis, and $\to$ by transitivity of $\le$, since every state above $c'$ is above $c$.

## Depends on

- [Kripke models for intuitionistic propositional logic](kripke-models-for-ipc.md)

## Proof depends on

- Structural induction on IPC formulas and transitivity of the world order. The implication clause quantifies over all future worlds, not just the current one.

## Sources

- M. H. Sørensen and P. Urzyczyn, *Lectures on the Curry–Howard Isomorphism*, lecture notes, 1998 (published as volume 149 of *Studies in Logic and the Foundations of Mathematics*, Elsevier, 2006), Section 2.5: the generalized monotonicity after Definition 2.5.2, proved by induction.
