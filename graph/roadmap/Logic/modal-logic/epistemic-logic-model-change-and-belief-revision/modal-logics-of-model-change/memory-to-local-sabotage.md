# Memory satisfiability reduces to local sabotage satisfiability

There is a computable translation from formulas of $\mathcal{ML}(\mathsf r,\mathsf k)$
to formulas of $\mathcal{ML}(\langle sb\rangle)$ that preserves and reflects satisfiability.
On the source side, satisfiability uses initially empty memory. There is no normal form
assumption on the input.

**The translation.** Let $\varphi$ be a formula of $\mathcal{ML}(\mathsf r,\mathsf k)$ of
[modal depth](memory-logic-modal-depth.md) $d$, and let $s$ be a propositional letter that does not
occur in $\varphi$. Define $\tau$ on the formulas without $s$ by $\tau(p)=p$,
$\tau(\neg\psi)=\neg\tau(\psi)$, $\tau(\psi\wedge\chi)=\tau(\psi)\wedge\tau(\chi)$ and

$$
\begin{aligned}
\tau(\mathsf k)&=\neg\Diamond s,\qquad \tau(\Diamond\psi)=\Diamond(\neg s\wedge\tau(\psi)),\\
\tau(\mathsf r\psi)&=\bigl(\neg\Diamond s\wedge\tau(\psi)\bigr)\vee
 \bigl(\Diamond s\wedge\langle sb\rangle(s\wedge\langle sb\rangle(\neg s\wedge\neg\Diamond s\wedge\tau(\psi)))\bigr).
\end{aligned}
$$

Let $\Gamma$ be the formula that says that a world has [its own spy world](spy-clusters-in-local-sabotage-logic.md),
and put $\Gamma_0=\Gamma$ and $\Gamma_{i+1}=\Box(\neg s\to\Gamma_i)$. Then $\varphi$ is satisfiable with
initially empty memory if and only if $\Gamma_0\wedge\dots\wedge\Gamma_d\wedge\tau(\varphi)$ is satisfiable.

At an unremembered world, the translation of remember uses two local sabotage moves: delete the
edge from the current world to its spy world, then delete the edge back. The test for known is
$\neg\Diamond s$. The branch for an already remembered world evaluates the continuation without
another deletion.

## Depends on

- [Monomodal memory logic](monomodal-memory-logic.md)
- [Relation-changing modal logics](relation-changing-modal-logics.md)
- [Kripke model](../../kripke-semantics/kripke-model.md)
- [Modal depth of a memory-logic formula](memory-logic-modal-depth.md)
- [A local sabotage formula for a world with its own spy world](spy-clusters-in-local-sabotage-logic.md), for the formula $\Gamma$

## Proof depends on

- [A local sabotage formula for a world with its own spy world](spy-clusters-in-local-sabotage-logic.md)
- [Delete rel](delete-rel.md)
- [Update valuation](update-valuation.md)

## Expansion

First compare the structural constraints with those in the source, which connect one spy point to the whole generated part of the model. A good expansion gives a page to the correspondence between the memories $S$ and the models in which the edges between the worlds of $S$ and their spy worlds have been deleted in both directions.

## Sources

- R. A. Fervari, *Relation-Changing Modal Logics*, PhD thesis, Universidad Nacional de Córdoba, 2014 ([thesis PDF](https://meals-project.eu/sites/default/files/thesis_0.pdf)), §5.1, Definitions 5.1.1 and 5.1.3, Proposition 5.1.2 and Theorems 5.1.4–5.1.5, pp. 54–57, for a translation with one letter and for the representation of memory by deleted edges to a spy point and back (not read; unverified). The constraints for bounded depth used here and the proof are derived here.
