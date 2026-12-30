# Memory satisfiability reduces to local bridge satisfiability

There is a computable translation from formulas of $\mathcal{ML}(\mathsf r,\mathsf k)$
to formulas of $\mathcal{ML}(\langle br\rangle)$ that preserves and reflects satisfiability.
On the source side, satisfiability uses initially empty memory. There is no normal form
assumption on the input.

**The translation.** Let $\varphi$ be a formula of $\mathcal{ML}(\mathsf r,\mathsf k)$ and $s$ a
propositional letter that does not occur in $\varphi$. Define $\tau$ on the formulas without $s$ by
$\tau(p)=p$, $\tau(\neg\psi)=\neg\tau(\psi)$, $\tau(\psi\wedge\chi)=\tau(\psi)\wedge\tau(\chi)$ and

$$
\begin{aligned}
\tau(\mathsf k)&=\Diamond s,\qquad \tau(\Diamond\psi)=\Diamond(\neg s\wedge\tau(\psi)),\\
\tau(\mathsf r\psi)&=\bigl(\Diamond s\wedge\tau(\psi)\bigr)\vee
 \bigl(\neg\Diamond s\wedge\langle br\rangle(s\wedge\langle br\rangle(\neg s\wedge\Diamond s\wedge\tau(\psi)))\bigr).
\end{aligned}
$$

Let $\sigma$ be the formula that says that there is [exactly one isolated spy world](isolated-spy-world-in-local-bridge-logic.md),
marked by $s$. Then $\varphi$ is satisfiable with initially empty memory if and only if
$\sigma\wedge\tau(\varphi)$ is satisfiable.

To remember a world not yet in memory, the local bridge steps add an edge to the spy world and
an edge back. The test for known is $\Diamond s$; the translation leaves an already remembered
world unchanged.

## Depends on

- [Monomodal memory logic](monomodal-memory-logic.md)
- [Relation-changing modal logics](relation-changing-modal-logics.md)
- [Kripke model](../../kripke-semantics/kripke-model.md)

## Proof depends on

- [A local bridge formula for exactly one isolated spy world](isolated-spy-world-in-local-bridge-logic.md)
- [Add rel](add-rel.md)
- [Update valuation](update-valuation.md)

## Expansion

First compare the translation with the one in the source, which uses a second letter for bridge worlds. A good expansion gives a page to the correspondence between the memories $S$ and the models in which the edges between $S$ and the spy world have been added in both directions.

## Sources

- R. A. Fervari, *Relation-Changing Modal Logics*, PhD thesis, Universidad Nacional de Córdoba, 2014, §5.2, Definitions 5.2.1 and 5.2.3, Proposition 5.2.2 and Theorems 5.2.4–5.2.5, pp. 58–61, for a translation with two letters and for the representation of memory by edges to a spy world and back (not read; unverified). The translation given here, with one letter, and the proof are derived here.
