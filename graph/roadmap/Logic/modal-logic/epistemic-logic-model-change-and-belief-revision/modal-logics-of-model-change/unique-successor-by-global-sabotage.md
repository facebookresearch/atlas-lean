# Global sabotage expresses that a world has exactly one successor with a given letter

Let $\mathcal M=(W,R,V)$ be a Kripke model, $w\in W$ a world and $s$ a propositional letter. In [$\mathcal{ML}(\langle gsb\rangle)$](relation-changing-modal-logics.md), where $\mathcal M,w\models\langle gsb\rangle\varphi$ means that $\varphi$ holds at $w$ after the deletion of some edge of $R$,

$$
\mathcal M,w\models\Diamond s\wedge\langle gsb\rangle\neg\Diamond s
$$

if and only if there is exactly one $u\in W$ with $(w,u)\in R$ and $u\in V(s)$. In that case the only edge whose deletion makes $\neg\Diamond s$ true at $w$ is $(w,u)$.

## Depends on

- [Relation-changing modal logics](relation-changing-modal-logics.md)
- [Kripke model](../../kripke-semantics/kripke-model.md)

## Proof depends on

- [Delete rel](delete-rel.md): after deleting $(v,u')$, a pair is an edge exactly when it was one and differs from $(v,u')$.
- [Update valuation](update-valuation.md): deleting an edge leaves the valuation unchanged, so $s$ holds at the same worlds.
- [Semantics of possibility](../../kripke-semantics/satisfies-dia.md): $\Diamond s$ holds at $w$ exactly when some $R$-successor of $w$ satisfies $s$.
- The atom, negation and conjunction clauses of satisfaction in the relation-changing language (main, the clauses of `Cslib.Modal.RelationChanging.Formula.Satisfies`), and equality of ordered pairs componentwise, $(w,x)=(v,u')$ iff $w=v$ and $x=u'$ (Mathlib, `Prod.mk_inj`).

## Expansion

- Formalize the characterization of a unique successor with a given letter by global sabotage.

## Sources

- C. Areces, R. Fervari, G. Hoffmann and M. Martel, “Undecidability of Relation-Changing Modal Logics,” *Dynamic Logic: New Trends and Applications* (DALI 2017), LNCS 10669, 2018, pp. 1–16, <https://doi.org/10.1007/978-3-319-73579-5_1>, §4, “Global Sabotage,” Proposition 3, p. 9, for the direction from the formula to a unique successor.
- C. Areces, R. Fervari, G. Hoffmann and M. Martel, “Satisfiability for relation-changing logics,” *Journal of Logic and Computation* 28(7):1443–1470, 2018, <https://doi.org/10.1093/logcom/exy022>. Numbering and pages of the version read, the 2018 copy on an author's website, not the version of record: §4.2.1, “Global Sabotage,” Proposition 28, p. 19, and its use in the proof of Lemma 29, pp. 19–20, for the use of a unique marking successor.
- The converse direction and the uniqueness of the deleted edge are derived here.
