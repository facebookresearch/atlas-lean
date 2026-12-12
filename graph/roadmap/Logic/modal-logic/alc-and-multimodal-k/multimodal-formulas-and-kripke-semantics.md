# Multimodal formulas and Kripke semantics

Fix a set $P$ of propositional letters and a set $J$ of modality indices. Use the following term
presentation of the indexed unary modal language, with $p \in P$ and $r \in J$:

$$
\varphi ::= p \mid \top \mid \bot \mid \neg\varphi
\mid (\varphi\wedge\varphi) \mid (\varphi\vee\varphi)
\mid \langle r\rangle\varphi \mid [r]\varphi.
$$

The formulas are the finite terms of this grammar. In this presentation both modal constructors
are primitive; $\varphi\to\psi$ abbreviates $\neg\varphi\vee\psi$.

A model $M=(W,(R_r)_{r\in J},V)$ has a nonempty set $W$ of worlds, a binary relation
$R_r\subseteq W\times W$ for each index, and a valuation $V$ assigning a subset of $W$ to each
letter. There are no restrictions on the relations. Truth at $w\in W$ is defined recursively:

- $M,w\models p$ iff $w\in V(p)$. The formula $\top$ holds at every world and $\bot$ at none.
- $\neg\varphi$ holds at $w$ iff $\varphi$ does not; $\varphi\wedge\psi$ holds there iff both
  formulas hold there, and $\varphi\vee\psi$ iff at least one does.
- $M,w\models\langle r\rangle\varphi$ iff some $v\in W$ satisfies $w\,R_r\,v$ and $M,v\models\varphi$.
- $M,w\models[r]\varphi$ iff for every $v\in W$ with $w\,R_r\,v$, one has $M,v\models\varphi$.

A formula is **satisfiable** if it holds at some world of some model, and **valid** if it holds at
every world of every model. Multimodal $K$ for the signature $J$ is the set of these valid formulas
(written $K_m$ for $m$ modalities).

The [indexed unary modal language](../undecidable-modal-logics/formula-3.md) gives an alternative
presentation: it takes indexed possibility as primitive and expresses $[r]\varphi$ by
$\neg\langle r\rangle\neg\varphi$. These formulas have the same truth conditions, but in the
grammar above a box and a negated diamond are distinct terms.

## Depends on

- [Models with one accessibility relation per index](../epistemic-logic/model.md)

## Proof depends on

None.

## Sources

- F. Baader and C. Lutz, [*Description logic*](https://www.csc.liv.ac.uk/~frank/MLHandbook/13.pdf),
  in *Handbook of Modal Logic*, Elsevier, 2007, Chapter 13, §1, p. 758: multimodal $K$ as the modal
  language corresponding to ALC, with one modality per role.
- J. van Benthem, K. Mierzewski and F. Zaffora Blando, [*The modal logic of stepwise removal*](https://arxiv.org/abs/2103.05117v1),
  *The Review of Symbolic Logic* 15 (2022), 36–63, Definitions 1.1 and 2.1: the underlying modal
  language and relational semantics, here without the removal operator.
