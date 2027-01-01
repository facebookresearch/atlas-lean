# The box-only system is closed under the intuitionistic sequent rules

Let $\Gamma,\Delta\subseteq\mathcal L_\Box$ and $A,B,C\in\mathcal L_\Box$. Write $\Gamma,A$ for $\Gamma\cup\{A\}$; the formula $A$ may already belong to $\Gamma$. [Derivability from hypotheses](ck-box-derivability-from-hypotheses.md) in the box-only system has the following properties.

1. $\Gamma,A\vdash_\Box A$ and $\Gamma,\bot\vdash_\Box C$.
2. Weakening: if $\Gamma\vdash_\Box C$ and $\Gamma\subseteq\Delta$, then $\Delta\vdash_\Box C$.
3. Cut: if $\Gamma\vdash_\Box A$ and $\Gamma,A\vdash_\Box C$, then $\Gamma\vdash_\Box C$.
4. Conjunction: if $\Gamma\vdash_\Box A$ and $\Gamma\vdash_\Box B$, then $\Gamma\vdash_\Box A\wedge B$. If $\Gamma,A,B\vdash_\Box C$, then $\Gamma,A\wedge B\vdash_\Box C$.
5. Disjunction: if $\Gamma\vdash_\Box A$ or $\Gamma\vdash_\Box B$, then $\Gamma\vdash_\Box A\vee B$. If $\Gamma,A\vdash_\Box C$ and $\Gamma,B\vdash_\Box C$, then $\Gamma,A\vee B\vdash_\Box C$.
6. Implication: if $\Gamma,A\vdash_\Box B$, then $\Gamma\vdash_\Box A\to B$. If $\Gamma\vdash_\Box A$ and $\Gamma,B\vdash_\Box C$, then $\Gamma,A\to B\vdash_\Box C$.

The hypotheses form a set, so rules that permute them or merge equal ones change nothing. The rules hold whether or not the principal formula of the conclusion also occurs in the premises, since it may belong to $\Gamma$.

## Depends on

- [Intuitionistic modal formulas](formula.md)
- [Derivability from hypotheses in the box-only system](ck-box-derivability-from-hypotheses.md)

## Proof depends on

- [The box-only Hilbert system](ck-box-derivability.md)
- [Deduction theorem for the box-only system](ck-box-deduction-theorem.md)
- [Natural deduction for intuitionistic propositional logic](../../propositional-logic/intuitionistic-many-valued-and-substructural-logics/intuitionistic-propositional-logic/natural-deduction-for-intuitionistic-propositional-logic.md), for the propositional theorems whose instances are used

## Expansion

- Source check: compare the list with the propositional and structural rules of LCK in Figure 3 (p. 286) of A. Das and S. Marin, *On Intuitionistic Diamonds (and Lack Thereof)*, TABLEAUX 2023.

## Sources

- M. H. Sørensen and P. Urzyczyn, *Lectures on the Curry–Howard Isomorphism*, lecture notes, 1998 (published as volume 149 of *Studies in Logic and the Foundations of Mathematics*, Elsevier, 2006), Definition 7.2.1, pp. 109–110 of the notes, for the intuitionistic sequent rules with sets as antecedents. The closure of the box-only system under these rules is derived here.
