# Derivability from hypotheses in the box-only system

Let $\Gamma\subseteq\mathcal L_\Box$ be a set of diamond-free [intuitionistic modal formulas](formula.md), finite or infinite, and let $A\in\mathcal L_\Box$. Write $\Gamma\vdash_\Box A$ if $A$ belongs to the least set of formulas of $\mathcal L_\Box$ that contains

- every formula in $\Gamma$, and
- every theorem of the [box-only Hilbert system](ck-box-derivability.md) $\mathrm{CK}_\Box$,

and is closed under modus ponens: if it contains $B$ and $B\to C$, then it contains $C$.

Necessitation is used only inside the proofs of the theorems. It is not a rule for formulas that are derived from $\Gamma$.

## Depends on

- [Intuitionistic modal formulas](formula.md)
- [The box-only Hilbert system](ck-box-derivability.md)

## Proof depends on

None.

## Expansion

- Source check: compare with the contextual rules of Definition III.1 of de Groot, Shillito and Clouston, which are stated for CK and its extensions in the language with both modalities.

## Sources

- J. de Groot, I. Shillito and R. Clouston, [*Semantical Analysis of Intuitionistic Modal Logics between CK and IK*](https://doi.org/10.1109/LICS65433.2025.00020), LICS 2025, Definition III.1, for derivability from hypotheses with necessitation of theorems only, in CK and its extensions; [arXiv:2408.00262v3](https://arxiv.org/pdf/2408.00262v3), PDF pp. 3–4. The relation for the box-only system is defined here.
