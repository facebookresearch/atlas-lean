# ALC as multimodal $K_m$

Fix sets $N_C$ of concept names and $N_R$ of role names. For $A\in N_C$ and
$r\in N_R$, the ALC concept terms are

$$
C ::= A \mid \top \mid \bot \mid \neg C \mid (C\sqcap C) \mid (C\sqcup C)
 \mid \exists r.C \mid \forall r.C .
$$

Use the [raw multimodal terms](multimodal-terms.md) with $I=N_R$ and
$P=\{p_A:A\in N_C\}$, with distinct atoms for distinct names. The translation $t$ sends
$A$ to $p_A$, preserves $\top,\bot,\neg$, sends $\sqcap,\sqcup$ to
$\wedge,\vee$ respectively, and satisfies

$$
t(\exists r.C)=\langle r\rangle t(C),\qquad t(\forall r.C)=[r]t(C).
$$

This is a bijection of term trees, with inverse given by reversing the
constructor replacements. On both sides the trees are taken **before**
expanding any derived operations.

Use interpretations without individual names and with no TBox. Allow the
same nonempty sets as domains and as world sets. An interpretation
$\mathcal I$ with domain $\Delta$ and a Kripke model $M$ on $\Delta$
determine each other by taking relations
$R_r=r^{\mathcal I}$ and valuation $V(p_A)=A^{\mathcal I}$. Here $C^{\mathcal I}$
is the extension of $C$: $\top,\bot$ denote $\Delta,\varnothing$; negation,
conjunction and disjunction denote complement in $\Delta$, intersection and
union. A point belongs to $(\exists r.C)^{\mathcal I}$ exactly when some
$r^{\mathcal I}$-successor belongs to $C^{\mathcal I}$, and to
$(\forall r.C)^{\mathcal I}$ exactly when every such successor does.
For every concept $C$ and every $d\in\Delta$,

$$
d\in C^{\mathcal I}\iff M,d\models t(C).
$$

Thus $C$ has nonempty extension in some interpretation if and only if $t(C)$
is satisfiable. For any concepts $C,D$, the inclusion $C\sqsubseteq D$
holds in all interpretations if and only if $t(C)\to t(D)$ is valid in $K_m$.

## Expansion

Separate the inverse translations of the two unexpanded grammars from the
correspondence of models. A truth lemma for each world of the corresponding
models should support both the satisfiability and the subsumption equivalences.

## Depends on

- [Concept](alc-description-logic/concept.md)
- [Interpretation](alc-description-logic/interpretation.md)
- [Concept Satisfiable](alc-description-logic/concept-satisfiable.md)
- [Is Subsumed By](alc-description-logic/is-subsumed-by.md)
- [Raw terms of multimodal logic](multimodal-terms.md)
- [Truth of a multimodal term at a world](truth-of-a-multimodal-term.md)
- [Satisfiable multimodal terms](satisfiable-multimodal-terms.md)
- [Multimodal $K_m$ as the set of valid terms](valid-multimodal-terms.md)

## Proof depends on

None.

## Sources

The term and model bijections, truth preservation and both reasoning
equivalences are derived here from the displayed grammars and semantics.
The literature credits below are background only, not evidence for these
claims.

- ATLAS, [ALC concepts and interpretations](https://github.com/facebookresearch/atlas-lean/blob/ef71538492ad303b6c7319de238b025a49db8e66/library/CSLibExt/Logics/Modal/ALC.lean#L32-L45)
  and [satisfiability and subsumption](https://github.com/facebookresearch/atlas-lean/blob/ef71538492ad303b6c7319de238b025a49db8e66/library/CSLibExt/Logics/Modal/ALC.lean#L85-L94)
  with the empty TBox. These definitions use indexed formulas after expansion,
  not the two term grammars of the bijection.
- Background on ALC: F. Baader and C. Lutz,
  [*Description logic*](https://www.csc.liv.ac.uk/~frank/MLHandbook/13.pdf),
  in P. Blackburn, J. van Benthem and F. Wolter (eds.), *Handbook of Modal Logic*,
  Elsevier, 2007, Chapter 13, §1, p. 758 (not read; unverified).
- Original credit via that chapter: K. Schild,
  [*A correspondence theory for terminological logics: preliminary report*](https://ijcai.org/proceedings/1991/0070.pdf),
  IJCAI 1991, §3, Theorem 1 and the concept translation, p. 467 (not read; unverified).
- For ALC syntax and interpretation: M. Krötzsch, F. Simančík and I. Horrocks,
  [*A description logic primer*](https://arxiv.org/abs/1201.4089v1),
  arXiv:1201.4089v1 (2012), §§4–5, Tables 1–2 (not read; unverified).
