# Raw multimodal trees and ALC concepts as inverse translations

Let $N_C$ be a set of concept names and $N_R$ a set of role names. Either set may be empty or
infinite. Take the raw ALC concepts to be finite trees given by

$$
C ::= A \mid \top \mid \bot \mid \neg C \mid (C\sqcap C) \mid (C\sqcup C)
 \mid \exists r.C \mid \forall r.C
 \qquad(A\in N_C,\ r\in N_R).
$$

Use the [raw multimodal terms](multimodal-terms.md) with indices $I=N_R$ and precisely the
atoms $P=\{p_A:A\in N_C\}$, with distinct atoms for distinct names. Each alternative in each
grammar is a separate constructor. No derived operation is expanded.

Define $t$ recursively by $t(A)=p_A$, preserving $\top,\bot,\neg$, and by

$$
\begin{aligned}
t(C\sqcap D)&=t(C)\wedge t(D), & t(C\sqcup D)&=t(C)\vee t(D),\\
t(\exists r.C)&=\langle r\rangle t(C), & t(\forall r.C)&=[r]t(C).
\end{aligned}
$$

Let $s$ reverse these replacements. Then $s(t(C))=C$ for every raw concept $C$ and
$t(s(\varphi))=\varphi$ for every raw modal term $\varphi$, as equalities of trees.
Both maps preserve depth: leaves have depth zero, negation leaves depth unchanged, a binary
constructor takes the maximum of the two depths, and a restriction or modality adds one.

Let $\sigma$ assign a raw concept to each name, and let $\tau$ assign a raw modal term to each
atom, with $\tau(p_A)=t(\sigma(A))$ for every $A$. Brackets denote simultaneous substitution:
replace all original name or atom leaves once, without substituting into the inserted trees or
changing role labels. Then

$$
t(C[\sigma])=t(C)[\tau],\qquad s(\varphi[\tau])=s(\varphi)[\sigma].
$$

## Depends on

- [Raw terms of multimodal logic](multimodal-terms.md)

## Proof depends on

None beyond the two grammars.

## Expansion

Separate the two inverse identities from preservation of depth and simultaneous substitution.
Keep the raw box and conjunction distinct from their expansions.

## Related topics

- [ALC concept](alc-description-logic/concept.md), the representation by indexed formulas
- [Expansion of raw multimodal terms preserves truth](multimodal-term-expansion.md), a map that need not preserve distinct trees
- [Simultaneous substitution in indexed formulas](undecidable-modal-logics/substitute.md)

## Sources

The tree bijection and its depth and substitution laws are derived here. The following credits
are background on the syntax and correspondence.

- ATLAS, [ALC concepts and interpretations](https://github.com/facebookresearch/atlas-lean/blob/ef71538492ad303b6c7319de238b025a49db8e66/library/CSLibExt/Logics/Modal/ALC.lean#L32-L45) (not read; unverified),
  for the indexed representation, not the raw grammar.
- F. Baader and C. Lutz, [*Description logic*](https://www.csc.liv.ac.uk/~frank/MLHandbook/13.pdf),
  in P. Blackburn, J. van Benthem and F. Wolter (eds.), *Handbook of Modal Logic*,
  Elsevier, 2007, Chapter 13, §1, p. 758 (not read; unverified).
- Original credit via that chapter: K. Schild,
  [*A correspondence theory for terminological logics: preliminary report*](https://ijcai.org/proceedings/1991/0070.pdf),
  IJCAI 1991, §3, Theorem 1 and the concept translation, p. 467 (not read; unverified).
