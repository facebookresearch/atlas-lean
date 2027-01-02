# Formulas and bunches of BI

The propositions of the logic of bunched implications BI are built from propositional letters with additive connectives and the multiplicative unit $\mathrm{I}$, conjunction $\ast$ and implication $\mathrel{-\!\!\ast}$; bunches are finite trees of propositions built with two context-forming operations, taken up to coherent equivalence.

Fix a set $L$ of propositional letters (Galmiche, Méry and Pym take $L$ countable). The set $\mathcal{P}(L)$ of BI propositions over $L$ is given by

$$
\varphi ::= p \mid \mathrm{I} \mid \varphi \ast \varphi \mid \varphi \mathrel{-\!\!\ast} \varphi \mid \top \mid \bot \mid \varphi \wedge \varphi \mid \varphi \to \varphi \mid \varphi \vee \varphi \qquad (p \in L).
$$

The connectives $\top, \bot, \wedge, \to, \vee$ are the *additive* ones and $\mathrm{I}, \ast, \mathrel{-\!\!\ast}$ the *multiplicative* ones; BI contains no multiplicative disjunction.

*Bunches* are given by the grammar

$$
\Gamma ::= \varphi \mid \emptyset_a \mid \Gamma ; \Gamma \mid \emptyset_m \mid \Gamma , \Gamma ,
$$

where $\varphi$ ranges over propositions, ";" is *additive combination* with unit $\emptyset_a$ and "," is *multiplicative combination* with unit $\emptyset_m$.

*Coherent equivalence* $\equiv$ is the least equivalence relation on bunches such that

1. ";" is associative and commutative with unit $\emptyset_a$, up to $\equiv$;
2. "," is associative and commutative with unit $\emptyset_m$, up to $\equiv$;
3. if $\Gamma \equiv \Gamma'$ and $\Delta \equiv \Delta'$, then $\Gamma ; \Delta \equiv \Gamma' ; \Delta'$ and $\Gamma , \Delta \equiv \Gamma' , \Delta'$.

BI takes bunches up to $\equiv$, that is, as the classes of this equivalence relation. Write $\Gamma(\Delta)$ for a bunch with a distinguished sub-bunch occurrence $\Delta$ (a subtree), and $\Gamma(\Delta')$ for the bunch obtained by replacing that occurrence by $\Delta'$. Then $\Delta \equiv \Delta'$ implies $\Gamma(\Delta) \equiv \Gamma(\Delta')$ ([replacing a sub-bunch](plug-congr.md)).

## Remarks

BI uses intuitionistic additives and multiplicative intuitionistic linear connectives. A sequent $\Gamma \vdash \varphi$ relates a bunch to one conclusion. To read the tree as a formula $\Phi_\Gamma$, use $\wedge$ and $\top$ for additive nodes and their unit, and $\ast$ and $\mathrm{I}$ for multiplicative nodes and theirs (Galmiche, Méry and Pym, after Definitions 2.1, 2.2 and 2.5). Neither bunch operation distributes over the other (O'Hearn and Pym, Section 2, Coherent Equivalence).

## Expansion

Apart from the notion of an [equivalence relation](../../../Order/ordered-sets/preorders-partial-orders-and-bounds/equivalence-relation.md), used for coherent equivalence, the definition is purely syntactic. O'Hearn and Pym write $1$ for $\top$ and $\{\}_a$, $\{\}_m$ for $\emptyset_a$, $\emptyset_m$; the notation here follows Galmiche, Méry and Pym. Bunches are trees taken up to $\equiv$ rather than nested multisets, so that the two implications can be introduced by extending a bunch with ";" or with ",". Later pages use the formula $\Phi_\Gamma$ to define validity of a judgement in a model.

## Sources

- P. W. O'Hearn and D. J. Pym, "The logic of bunched implications", *The Bulletin of Symbolic Logic* 5(2) (1999), 215–244, <https://doi.org/10.2307/421090>, author copy read from the first author's publication page, <http://www0.cs.ucl.ac.uk/staff/p.ohearn/papers/BI.pdf> (numbering of the author copy; no page numbers cited): Section 2 (paragraphs "Connectives", "Bunches", "Coherent equivalence" and "Judgements").
- D. Galmiche, D. Méry and D. Pym, "The semantics of BI and resource tableaux", *Mathematical Structures in Computer Science* 15(6) (2005), 1033–1088, <https://doi.org/10.1017/S0960129505004858>; numbering from the author copy read (received 31 March 2005), <https://www.cantab.net/users/david.pym/sem-res-tab.pdf>: Definition 2.1 (propositions), Definition 2.2 (bunches), and the definition of $\Phi_\Gamma$ after Definition 2.5.
