# First-order theory of finite symmetric irreflexive relations

Finite graph theory ($\mathrm{GSF}$) consists of the first-order sentences in equality and a single binary predicate symbol $R$, evaluated over nonempty finite domains equipped with an antireflexive and symmetrical binary relation.

Let $\omega = \{0, 1, \dots\}$ be the set of finite ordinal numbers, with $0 = \emptyset$ and $n + 1 = \{0, \dots, n\}$. For $n \in \omega$, a binary *antireflexive and symmetrical relation* on $n$ is a subset $R \subseteq n \times n$ satisfying the following conditions for all $a, b \in n$ (writing $a R b$ for $(a, b) \in R$):

- *antireflexivity*: if $a R b$, then $a \ne b$;
- *symmetry*: if $a R b$, then $b R a$.

The first-order language of $\mathrm{GSF}$ builds formulas from variables (ranging over natural numbers in $n$), the binary predicate symbol $R$, the equality symbol $=$, the propositional connectives $\wedge$, $\vee$, and $\neg$, and the quantifiers $\exists$ and $\forall$. For a sentence $\varphi_R$ of this language, the statement $(\forall R)\,\varphi_R$ is true when $\varphi_R$ holds for every $n \in \omega$ with $n \ge 1$ (finite models are nonempty) and every antireflexive and symmetrical relation $R$ on $n$ (Section 1.2, p. 325, where $\mathrm{GSF}$ is presented as the first-order theory of antireflexive and symmetrical relations with finite models).

A sentence $\varphi_R$ of $\mathrm{GSF}$ is $\Sigma_2$ when it is in prenex normal form with an existential quantifier block followed by a universal quantifier block and a quantifier-free matrix (Section 1, p. 317).

## Depends on

None.

## Proof depends on

None.

## Sources

- D. Cantone, E. G. Omodeo and G. T. Spartà, "Solvable (and unsolvable) cases of the decision problem for fragments of analysis", *Rendiconti dell'Istituto di Matematica dell'Università di Trieste* 44, pp. 313–348, 2012, <https://rendiconti.dmi.units.it/volumi/44/170.pdf>: Section 1, p. 317 ($\Sigma_k$ prenex sentences); Section 1.2, p. 325 (dyadic antireflexive and symmetrical relations on $n \in \omega$ and finite graph theory $\mathrm{GSF}$).
