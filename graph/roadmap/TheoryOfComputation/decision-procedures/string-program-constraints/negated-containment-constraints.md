# Negated string containment constraints

A negated string containment constraint asks for values of string variables that make one term fail to occur as a contiguous factor of another term, while every variable stays in a prescribed regular language.

Fix a finite nonempty alphabet $\Sigma$ and a finite set $X$ of string variables. A *term* is a word in $(X \cup \Sigma)^*$. An assignment $\sigma : X \to \Sigma^*$ extends to terms by fixing letters and respecting concatenation. For terms $N$ and $H$, with $N$ the *needle* and $H$ the *haystack*,

$$
\neg\operatorname{Contains}(N,H)
$$

holds under $\sigma$ exactly when there are no $u,v\in\Sigma^*$ such that $\sigma(H)=u\sigma(N)v$.

A *negated string containment constraint* in the basic fragment is

$$
\neg\operatorname{Contains}(N,H)\;\wedge\!\bigwedge_{x\in X} x\in L_x,
$$

where each $L_x\subseteq\Sigma^*$ is regular. There is exactly one negated containment predicate; variables and letters may occur repeatedly in either term. Word equations, length constraints, disequalities and additional negated containment predicates are not part of this basic fragment.

## Depends on

None.

## Proof depends on

None.

## Sources

- Vojtěch Havlena, Michal Hečko, Lukáš Holík and Ondřej Lengál, "Negated string containment is decidable", *50th International Symposium on Mathematical Foundations of Computer Science (MFCS 2025)*, LIPIcs 345, Article 56, 2025, doi:[10.4230/LIPIcs.MFCS.2025.56](https://doi.org/10.4230/LIPIcs.MFCS.2025.56); read in technical report arXiv:2506.22061v2 ([arXiv](https://arxiv.org/abs/2506.22061v2)): Section 2, “Words”, “Languages”, and “The $\neg\mathrm{Contains}$ constraint”.
