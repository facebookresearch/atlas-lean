# S5 properties of knowledge in view-based interpretations

Let $\mathcal{I} = (R, \pi, v)$ be a [view-based knowledge interpretation](view-based-knowledge-interpretations.md) for a [system of runs](systems-of-runs.md) $R$. A formula is *valid in the system* if it holds at $(\mathcal{I}, r, t)$ for every point $(r, t)$ of $R$. Let $M$ be $K_i$ for a processor $p_i$, or $D_G$ or $C_G$ for a subset $G$ of the processors. The page assumes $G$ is nonempty when $M$ is $C_G$. Then for all formulas $\varphi$ and $\psi$:

1. $M \varphi \supset \varphi$ is valid in the system (the knowledge axiom);
2. $(M \varphi \land M(\varphi \supset \psi)) \supset M \psi$ is valid in the system (the consequence closure axiom);
3. $M \varphi \supset M M \varphi$ is valid in the system (the positive introspection axiom);
4. $\neg M \varphi \supset M \neg M \varphi$ is valid in the system (the negative introspection axiom);
5. if $\varphi$ is valid in the system, then $M \varphi$ is valid in the system (the rule of necessitation).

## Remarks

The source states: "Proposition 1: Under view-based knowledge interpretations, the operators $K_i$, $D_G$, and $C_G$ all have the properties of S5." (Halpern and Moses, arXiv:cs/0006009v1, p. 15). The page adds the hypothesis that $G$ is nonempty for $C_G$.

## Depends on

- [Systems of runs](systems-of-runs.md)
- [View-based knowledge interpretations](view-based-knowledge-interpretations.md)

## Proof depends on

- [Common knowledge as a greatest fixed point](../common-knowledge-as-a-greatest-fixed-point.md)
- [Distribution axiom K](../valid-know-dist.md)
- [Truth axiom T](../valid-know-truth.md)
- [Positive introspection axiom 4](../valid-know-pos.md)
- [Negative introspection axiom 5](../valid-know-neg.md)

## Sources

- J. Y. Halpern and Y. Moses, "Knowledge and common knowledge in a distributed environment", *Journal of the ACM* 37(3):549–587, 1990, doi:[10.1145/79147.79161](https://doi.org/10.1145/79147.79161); read as [arXiv:cs/0006009v1](https://arxiv.org/abs/cs/0006009v1), whose page numbers are used: Section 6, pp. 14–15 (the graph of a view function and $G$-reachability, the axioms A1–A4 and the rule R1, validity in the system, and Proposition 1, whose proof the source traces to the equivalence relations behind $K_i$, $D_G$ and $C_G$ and refers to J. Y. Halpern and Y. Moses, "A guide to completeness and complexity for modal logics of knowledge and belief", *Artificial Intelligence* 54:319–379, 1992, not opened).
