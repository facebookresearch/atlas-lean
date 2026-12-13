# The modal grid formula τ

In the basic unimodal language, take $45$ distinct propositional letters $P_{ij}$, $A_{ij}$ and $E^k_{ij}$, with $i, j, k \in \{0, 1, 2\}$, and write $i^+ = (i + 1) \bmod 3$ and $j^+ = (j + 1) \bmod 3$. For letters $P, Q_1, \ldots, Q_m$ with $m \ge 1$, the formula *$P$ is followed by $Q_1, \ldots, Q_m$* is

$$
P \to \Big(\bigwedge_{a=1}^{m} \Diamond Q_a \wedge \Box \bigvee_{a=1}^{m} Q_a\Big).
$$

It holds at every world of a model exactly when each world satisfying $P$ has, for each $a$, a successor satisfying $Q_a$, and all successors of that world satisfy $Q_1 \vee \cdots \vee Q_m$. The formula $\tau$ is the conjunction of the following formulas:

1. the disjunction of the $45$ letters, and $\neg(Q \wedge Q')$ for every pair of distinct letters $Q, Q'$ among them, so that each world satisfies exactly one of the $45$ letters;
2. $P_{ij}$ is followed by $P_{i^+j}, P_{ij^+}, A_{ij}$, for all $i, j$;
3. $A_{ij}$ is followed by $P_{i^+j^+}, E^0_{ij}, E^1_{ij}, E^2_{ij}$, for all $i, j$;
4. $E^k_{ij}$ is followed by $A_{ij}$, for all $i, j, k$.

Here $\neg$, $\wedge$, $\vee$ and $\Diamond = \neg\Box\neg$ are the abbreviations of the linked syntax. The page assumes that the first conjunct is the formula written in item 1.

## Remarks

The source states the four conditions in words: "(i) each element is labeled with exactly one of predicates from the set $\{P_{ij} \mid i, j \in [0,2]\} \cup \{A_{ij} \mid i, j \in [0,2]\} \cup \{E^k_{ij} \mid i, j, k \in [0,2]\}$" (Michaliszyn, Otop and Witkowski, p. 145) and "All these properties are easy to express in modal logic." (p. 146); it defines "We say that a predicate $P$ is *followed by* $Q_1, Q_2, \ldots, Q_m$ in some model if each world of this model satisfying $P$ has, for all $i \in [1, m]$, a successor satisfying $Q_i$, and all successors of of this world satisfy $Q_1 \vee Q_2 \vee \ldots Q_m$. This property can be expressed by a modal formula $P \Rightarrow (\bigwedge_{i \in [1,m]} \Diamond Q_i \wedge \Box \bigvee_{i \in [1,m]} Q_i)$." (p. 145). The page adds the formula for condition (i).

## Depends on

- [Modal formulas](../../kripke-semantics/formula.md)
- [Negation of modal formulas](../../kripke-semantics/neg.md)
- [Conjunction](../../kripke-semantics/and.md)
- [Disjunction of modal formulas](../../kripke-semantics/or.md)
- [The possibility operator](../../kripke-semantics/dia.md)

## Proof depends on

None.

## Sources

- J. Michaliszyn, J. Otop and P. Witkowski, "Satisfiability vs. Finite Satisfiability in Elementary Modal Logics", in *Proceedings of the Third International Symposium on Games, Automata, Logics and Formal Verification (GandALF 2012)*, Electronic Proceedings in Theoretical Computer Science 96, 2012, pp. 141–154, <https://doi.org/10.4204/EPTCS.96.11>; read in the published version, which arXiv:1210.2481v1 reproduces with the same page numbers: Section 3, p. 145, the letters, "followed by" and conditions (i) and (ii) of $\tau$; p. 146, conditions (iii) and (iv).
