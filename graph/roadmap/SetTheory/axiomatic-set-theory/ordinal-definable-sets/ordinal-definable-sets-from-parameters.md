# Ordinal definable and hereditarily ordinal definable sets from parameters

Let $s$ be a set. A set $y$ is *ordinal definable from parameters in $s$*, written $y \in \mathrm{OD}(s)$, if there are an ordinal $\alpha$, a formula $\varphi$ of the language of set theory (as a code, an element of the set of formulas) and an assignment $a$ of its free variables other than $v_0$ to elements of $(\alpha \cup s) \cap V_\alpha$ such that

$$y = \{z \in V_\alpha : (V_\alpha, \in) \models \varphi[z, a]\},$$

where $z$ is assigned to $v_0$. A set $x$ is *hereditarily ordinal definable from parameters in $s$*, written $x \in \mathrm{HOD}(s)$, if every element of the transitive closure $\mathrm{TC}(\{x\})$ lies in $\mathrm{OD}(s)$:

$$\mathrm{HOD}(s) = \{x : \mathrm{TC}(\{x\}) \subseteq \mathrm{OD}(s)\}.$$

$\mathrm{OD}(s)$ and $\mathrm{HOD}(s)$ are classes definable from $s$, built from parameters in $\mathrm{Ord} \cup s$ as $\mathrm{OD}$ and $\mathrm{HOD}$ are built from ordinal parameters alone. Every ordinal lies in $\mathrm{HOD}(s)$, and $\mathrm{HOD}(s)$ is transitive.

## Depends on

- [Zermelo–Fraenkel set theory ZF as a first-order theory](../zermelo-fraenkel-axioms/zf-axioms.md)
- [Codes of formulas and internal satisfaction](../transitive-models-and-absoluteness/codes-of-formulas-and-satisfaction.md)
- [The cumulative hierarchy in ZF](../rank-and-the-von-neumann-hierarchy/cumulative-hierarchy.md)
- [Transitive set](../transitive-sets-and-von-neumann-ordinals/transitive-set.md)

## Sources

- Peter Koepke, *Models of Set Theory I*, lecture notes, University of Bonn, summer semester 2013, Section 19, Definition 115 and the remark after it (ordinals belong to $\mathrm{HOD}(s)$, which is transitive), p. 71, <http://www.math.uni-bonn.de/ag/logik/teaching/2013SS/models_of_set_theory_1/Skript.pdf>.
