# Definable subsets of HOD(s) with ordinal definable parameters lie in HOD(s)

Let $s$ be a set, let $\varphi(v_1, \dots, v_n)$ be a formula of the language of set theory, and let $x_1, \dots, x_{n-1} \in \mathrm{OD}(s)$. Suppose $z$ is the unique set defined by $\varphi$ from $x_1, \dots, x_{n-1}$,

$$\forall v_n\,\big(v_n = z \leftrightarrow \varphi(x_1, \dots, x_{n-1}, v_n)\big),$$

and $z \subseteq \mathrm{HOD}(s)$. Then $z \in \mathrm{HOD}(s)$.

Since $\mathrm{TC}(\{z\}) = \{z\} \cup \mathrm{TC}(z)$ and $\mathrm{TC}(z) \subseteq \mathrm{HOD}(s)$, it suffices to show $z \in \mathrm{OD}(s)$: the definitions of $x_1, \dots, x_{n-1}$ over levels $V_{\alpha_i}$ are combined into one definition of $z$ over a single level $V_\alpha$, with $\alpha$ a limit ordinal above all $\alpha_i$ for which $\varphi$ is $V_\alpha$-absolute.

## Depends on

- [Ordinal definable and hereditarily ordinal definable sets from parameters](ordinal-definable-sets-from-parameters.md)

## Proof depends on

- [Lévy reflection theorem](../transitive-models-and-absoluteness/reflection-theorem.md)
- [The cumulative hierarchy in ZF](../rank-and-the-von-neumann-hierarchy/cumulative-hierarchy.md)

## Sources

- Peter Koepke, *Models of Set Theory I*, lecture notes, University of Bonn, summer semester 2013, Section 19, Lemma 116 and its proof, pp. 71–72, <http://www.math.uni-bonn.de/ag/logik/teaching/2013SS/models_of_set_theory_1/Skript.pdf>.
