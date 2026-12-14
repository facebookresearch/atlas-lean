# Logic of subintervals

The logic of subintervals is the fragment of Halpern and Shoham's modal logic of time intervals whose only modality is ⟨D⟩, "during": ⟨D⟩φ holds on an interval if φ holds on some proper subinterval.

**Definition.** Let $(D, \le)$ be a linear order. An *interval* over $D$ is a pair $[a, b]$ with $a, b \in D$ and $a \le b$; $I(D)$ is the set of all intervals, including singletons $[a,a]$. For a set $\mathrm{Var}$ of propositional variables (finite in the source), a *labeling* is a function $\gamma : I(D) \to \mathcal P(\mathrm{Var})$, and $M = (I(D), \gamma)$ is a [*model*](model.md). [Formulas](formula-2.md) are

$$
\varphi ::= v \mid \neg\varphi \mid \varphi \wedge \varphi \mid \langle D\rangle\varphi \qquad (v \in \mathrm{Var}),
$$

with $M, [a, b] \models v$ iff $v \in \gamma([a, b])$, $M,[a,b]\models\neg\varphi$ iff $M,[a,b]\not\models\varphi$, and $M,[a,b]\models\varphi\wedge\psi$ iff both [formulas](../../modal-logic/kripke-semantics/formula.md) hold at $[a,b]$. Also, $M, [a, b] \models \langle D\rangle\varphi$ iff $M, [a', b'] \models \varphi$ for some interval $[a', b'] \neq [a, b]$ with $a \le a'$ and $b' \le b$, a [proper subinterval](is-proper-subinterval.md), which may share one endpoint with $[a, b]$. A formula is [*satisfiable in a class*](satisfiable-in.md) $\mathcal D$ of orders if $M, [a, b] \models \varphi$ for some $(D, \le) \in \mathcal D$, some labeling $\gamma$ of $I(D)$ and some initial interval $[a, b]$. An order is [*discrete*](is-discrete-2.md) if for every $a<b$ in $D$ there are $a',b'\in D$ with $a < a'$, $b' < b$ and nothing strictly between $a$ and $a'$ or between $b'$ and $b$.

This fragment uses only the proper-subinterval modality $\langle D\rangle$, with $[D]\varphi = \neg\langle D\rangle\neg\varphi$.

## Remarks

Since $\langle D\rangle$ looks only inside the current interval, the truth of a formula on $[a, b]$ depends only on the labeling of the subintervals of $[a, b]$; over a finite order the intervals form a directed acyclic graph. Number the elements in increasing order, so endpoints can be written as integer ranks. An interval $[a,b]$ of ranks with $a<b$ then has two immediate proper subintervals, $[a+1,b]$ and $[a,b-1]$. Intervals $[a, a]$ of length $0$ have no proper subintervals.

## Sources

- J. Marcinkowski and J. Michaliszyn, "The Ultimate Undecidability Result for the Halpern–Shoham Logic", in *2011 IEEE 26th Annual Symposium on Logic in Computer Science (LICS 2011)*, IEEE, 2011, pp. 377–386, <https://doi.org/10.1109/LICS.2011.21>; locators follow arXiv:1010.4529v1 ("The Last Paper on the Halpern–Shoham Interval Temporal Logic"), <https://arxiv.org/abs/1010.4529v1>: Section 2 (Preliminaries: intervals, labelings, the semantics of $\langle D\rangle$, satisfiability in a class of orders, discreteness) and the introduction.
- J. Y. Halpern and Y. Shoham, "A propositional modal logic of time intervals", *Journal of the ACM* 38(4):935–962, 1991, <https://doi.org/10.1145/115234.115351>: Halpern–Shoham logic, as recalled in the introduction of the first source.
