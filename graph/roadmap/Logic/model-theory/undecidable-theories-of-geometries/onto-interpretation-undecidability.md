# An interpretation onto the target models transfers undecidability

Let $T$ and $S$ be sets of first-order sentences in finite relational languages $L$ and $M$, respectively, each with finitely many sorts, equality within each sort, and nonempty sorts in every structure. There are no function or constant symbols: when a constant is needed, code it by a unary predicate on its sort and include the axiom that the predicate selects exactly one element. Fix a possibly empty tuple $\bar p$ of distinct $L$ variables of specified sorts and an $L$-formula $\alpha(\bar p)$ specifying admissibility. For each sort $s$ of $M$, choose a nonempty finite list of $L$ sorts, a formula $\delta_s(\bar x;\bar p)$ selecting tuples of that list of sorts, and a formula $E_s(\bar x,\bar y;\bar p)$ on two such tuples. For each relation symbol $R$ of $M$ with argument sorts $s_1,\ldots,s_r$, choose an $L$-formula $\rho_R(\bar x_1,\ldots,\bar x_r;\bar p)$ on tuples of the corresponding sorts. The displayed variables are the only allowed free variables, and different blocks use distinct variables.

Assume every model $A$ of $T$ has an admissible parameter tuple. For every such model and every tuple $\bar a$ satisfying $\alpha$, assume that each domain selected by $\delta_s$ is nonempty, that $E_s$ is an equivalence relation on it, and that each $\rho_R$ is invariant under replacing any selected tuple by an equivalent one. Let $I(A,\bar a)$ be the $M$-structure whose sort $s$ consists of the selected tuples modulo $E_s$ and whose relations are induced by the formulas $\rho_R$. In particular, a predicate coding a constant selects one equivalence class. Assume every $I(A,\bar a)$ models $S$ and every model of $S$ is isomorphic to some $I(A,\bar a)$.

For an $M$-sentence $\theta$, let $\theta^I(\bar p)$ be its translation: replace equality by $E_s$, replace relation atoms by their defining formulas, preserve Boolean connectives, and replace each quantifier over sort $s$ by quantification over a fresh tuple restricted by $\delta_s$. Then

$$
S\models\theta\quad\Longleftrightarrow\quad T\models\forall\bar p\,\bigl(\alpha(\bar p)\to\theta^I(\bar p)\bigr).
$$

For an empty parameter tuple, the outer quantifier block is omitted. Since this translation is computable, if no algorithm decides whether an $M$-sentence follows from $S$, then no algorithm decides whether an $L$-sentence follows from $T$.

## Depends on

- [Decidability by multi-stack machines](../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

None.

## Sources

- J. A. Makowsky, "Can one design a geometry engine? On the (un)decidability of certain affine Euclidean geometries", Annals of Mathematics and Artificial Intelligence 85, 259–291 (2018), doi:10.1007/s10472-018-9610-1; arXiv:1712.07474v3, Section 4.1, Proposition 8 and Lemma 2(iv), pp. 15–16; coordinate constructions and applications in Sections 5.4–5.5 and 6.1–6.2, pp. 20–24.
