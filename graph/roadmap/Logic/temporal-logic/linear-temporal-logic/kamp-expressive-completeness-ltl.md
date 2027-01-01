# Kamp's theorem

Over every Dedekind-complete linear order, and in particular over infinite words indexed by the natural numbers, each monadic first-order formula in one free variable is equivalent to a temporal formula built with the strict Until and Since modalities.

**Theorem (Kamp, 1968).** Let $\Sigma$ be a finite set of monadic predicates and consider structures $(T, <, (P)_{P \in \Sigma})$ with $(T, <)$ a Dedekind-complete strict linear order, i.e. every nonempty bounded subset has a supremum and an infimum. For every first-order formula $\varphi(x)$ over $<$ and $\Sigma$ with one free variable $x$ there is a temporal formula $\psi$ built from the predicates of $\Sigma$ with Boolean connectives and the strict binary modalities $\mathrm{Until}$ and $\mathrm{Since}$ such that for every such structure and every $t \in T$, $T \models \varphi(t)$ if and only if $\psi$ holds at $t$. In particular, over $(\mathbb N, <)$ and over $(\mathbb R, <)$, temporal logic with Until and Since is expressively complete for monadic first-order logic.

## Expansion

Rabinovich's proof proceeds by structural induction on first-order formulas, with any number of free variables. Expand each structure by a predicate for every temporal formula over $\Sigma$. A *decomposition formula* says that there are points $x_0 < x_1 < \dots < x_n$, with the values of the free variables among them, such that a given quantifier-free condition in one variable holds at each $x_j$, and another one throughout each of the open intervals before $x_0$, between $x_{j-1}$ and $x_j$, and after $x_n$. Over Dedekind-complete orders every first-order formula is equivalent to a disjunction of decomposition formulas in the expanded language. This is clear for atomic formulas and passes easily through disjunction, conjunction and existential quantification. The key step is closure under negation; it uses Dedekind completeness, which provides the points where a condition begins or ceases to hold. Finally, a decomposition formula with one free variable is translated into nested Until and Since formulas.

The points $x_j$ thus cut the order into finitely many intervals, each with a condition in one variable. It is not true that finitely many temporal formulas determine the whole first-order theory of an interval: the intervals of $\mathbb N$ with different finite numbers of points have different theories, and only at a fixed quantifier depth are there finitely many types of intervals. The converse translation of temporal formulas into first-order formulas is compositional.

Key unstated prerequisites needed before this node is ready for formalization:

- Decomposition formulas over Dedekind-complete orders and their closure under negation; or, for a proof by composition, compositionality of first-order types of fixed quantifier depth under ordered sums (the Feferman–Vaught theorem for chains)
- Strict Until and Since modalities and their first-order translations

## Depends on

- [First-order logic of order over infinite words](../temporal-specification/first-order-logic-of-order-over-infinite-words.md)

## Proof depends on

- [First-order logic of order over infinite words](../temporal-specification/first-order-logic-of-order-over-infinite-words.md)

## Sources

- A. Rabinovich, "A proof of Kamp's theorem", Logical Methods in Computer Science 10(1) (2014), Paper 14, [doi:10.2168/LMCS-10(1:14)2014](https://doi.org/10.2168/LMCS-10%281:14%292014) (Theorem 2.1 and Sections 3–5).
- J. A. W. Kamp, *Tense Logic and the Theory of Linear Order*, PhD thesis, University of California, Los Angeles (1968) (main theorem).
