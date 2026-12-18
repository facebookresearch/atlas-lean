# Kamp's theorem

Over every Dedekind-complete linear order, and in particular over infinite words indexed by the natural numbers, each monadic first-order formula in one free variable is equivalent to a temporal formula built with the strict Until and Since modalities.

**Theorem (Kamp, 1968).** Let $\Sigma$ be a finite set of monadic predicates and consider structures $(T, <, (P)_{P \in \Sigma})$ with $(T, <)$ a Dedekind-complete strict linear order, i.e. every nonempty bounded subset has a supremum and an infimum. For every first-order formula $\varphi(x)$ over $<$ and $\Sigma$ with one free variable $x$ there is a temporal formula $\psi$ built from the predicates of $\Sigma$ with Boolean connectives and the strict binary modalities $\mathrm{Until}$ and $\mathrm{Since}$ such that for every such structure and every $t \in T$, $T \models \varphi(t)$ if and only if $\psi$ holds at $t$. In particular, over $(\mathbb N, <)$ and over $(\mathbb R, <)$, temporal logic with Until and Since is expressively complete for monadic first-order logic.

## Expansion

Rabinovich's proof proceeds by induction on the quantifier depth of $\varphi$, reducing to formulas $\exists y (x < y \wedge \cdots)$ and decomposing the order around the witnesses into intervals; the key lemma shows that the first-order theory of an interval between two given points is determined by finitely many temporal formulas, using Dedekind completeness to define the boundaries of maximal intervals with Until and Since. The converse translation of temporal formulas into first-order formulas is compositional.

Key unstated prerequisites needed before this node is ready for formalization:

- Compositionality of first-order types of linear orders under ordered sums (the Feferman–Vaught theorem for chains)
- Strict Until and Since modalities and their first-order translations

## Depends on

- [First-order logic of order over infinite words](../temporal-specification/first-order-logic-of-order-over-infinite-words.md)

## Proof depends on

- [First-order logic of order over infinite words](../temporal-specification/first-order-logic-of-order-over-infinite-words.md)

## Sources

- A. Rabinovich, "A proof of Kamp's theorem", Logical Methods in Computer Science 10(1) (2014), Paper 14, [doi:10.2168/LMCS-10(1:14)2014](https://doi.org/10.2168/LMCS-10%281:14%292014) (Theorem 2.1 and Section 3).
- J. A. W. Kamp, *Tense Logic and the Theory of Linear Order*, PhD thesis, University of California, Los Angeles (1968) (main theorem).
