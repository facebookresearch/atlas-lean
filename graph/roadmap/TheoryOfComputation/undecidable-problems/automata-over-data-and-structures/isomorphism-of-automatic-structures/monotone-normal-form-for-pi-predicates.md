# Monotone normal form for Π⁰₂ₙ₋₃ predicates

A $\Pi^0_{2n-3}$ predicate unfolds into a chain of predicates, each two quantifier levels lower than the one before, in which the first variable of each new pair is monotone: once a value of it has no witness, no larger value has one.

**Theorem.** Write $\mathbb N_+ = \{1, 2, 3, \dots\}$; predicates on tuples of positive integers are placed in the arithmetical hierarchy through a fixed effective coding of tuples by natural numbers. Let $n \ge 2$ and let $P_n \subseteq \mathbb N_+$ be a predicate in the class [$\Pi^0_{2n-3}$](../../../degrees-and-hierarchies/arithmetical-hierarchy/is-pi.md). Then there is a family $(P_i)_{2 \le i \lt n}$ of predicates $P_i \subseteq \mathbb N_+^{2n-2i+1}$, each $P_i$ in $\Pi^0_{2i-3}$, such that for every $i$ with $2 \le i \lt n$ and every $\bar c \in \mathbb N_+^{2n-2i-1}$:

1. $P_{i+1}(\bar c)$ holds if and only if for every $x \in \mathbb N_+$ there is $y \in \mathbb N_+$ with $P_i(\bar c, x, y)$;
2. for every $x \in \mathbb N_+$, if $P_i(\bar c, x, y)$ fails for every $y \in \mathbb N_+$, then $P_i(\bar c, x', y)$ fails for every $x' \ge x$ and every $y \in \mathbb N_+$.

For $n = 2$ there is nothing to construct.

## Depends on

- [Arithmetical class $\Pi_n$](../../../degrees-and-hierarchies/arithmetical-hierarchy/is-pi.md)
- [The arithmetical class $\Sigma_n$](../../../degrees-and-hierarchies/arithmetical-hierarchy/is-sigma.md)

## Proof depends on

- [Bounded universal quantification preserves the classes Σₘ and Πₘ](../../../degrees-and-hierarchies/arithmetical-hierarchy/bounded-universal-quantification-preserves-sigma-and-pi.md): $\varphi$ is again in $\Sigma^0_{2i-2}$.
- [The hierarchy is closed under computable precomposition](../../../degrees-and-hierarchies/arithmetical-hierarchy/comp-closure.md): changing between effective codings of tuples, and shifting $\mathbb N_+$ to $\mathbb N$, preserves each class.
- The effective coding of tuples of positive integers by natural numbers and its inverse are computable (plain text), as are successor and predecessor on $\mathbb N$ (Mathlib, `Computable.succ`, `Computable.pred`).

## Expansion

- Formalize the monotone normal form for $\Pi^0_{2n-3}$ predicates.

## Sources

- D. Kuske, J. Liu and M. Lohrey, "The Isomorphism Problem on Classes of Automatic Structures", in *Proceedings of the 25th Annual IEEE Symposium on Logic in Computer Science (LICS 2010)*, IEEE Computer Society, 2010, pp. 160–169, doi:[10.1109/LICS.2010.10](https://doi.org/10.1109/LICS.2010.10); read as arXiv:1001.2086v1, whose numbering is used here: Section 2, p. 2 (the arithmetical hierarchy, and its use for words through an effective coding by natural numbers), and Section 4, pp. 7–8 (Lemma 8, stated with all quantifiers over $\mathbb N_+$, and its proof, equations (2) to (4), which cite Soare's *Recursively Enumerable Sets and Degrees*, p. 61, for the bounded quantifier).
