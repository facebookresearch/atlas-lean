# Spector–Gandy theorem

A set of natural numbers is $\Pi^1_1$ exactly when it is defined by an existential quantifier over hyperarithmetical sets applied to an arithmetical relation.

**Theorem (Spector, 1960; Gandy, 1960).** A set $S \subseteq \mathbb{N}$ is $\Pi^1_1$ if and only if there is an arithmetical relation $R \subseteq \mathbb{N} \times 2^{\mathbb{N}}$ such that for every $n \in \mathbb{N}$, $n \in S$ holds exactly when there is a hyperarithmetical set $X$ with $R(n, X)$.

$$
n \in S \iff (\exists X \in \mathrm{HYP})\, R(n, X).
$$

## Expansion

For the backward direction, membership $X \in \mathrm{HYP}$ is $\Pi^1_1$ uniformly in a code (a notation $a \in \mathcal{O}$ and an index for $X$ computable from $H_a$), so the existential quantifier over $\mathrm{HYP}$ becomes a number quantifier in front of a $\Pi^1_1$ condition. For the forward direction, a $\Pi^1_1$ set is many-one reducible to Kleene's $\mathcal{O}$ (the $\Pi^1_1$-completeness of $\mathcal{O}$, used only in this direction), and $a \in \mathcal{O}$ holds iff there is a hyperarithmetical set witnessing an arithmetical comparison with the hierarchy of $H$-sets (using the Gandy basis theorem or Spector's analysis of $\Pi^1_1$ well-orderings).

Key unstated prerequisites needed before this node is ready for formalization:

- The hyperarithmetical hierarchy $(H_a)_{a \in \mathcal{O}}$ and Kleene's notation system $\mathcal{O}$
- $\Pi^1_1$-completeness of $\mathcal{O}$
- Uniform $\Pi^1_1$ definability of hyperarithmetical sets via notations

## Depends on

- [Analytical hierarchy](../analytical-hierarchy/analytical-hierarchy.md)
- [Kleene's theorem: the $\Delta^1_1$ sets are the hyperarithmetical sets](../../computability/hyperarithmetical-sets-are-the-delta-1-1-sets.md)
- [The analytical class Σ¹₁ and Σ¹₁-hardness under many-one reductions](../analytical-class-sigma-1-1.md)

## Proof depends on

- [Analytical hierarchy](../analytical-hierarchy/analytical-hierarchy.md)
- [Kleene's theorem: the $\Delta^1_1$ sets are the hyperarithmetical sets](../../computability/hyperarithmetical-sets-are-the-delta-1-1-sets.md)
- [The analytical class Σ¹₁ and Σ¹₁-hardness under many-one reductions](../analytical-class-sigma-1-1.md)
- [Kleene's ordinal notation set $\mathcal{O}$ is $\Pi^1_1$-complete](kleene-o-is-pi11-complete.md)

## Sources

- C. Spector, "Hyperarithmetical quantifiers", *Fundamenta Mathematicae* 48 (1960), 313–320, [https://doi.org/10.4064/fm-48-3-313-320](https://doi.org/10.4064/fm-48-3-313-320) (main theorem).
- G. E. Sacks, *Higher Recursion Theory*, Perspectives in Mathematical Logic, Springer, 1990, [https://doi.org/10.1007/978-3-662-12013-2](https://doi.org/10.1007/978-3-662-12013-2) (the Spector–Gandy theorem, Part A).
