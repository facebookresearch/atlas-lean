# Kleene's ordinal notation set $\mathcal{O}$ is $\Pi^1_1$-complete

Kleene's set of notations for computable ordinals is a complete $\Pi^1_1$ set: every $\Pi^1_1$ set of natural numbers many-one reduces to it.

**Theorem (Kleene, 1955).** Let $\mathcal{O} \subseteq \mathbb{N}$ be Kleene's system of notations for computable ordinals ($1 \in \mathcal{O}$; if $a \in \mathcal{O}$ then $2^a \in \mathcal{O}$; if $\varphi_e$ is total with values in $\mathcal{O}$ increasing in the associated order $<_{\mathcal{O}}$, then $3 \cdot 5^e \in \mathcal{O}$). Then $\mathcal{O}$ is $\Pi^1_1$, and for every $\Pi^1_1$ set $S \subseteq \mathbb{N}$ there is a total computable $f$ with $n \in S \iff f(n) \in \mathcal{O}$ for all $n$.

## Expansion

$\mathcal{O}$ is the least set closed under the three clauses, which is a $\Pi^1_1$ inductive definition. For completeness, use the normal form for $\Pi^1_1$ sets: $n \in S$ iff a computable tree $T_n \subseteq \mathbb{N}^{<\mathbb{N}}$ is well-founded. Then, by the recursion theorem, define computably a notation candidate $f(n)$ by effective transfinite recursion along the Kleene–Brouwer order of $T_n$ (taking limits at branching nodes), so that $f(n) \in \mathcal{O}$ exactly when $T_n$ has no infinite path.

Key unstated prerequisites needed before this node is ready for formalization:

- Kleene's normal form: $\Pi^1_1$ sets as sets of indices of well-founded computable trees
- The Kleene–Brouwer ordering of a tree
- Effective transfinite recursion via the recursion theorem

## Depends on

- [Analytical hierarchy](../analytical-hierarchy/analytical-hierarchy.md)
- [The analytical class Σ¹₁ and Σ¹₁-hardness under many-one reductions](../analytical-class-sigma-1-1.md)
- [Kleene's theorem: the $\Delta^1_1$ sets are the hyperarithmetical sets](../../computability/hyperarithmetical-sets-are-the-delta-1-1-sets.md)

## Proof depends on

- [Analytical hierarchy](../analytical-hierarchy/analytical-hierarchy.md)
- [The analytical class Σ¹₁ and Σ¹₁-hardness under many-one reductions](../analytical-class-sigma-1-1.md)
- [Kleene's theorem: the $\Delta^1_1$ sets are the hyperarithmetical sets](../../computability/hyperarithmetical-sets-are-the-delta-1-1-sets.md)
- [A quine](../../computability/kleene-s-recursion-theorem/exists-quine.md)

## Sources

- S. C. Kleene, "On the forms of the predicates in the theory of constructive ordinals (second paper)", *American Journal of Mathematics* 77 (1955), 405–428, [https://doi.org/10.2307/2372632](https://doi.org/10.2307/2372632) (completeness of $\mathcal{O}$ for $\Pi^1_1$).
