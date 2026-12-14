# Simon's factorization forest theorem

For every morphism from finite words onto a finite semigroup, every word admits a Ramseyan factorization tree whose height is bounded in terms of the size of the semigroup alone.

**Theorem (Simon, 1990).** Let $\varphi : \Sigma^{+} \to S$ be a morphism from the free semigroup over a finite alphabet onto a finite semigroup $S$. A *Ramseyan factorization tree* of $w \in \Sigma^{+}$ is a finite ordered tree whose nodes are labelled by nonempty words, whose root is labelled $w$, whose leaves are labelled by single letters, and in which every internal node labelled $u$ has children labelled $u_1, \dots, u_k$ with $u = u_1 \cdots u_k$ and either $k = 2$, or $k \ge 3$ and $\varphi(u_1) = \cdots = \varphi(u_k) = e$ for an idempotent $e = e^2$ of $S$. There is a function $h : \mathbb{N} \to \mathbb{N}$ such that every $w \in \Sigma^{+}$ has a Ramseyan factorization tree of height at most $h(|S|)$.

## Expansion

The proof proceeds by induction along Green's $\mathcal{J}$-order of $S$. One shows that words whose images lie in a fixed regular $\mathcal{J}$-class can be factored using the structure of that class as a Rees matrix semigroup over a group: within an $\mathcal{H}$-class that is a group, an inner induction on the group (or on idempotents) produces idempotent factorizations, and words passing below a $\mathcal{J}$-class are cut at the positions where the image drops, contributing a bounded number of binary levels. Combining the levels gives a height bound depending only on $|S|$.

Key unstated prerequisites needed before this node is ready for formalization:

- Green's relations on finite semigroups and the structure of regular $\mathcal{J}$-classes
- Groups as maximal subgroups ($\mathcal{H}$-classes of idempotents)
- Syntactic morphisms of regular languages

## Depends on

- [The $\mathcal{H}$-class of an idempotent of a finite semigroup is a group](../../automaton-minimization-and-algebraic-theory/green-s-relations/greens-h-class-idempotent-is-group.md)
- [Syntactic monoid](../../automaton-minimization-and-algebraic-theory/syntactic-monoid/syntactic-monoid.md)

## Proof depends on

- [The $\mathcal{H}$-class of an idempotent of a finite semigroup is a group](../../automaton-minimization-and-algebraic-theory/green-s-relations/greens-h-class-idempotent-is-group.md)
- [Syntactic monoid](../../automaton-minimization-and-algebraic-theory/syntactic-monoid/syntactic-monoid.md)

## Sources

- I. Simon, "Factorization forests of finite height", *Theoretical Computer Science* 72 (1990), 65–94, [https://doi.org/10.1016/0304-3975(90)90047-L](https://doi.org/10.1016/0304-3975(90)90047-L) (main theorem).
