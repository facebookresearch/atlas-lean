# Sacks: a minimal degree below the halting problem

There is a minimal Turing degree that is computable from the halting problem.

**Theorem (Sacks, 1961).** Turing degrees are the $\equiv_T$-classes, ordered by $\le_T$, with least element $\mathbf{0}$ (the computable sets), join $\mathbf{a} \vee \mathbf{b}$ the degree of $A \oplus B = \{2n : n \in A\} \cup \{2n+1 : n \in B\}$, and $\mathbf{0}'$ the degree of the halting set $K$; a degree is c.e. if it contains a c.e. set. There is a degree $\mathbf{m}$ with $\mathbf{0} < \mathbf{m} < \mathbf{0}'$ such that no degree lies strictly between $\mathbf{0}$ and $\mathbf{m}$.

## Expansion

The tree construction of Spector's minimal degree needs, at each step, to decide whether a computable tree has an $e$-splitting subtree, which is a question about $\emptyset''$. Sacks's full approximation method instead builds the sequence of trees by a $K$-computable approximation: at each stage one guesses whether splittings exist, extends the current trees accordingly, and changes guesses finitely often for each $e$ in a finite-injury pattern. The limit path is computable from $K$ and has minimal degree. The conclusion strengthens Spector's minimal degree theorem (a minimal degree exists) by bounding the minimal degree strictly below $\mathbf{0}'$; the splitting-tree lemmas are those of Spector's construction.

Key unstated prerequisites needed before this node is ready for formalization:

- Spector's minimal degree construction with $e$-splitting trees
- The full approximation method for building sets computable from $K$
- Finite-injury arguments

## Depends on

- [Turing degree of a predicate](../turing-degrees-and-the-turing-jump/turing-degree-of.md)
- [Halting set](../turing-reducibility/halting-set.md)
- [The Turing jump](../turing-degrees-and-the-turing-jump/jump.md)

## Proof depends on

- [Turing degree of a predicate](../turing-degrees-and-the-turing-jump/turing-degree-of.md)
- [Halting set](../turing-reducibility/halting-set.md)
- [The Turing jump](../turing-degrees-and-the-turing-jump/jump.md)
- [Spector's minimal degree theorem](spector-minimal-turing-degree.md)

## Sources

- G. E. Sacks, "A minimal degree less than 0′", *Bulletin of the American Mathematical Society* 67 (1961), 416–419, [https://doi.org/10.1090/S0002-9904-1961-10652-6](https://doi.org/10.1090/S0002-9904-1961-10652-6) (main theorem).
