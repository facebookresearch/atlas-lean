# Injective reductions to nonhalting on input zero

Let $H$ consist of the natural numbers coding partial recursive functions that halt on input $0$, and put $N=\mathbb N\setminus H$. For a predicate $P$ on $\mathbb N$ the following are equivalent:

1. $P\in\Pi_1$ in the arithmetical hierarchy.
2. There is a total computable injection $u:\mathbb N\to\mathbb N$ such that $P(n)$ holds exactly when $u(n)\in N$.

In particular $N$ belongs to $\Pi_1$ but is not recursively enumerable. The target tests a code on input zero, not on its own code number.

## Depends on

- [The arithmetical class $\Pi_n$](arithmetical-hierarchy/is-pi.md)
- [Halting set](turing-reducibility/halting-set.md)

## Proof depends on

- [Σ₁ is the class of recursively enumerable predicates](arithmetical-hierarchy/sigma-one-eq-re.md)
- [A predicate is recognizable iff it one-one reduces to the halting set](completeness-of-the-halting-set/re-pred-iff-one-one-reducible-halting-se.md)
- [The complement of the halting set is not many-one reducible to it](turing-reducibility/not-many-one-reducible-not-halting.md)

## Expansion

Check the coding of the halting set and the input convention in the prerequisites. Complement both sides of the reduction without taking an inverse of the reducing map.

## Sources

The argument uses the linked results on the first arithmetical level and the halting set.
