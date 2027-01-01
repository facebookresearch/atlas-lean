# Finite multisets over a well-quasi-order are well-quasi-ordered

Let $\le$ be a reflexive and transitive relation on a set $X$ that is [well-quasi-ordered](well-quasi-orders-and-partially-well-ordered-set.md). For finite multisets $A,B$ of elements of $X$ write $A\sqsubseteq B$ if there is an injective map $\varphi$ from the elements of $A$ to the elements of $B$, both counted with multiplicity, such that $a\le\varphi(a)$ for every element $a$ of $A$. Then $\sqsubseteq$ is reflexive, transitive and well-quasi-ordered on the finite multisets.

## Depends on

- [Well-quasi-ordered relations](well-quasi-orders-and-partially-well-ordered-set.md)

## Proof depends on

- Higman's lemma for finite words over a well-quasi-order (`Set.PartiallyWellOrderedOn.partiallyWellOrderedOn_sublistForall₂` in Mathlib)

## Expansion

The statement follows from Higman's lemma for lists of the elements of the multisets; no further steps need pages.

## Sources

- G. Higman, *Ordering by divisibility in abstract algebras*, Proceedings of the London Mathematical Society (3) 2 (1952), 326–336 (not read; unverified), for finite words over a well-quasi-order.

The statement in this form and its proof are derived here.
