# Counting commuting pairs by conjugacy classes

For any group $G$, let $Q=\{(a,b)\in G\times G:ab=ba\}$. Let $\mathcal C$ be the set of conjugacy classes: the class of $g\in G$ consists of $hgh^{-1}$ as $h$ ranges over $G$. Put $N(X)=|X|$ for finite sets and $N(X)=0$ for infinite sets. Then $N(Q)=N(\mathcal C)\,N(G)$. This is a natural-number identity even for infinite $G$, not a statement about infinite cardinal multiplication.

## Idea

Fix the first entry of an ordered pair. Its possible partners are exactly the elements fixing it under conjugation. For a finite group, counting these fixed points over the action yields one group-order contribution per orbit.

Source: Mathlib, [card_comm_eq_card_conjClasses_mul_card](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/GroupTheory/GroupAction/CardCommute.lean#L77 "card_comm_eq_card_conjClasses_mul_card").

## Statements

- [The number of commuting pairs in a group](ordered-commuting-pairs.md) — `card_comm_eq_card_conjClasses_mul_card`.
