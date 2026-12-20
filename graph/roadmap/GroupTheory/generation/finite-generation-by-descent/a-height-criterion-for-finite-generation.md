# A height criterion for finite generation

Let $G$ be a group and $f:G\to G$ a homomorphism with $f(U)\subseteq U$ for every subgroup $U$ of $G$. Suppose there is a finite set $S\subseteq G$ such that every element of $G$ has the form $s f(y)$ for some $s\in S$ and $y\in G$. Let $h:G\to\mathbb R$ have finite sublevel sets: for every real $B$ only finitely many $x$ satisfy $h(x)\le B$. Suppose real numbers $a,b,c$ satisfy $0\le a<b$ and

$$
h(x)\le a\,h(sx)+c\quad(s\in S,\ x\in G),\qquad b\,h(x)-c\le h(f(x))\quad(x\in G).
$$

Then a finite set generates $G$ as a group.

Source: Mathlib, [`Group.fg_of_descent`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/GroupTheory/Descent.lean#L67 "Group.fg_of_descent").
