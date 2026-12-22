# Finite generation by descent

Let $G$ be a group and $f:G\to G$ a homomorphism with $f(U)\subseteq U$ for every subgroup $U$ of $G$. Suppose there is a finite set $S\subseteq G$ such that every element of $G$ has the form $s f(y)$ for some $s\in S$ and $y\in G$. Let $h:G\to\mathbb R$ have finite sublevel sets: for every real $B$ only finitely many $x$ satisfy $h(x)\le B$. Suppose real numbers $a,b,c$ satisfy $0\le a<b$ and

$$
h(x)\le a\,h(sx)+c\quad(s\in S,\ x\in G),\qquad b\,h(x)-c\le h(f(x))\quad(x\in G).
$$

Then a finite set generates $G$ as a group.

## Idea

Start with $S$ and all elements below a fixed height bound. If these miss part of the group, take a missing element of least height and write it as $s f(y)$. The height estimates force $y$ lower once the bound is large enough. But if $y$ belongs to the generated subgroup, then so do $f(y)$ and $s f(y)$.

## Statements

- [A height criterion for finite generation](a-height-criterion-for-finite-generation.md) — `Group.fg_of_descent` is the main statement.
