# The class equation

Let $G$ be a finite group. Write $\mathcal C(G)$ for the set of its conjugacy classes, so the class of $g$ consists of all $hgh^{-1}$ for $h\in G$. Let $Z(G)$ consist of the elements that commute with every element of $G$. Then the size of the centre plus the sizes of all classes with more than one element equals the order of the group:

$$
|Z(G)|+\sum_{\substack{C\in\mathcal C(G)\\ |C|>1}}|C|=|G|.
$$

If every class is a singleton, the sum is empty and is zero.

## Idea

Each element belongs to one conjugacy class. A class contributes a single element precisely when its representative commutes with the whole group. Collecting those singleton contributions gives the centre term.

Source: Mathlib, [Group.nat_card_center_add_sum_card_noncenter_eq_card](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/GroupTheory/ClassEquation.lean#L50 "Group.nat_card_center_add_sum_card_noncenter_eq_card").

## Statements

- [Separating the centre in the conjugacy-class count](centre-and-other-classes.md) — `Group.nat_card_center_add_sum_card_noncenter_eq_card`.
- [Counting all elements by their conjugacy classes](sum-of-class-sizes.md) — gives the partition count before the singleton classes are separated.
