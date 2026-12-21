# Counting all elements by their conjugacy classes

Let $G$ be a finite group. Write $\mathcal C(G)$ for the set of its conjugacy classes, so the class of $g$ consists of all $hgh^{-1}$ for $h\in G$. The sum $\sum_{C\in\mathcal C(G)}|C|$ equals $|G|$. Each class contributes once, including classes with one element.

Source: Mathlib, [Group.sum_card_conj_classes_eq_card](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/GroupTheory/ClassEquation.lean#L41 "Group.sum_card_conj_classes_eq_card").
