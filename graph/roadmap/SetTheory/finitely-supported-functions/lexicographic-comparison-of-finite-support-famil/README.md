# Lexicographic comparison of finite-support families

Given a relation $r$ on indices, a relation $s_i$ on each fibre and a zero in each fibre, $x$ is lexicographically related to $y$ if there is an index $j$ such that $x$ and $y$ agree at every $d$ with $r(d,j)$, and $s_j(x(j),y(j))$ holds.

## Idea

The relations need not already be orders. When they are strict linear orders, a first distinguishing coordinate decides the comparison.

## Statements

- [Lexicographic comparison of finite-support families (`DFinsupp.Lex`)](the-construction-in-detail.md).

## In Mathlib

- [Lexicographic comparison for one fixed value type](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Data/Finsupp/Lex.lean#L34 "Finsupp.Lex").
