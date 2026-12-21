# Lexicographic comparison of finite-support families

Let $I$ be an index type and let $A_i$ be a type with zero for each $i$ in $I$. Let $r$ be a relation on $I$ and $s_i$ a relation on $A_i$. For dependent finitely supported functions $x,y$ with $x(i),y(i)\in A_i$, $x$ is lexicographically related to $y$ exactly when there is an index $j$ such that $x(d)=y(d)$ for every $d$ with $r(d,j)$ and $s_j(x(j),y(j))$ holds.

## Sources

- Mathlib, [`DFinsupp.Lex`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Data/DFinsupp/Lex.lean#L36 "DFinsupp.Lex").
