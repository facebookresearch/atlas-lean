# Well-founded lexicographic comparison on dependent finite supports

Let \(I\) be an index type with a relation \(r\). For each \(i\in I\), let \(A_i\) be a type with zero and a well-founded relation \(s_i\) for which nothing precedes zero. Suppose the index relation defined by $i\ne j$ and $\neg r(i,j)$ is well-founded. Then the lexicographic relation on dependent finitely supported functions is well-founded. For dependent finitely supported functions \(x,y\), with \(x(i),y(i)\in A_i\), it relates \(x\) to \(y\) exactly when some \(j\in I\) satisfies \(s_j(x(j),y(j))\) and the functions agree at every \(i\) with \(r(i,j)\).

## Sources

- Mathlib, [`DFinsupp.Lex.wellFounded`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Data/DFinsupp/WellFounded.lean#L162 "DFinsupp.Lex.wellFounded").
