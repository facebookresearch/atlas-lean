# Well-founded lexicographic comparison on dependent finite supports

Let \(I\) be an index type with a relation \(r\). For each \(i\in I\), let \(A_i\) be a type with zero and a well-founded relation \(s_i\) for which nothing precedes zero. Suppose the index relation defined by $i\ne j$ and $\neg r(i,j)$ is well-founded. Then the lexicographic relation on dependent finitely supported functions is well-founded. For dependent finitely supported functions \(x,y\), with \(x(i),y(i)\in A_i\), it relates \(x\) to \(y\) exactly when some \(j\in I\) satisfies \(s_j(x(j),y(j))\) and the functions agree at every \(i\) with \(r(i,j)\).

## Idea

No linear ordering of the indices is required. It is the complement of the precedence relation off the diagonal that must be well-founded.

## Statements

- [Well-founded lexicographic comparison on dependent finite supports (`DFinsupp.Lex.wellFounded`)](well-founded-lexicographic-comparison-on-depende.md).
