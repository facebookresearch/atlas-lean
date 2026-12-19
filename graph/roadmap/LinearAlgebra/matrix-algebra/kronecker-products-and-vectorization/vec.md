# Vectorization of a matrix

Let $R$ be a type and let $A$ be a matrix over $R$ with rows indexed by a type $m$ and columns by a type $n$. The
vectorization $\operatorname{vec} A$ is the vector over $R$ indexed by the pairs $(j, i) \in n \times m$, column index
first, with entries

$$(\operatorname{vec} A)_{(j, i)} = A_{ij}.$$

With the pairs ordered lexicographically, $\operatorname{vec} A$ lists the first column of $A$, then the second, and so
on: it stacks the columns of $A$ into one column.
