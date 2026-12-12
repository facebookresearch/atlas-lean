# Nested data sets

A rooted tree $\langle D,\operatorname{pred}\rangle$ has a predecessor map defined at every node except its root,
and every node has a unique path to the root. The root has level $1$, and a node $d$ has level $i$ when
$\operatorname{pred}^{i-1}(d)$ is the root. A tree has level $l$ when $l \ge 1$ is the least bound on the levels of
its nodes.

A *nested data set of level $l$* is a forest of infinitely many rooted trees of level $l$ that is full: every node
whose level is less than $l$ has infinitely many children.

## Depends on

None.

## Proof depends on

None.

## Sources

- C. Cotton-Barratt, A. S. Murawski and C.-H. L. Ong, "Weak and Nested Class Memory Automata", in *Language and Automata Theory and Applications (LATA 2015)*, Lecture Notes in Computer Science 8977, pp. 188–199, 2015, doi:[10.1007/978-3-319-15579-1_14](https://doi.org/10.1007/978-3-319-15579-1_14). Read in arXiv:1409.1136v2 ([arXiv](https://arxiv.org/abs/1409.1136v2)), Definition 6.
