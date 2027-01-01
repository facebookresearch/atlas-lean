# Containment of constant-free Datalog queries

A containment test compares the answers of two queries on the **same** input. The finite and unrestricted tests differ in which inputs they quantify over.

**Definition.** An instance is a triple $(\sigma,q_1,q_2)$, where $\sigma$ is a finite set of relation symbols with specified arities and $q_1,q_2$ are [constant-free Datalog queries](datalog-queries-on-arbitrary-structures.md) over $\sigma$. Their designated output relations must have the same arity $k\ge 0$. Each answer is the union of the stages for its output relation in the cyclic computation of its program.

For a class $K$ of $\sigma$-structures, write $q_1\subseteq_K q_2$ if

$$
\forall \mathcal A\in K,\qquad q_1(\mathcal A)\subseteq q_2(\mathcal A).
$$

For $k=0$ the only possible tuple is the empty tuple, so the test is implication between Boolean answers. Write $\mathrm{fin}$ for the class of all finite $\sigma$-structures and $\mathrm{all}$ for all $\sigma$-structures, including infinite ones.

**Coding convention.** Use variables $x_0,x_1,\ldots$ and a fixed supply of infinitely many relation symbols of each arity. Fix a coding of instances by natural numbers for which encoding, recognizing valid codes and recovering their triples are computable. For $K=\mathrm{fin},\mathrm{all}$, let $C_K$ be the set of codes of instances satisfying $q_1\subseteq_K q_2$, using the vocabulary of each instance. Invalid codes belong to neither set.

## Depends on

- [Constant-free Datalog queries on arbitrary structures](datalog-queries-on-arbitrary-structures.md)

## Proof depends on

None.

## Sources

- M. Y. Vardi, [*A Theory of Regular Queries*](https://www.cs.rice.edu/~vardi/papers/pods16.pdf), PODS 2016, §§2.2–2.3 (author PDF, p. 3): variable-only atoms, a designated intensional predicate and containment by answer inclusion.
- B. ten Cate and L. Segoufin, [*Unary negation*](https://arxiv.org/abs/1309.2069v2), Logical Methods in Computer Science 9(3:25), 2013, §2, p. 3 and proof of Theorem 7.2, p. 44: relational schemas and the two classes of structures.
- M. Grohe and G. Schwandtner, [*The Complexity of Datalog on Linear Orders*](https://arxiv.org/abs/0902.1179v2), Logical Methods in Computer Science 5(1:4), 2009, §2.1, pp. 2–3, including footnote 2: cyclic evaluation and nullary relations. The numbering and coding are conventions for the decision problems, not choices made in these papers.
