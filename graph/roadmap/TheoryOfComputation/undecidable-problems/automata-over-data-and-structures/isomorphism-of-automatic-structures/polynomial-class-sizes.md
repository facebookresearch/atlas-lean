# Realizing a polynomial range by equivalence-class sizes

Given a nonzero polynomial $p\in\mathbb N[x_1,\ldots,x_k]$ with $k\ge1$, one can compute an automatic presentation of an equivalence structure $\mathcal E(p)$ whose set of class sizes is exactly

$$
\{p(c_1,\ldots,c_k):c_1,\ldots,c_k\in\{1,2,3,\ldots\}\}.
$$

In particular every class is finite. The statement specifies which sizes occur, not how many classes have each size.

## Proof sketch

Use the automaton with $p(\mathbf c)$ accepting runs on the padded unary encoding of $\mathbf c$. The domain of $\mathcal E(p)$ consists of its accepting runs on nonempty input words, written as words of transitions. Two runs are equivalent exactly when they read the same input. The class over the encoding of $\mathbf c$ therefore has $p(\mathbf c)$ elements, and the automaton accepts no other inputs.

## Depends on

- [Automatic structures and presentations](automatic-structure.md)
- [Equivalence relation](../../../../Order/ordered-sets/equivalence-relation.md)

## Proof depends on

- [Polynomial values as numbers of accepting runs](polynomial-accepting-run-counts.md)
- [Recognizing accepting runs as words of transitions](accepting-runs-as-transition-words.md)

## Sources

- D. Kuske, J. Liu and M. Lohrey, [*The Isomorphism Problem on Classes of Automatic Structures with Transitive Relations*](https://doi.org/10.1090/S0002-9947-2013-05766-2), *Transactions of the American Mathematical Society* 365 (2013), §3, construction of $\mathcal E(p)$ immediately after the polynomial run-count lemma. See also [arXiv:1001.2086v1](https://arxiv.org/abs/1001.2086v1), §3, construction following Lemma 3.
