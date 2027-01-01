# Bounded-tree-width graphs are MSO images of labeled binary trees

**Lemma (Kotek–Veith–Zuleger, Lemma 14, graph case).** Fix a nonnegative integer $k$. There are finitely many unary label predicates, an MSO sentence $\mathrm{dom}$, and a parameterless scalar MSO interpretation $(\delta(x),\varepsilon(x,y))$. The sentence and both formulas use only the label predicates and the binary child relation $s$; their second-order variables range over sets of vertices or, guarded by $s$, over subsets of the child relation. All these data are computable from $k$. The input class consists of the finite rooted trees with edges directed from parent to child, at most two children per vertex, and unary labels satisfying $\mathrm{dom}$ together with the child relation.

For an input tree $T$, the interpretation is defined when $\{a:T\models\delta(a)\}$ is nonempty. This set is the vertex set of the output, with no copying of vertices. On that set, adjacency holds between $a$ and $b$ exactly when $T\models\varepsilon(a,b)$; the output adjacency relation is symmetric and irreflexive. The only free variables of the interpretation formulas are the displayed vertex variables. The defined outputs are, up to isomorphism, exactly the nonempty finite simple graphs of tree-width at most $k$.

Lemma 14 is stated for relational structures. To obtain $\mathrm{dom}$ for simple undirected graphs, conjoin the following condition to the tree-domain sentence of Lemma 14:

$$
\forall x\,\bigl(\delta(x) \to \neg\varepsilon(x,x)\bigr)
\;\land\;
\forall x\,\forall y\,\bigl((\delta(x) \land \delta(y) \land \varepsilon(x,y)) \to \varepsilon(y,x)\bigr).
$$

The first conjunct forbids loops on the output vertices; the second makes adjacency symmetric on those vertices. Thus, whenever the interpretation is defined, the added condition holds exactly when the output is a simple undirected graph.

## Depends on

- [Finite simple graph](../../../../GraphTheory/planar-graphs-and-minors/graph-minors/fin-graph.md)
- [Tree-width at most $k$](../../../../GraphTheory/planar-graphs-and-minors/tree-width/has-treewidth-at-most.md)
- [Monadic second-order logic with one binary relation](monadic-second-order-logic-one-binary-relation.md)

## Sources

- T. Kotek, H. Veith and F. Zuleger, "Monadic second order finite satisfiability and unbounded tree-width", *25th EACSL Annual Conference on Computer Science Logic (CSL 2016)*, LIPIcs 62, article 13, doi:10.4230/LIPIcs.CSL.2016.13; <https://arxiv.org/abs/1505.06622v2>, Section 5, pp. 12–13 (translation schemes); Lemma 12 and its following paragraph, p. 13 (substitution and relativization); footnote 5, p. 13 (scalar, parameterless, non-copying); the paragraph preceding Lemma 14 and Lemma 14, items (1)–(3), (a), (c) and (d), p. 13 (the graph case and the interpretation); and the opening of Appendix 8.2, p. 19 (the binary-tree encoding).
