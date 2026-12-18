# When the spanning-forest ideal of a finite simple graph is Freiman

Let $G$ be a finite simple graph and $K$ a field. Put $S=K[x_e:e\in E(G)]$, with one variable for each **edge**. The cycle matroid $M$ has ground set $E(G)$; a basis is an inclusion-maximal set of edges containing no cycle. Such a set $B$ is the edge set of a spanning forest, consisting of a spanning tree in each connected component. In $S$ form the matroidal ideal

$$
I_M=\left(\prod_{e\in B}x_e : B\text{ is a basis of }M\right).
$$

For a monomial ideal $I$ in $S$, denote its minimal number of generators by $\mu(I)$. Write $\mathfrak m=(x_e:e\in E(G))$. The **fiber cone** and the **analytic spread** are

$$
F(I)=\bigoplus_{q\ge0} I^q/\mathfrak m I^q,\qquad \ell(I)=\dim F(I),
$$

where the powers are ordinary, $I^0=S$, and the dimension is Krull dimension. The fiber cone of $I_M$ is also called the base ring of $M$.

A monomial ideal is *quasi-equigenerated* if there are positive integer weights on the variables for which all minimal monomial generators have the same weighted degree. For such an ideal, put $\ell=\ell(I)$. The generator bound for its square is $\mu(I^2)\ge\ell\,\mu(I)-\binom{\ell}{2}$; **Freiman** means that equality holds. For $I_M$ the generators already have the same ordinary degree, since all bases have the same cardinality.

**Herzog–Hibi–Zhu, Theorem 2.5.** The following three conditions are equivalent:

1. $I_M$ is Freiman, that is, $\mu(I_M^2)=\ell(I_M)\,\mu(I_M)-\binom{\ell(I_M)}{2}$.
2. There is at most one cycle in $G$, counting across all components together.
3. $F(I_M)$ is a polynomial ring over $K$.

## Depends on

- [Finite simple graph](../../../../../GraphTheory/planar-graphs-and-minors/graph-minors/fin-graph.md) specifies the graph convention; connectedness is not required.
- [The unique irredundant monomial generating set](../minimal-generators.md) gives the set counted by $\mu$, both for $I_M$ and for its square.
- [Krull dimension of a commutative semiring](../../../../local-rings/krull-dimension/krull-dimension.md) gives the ring dimension used for $\ell(I)$, not the dimension of a single graded component over $K$.
- [The spanning-forest ideal of a finite simple graph](spanning-forest-ideal.md)

## Proof depends on

- In the direction used in the proof of Theorem 2.5, Lemma 2.6 passes the Freiman property **from a Freiman cycle matroid** to the one obtained by restricting its edge set.
- Lemma 2.7 rules out a Freiman cycle matroid for the union of two cycles that share at most one vertex.
- Lemma 2.8 rules out the obstruction consisting of a cycle and a path joining nonconsecutive vertices of that cycle with its interior off the cycle.
- Using a [Spanning tree](../../../../../GraphTheory/algebraic-graph-theory/spanning-trees-electrical-networks-and-sandpiles/kirchhoff-s-matrix-tree-theorem/is-spanning-tree.md) in each component, the acyclic case gives a single forest monomial and the one-cycle case gives one generator per omitted cycle edge; in the latter case the omissions distinguish all products of a fixed number of generators, giving the polynomial base ring used on p. 13.
- [Generator counts of monomial ideal powers as sumset cardinalities](generator-counts-by-sumsets.md)
- [At most one cycle gives a polynomial base ring](polynomial-base-ring-at-most-one-cycle.md)
- [A polynomial base ring implies the Freiman equality](polynomial-base-ring-implies-freiman.md)

## Expansion

The remaining implication is that the Freiman equality forces at most one cycle in the entire graph. It requires descent of the Freiman property under edge restriction (Lemma 2.6, with the original cycle matroid assumed Freiman), failure of the equality for two cycles sharing at most one vertex (Lemma 2.7), and failure for a cycle with a path between nonconsecutive vertices whose interior lies off the cycle (Lemma 2.8). The graph reduction must account for cycles in separate components and for overlapping cycles, justifying a choice of cycle with nonconsecutive endpoints if an exterior path first joins adjacent vertices. Together with polynomiality implying the Freiman equality, this remaining implication also shows that a polynomial base ring forces at most one cycle.

## Related results

- [Analytic spread as the dimension of the fiber cone](https://github.com/facebookresearch/atlas-lean/blob/cffbd5df087b91b42ec594e3dbb5d6f9b593ddde/graph/roadmap/RingTheory/commutative-rings/products-and-powers-of-ideals/fiber-cones-and-analytic-spread/analytic-spread.md) gives the corresponding definition in a Noetherian local ring. Here the fiber is taken at the variable ideal in the graded polynomial ring.

## Sources

- Jürgen Herzog, Takayuki Hibi and Guangjun Zhu, *The relevance of Freiman’s theorem for combinatorial commutative algebra*, *Mathematische Zeitschrift* **291** (2019), nos. 3–4, 999–1014, DOI `10.1007/s00209-018-2200-4`. Locators for [arXiv:1801.05129v1](https://arxiv.org/pdf/1801.05129v1): generator bound, equality, weights and fiber cone pp. 1–3; cycle matroid and its ideal p. 10; Theorem 2.5 p. 11; Lemmas 2.6–2.8 pp. 11–13; proof of Theorem 2.5 p. 13.
