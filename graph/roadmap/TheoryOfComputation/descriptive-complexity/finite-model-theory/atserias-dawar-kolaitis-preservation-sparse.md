# Atserias–Dawar–Kolaitis preservation under homomorphisms on sparse classes

On classes of finite structures closed under substructures and disjoint unions that have bounded degree, bounded tree-width or an excluded minor, every first-order sentence preserved under homomorphisms on the class is equivalent there to a union of conjunctive queries.

**Theorem (Atserias, Dawar and Kolaitis, 2006).** Let $\sigma$ be a finite relational vocabulary. A $\sigma$-structure $\mathfrak B$ is a *substructure* of $\mathfrak A$ if $B \subseteq A$ and $R^{\mathfrak B} \subseteq R^{\mathfrak A}$ for every $R \in \sigma$ (not necessarily induced). Let $\mathcal C$ be a class of finite $\sigma$-structures closed under substructures and disjoint unions, and suppose that either (a) the Gaifman graphs of the structures in $\mathcal C$ have maximum degree at most $k$ for a fixed $k$, or (b) they have tree-width less than $k$ for a fixed $k$, or (c) there is a graph $H$ that is a minor of no Gaifman graph of a structure in $\mathcal C$. Then every first-order sentence $\varphi$ that is preserved under homomorphisms on $\mathcal C$ (if $\mathfrak A, \mathfrak B \in \mathcal C$, $\mathfrak A \models \varphi$ and there is a homomorphism $\mathfrak A \to \mathfrak B$, then $\mathfrak B \models \varphi$) is equivalent on $\mathcal C$ to an existential-positive first-order sentence, i.e. to a finite disjunction of Boolean conjunctive queries. Case (b) is a special case of (c), because graphs of tree-width less than $k$ exclude $K_{k+1}$ as a minor; the converse fails, since planar graphs exclude $K_5$ as a minor but have unbounded tree-width. Case (a) is not a special case of (c), since graphs of maximum degree $3$ can have $K_k$ as a minor for every $k$.

## Expansion

The proof combines three ingredients, as in the source. A structure $\mathfrak A \in \mathcal C$ is a *minimal model* of $\varphi$ in $\mathcal C$ if $\mathfrak A \models \varphi$ and no proper substructure of $\mathfrak A$ in $\mathcal C$ satisfies $\varphi$. For a graph $G$, a set $S$ of vertices is *$d$-scattered* if the $d$-neighbourhoods of distinct elements of $S$ are disjoint, and $G - Z$ denotes $G$ with the vertex set $Z$ removed.

*Step 1 (minimal models).* For $\mathcal C$ closed under substructures and $\varphi$ preserved under homomorphisms on $\mathcal C$, $\varphi$ is definable on $\mathcal C$ by an existential-positive sentence if and only if $\varphi$ has finitely many minimal models in $\mathcal C$ (up to isomorphism); in one direction, the disjunction of the canonical conjunctive queries of the minimal models defines $\varphi$, by the Chandra–Merlin theorem, since every model of $\varphi$ in $\mathcal C$ contains a minimal model as a substructure. So it suffices to bound the size of the minimal models.

*Step 2 (relativized Ajtai–Gurevich).* If $\mathcal C$ is closed under substructures and disjoint unions and $\varphi$ is first-order and preserved under homomorphisms on $\mathcal C$, then for every $s \ge 0$ there are $d, m \ge 0$ such that for no minimal model $\mathfrak A$ of $\varphi$ in $\mathcal C$ is there a set $Z \subseteq A$ with $|Z| \le s$ such that the Gaifman graph $G(\mathfrak A) - Z$ has a $d$-scattered set of size $m$. Ajtai and Gurevich proved this for all finite structures from Gaifman's locality theorem; the source observes that their proof uses only disjoint unions and substructures and therefore relativizes to $\mathcal C$.

*Step 3 (sparsity).* Consequently it suffices to find one $s$ such that for all $d, m$ there is $N$ with the property that every $\mathfrak A \in \mathcal C$ with more than $N$ elements has a set $Z$ of at most $s$ elements for which $G(\mathfrak A) - Z$ has a $d$-scattered set of size $m$: then every minimal model has at most $N$ elements, for the $d, m$ given by Step 2 at this $s$, and Step 1 applies. The required combinatorial lemmas are: for maximum degree at most $k$, $s = 0$ works: a graph with more than $m(1 + k + \cdots + k^{2d})$ vertices contains $m$ vertices with pairwise disjoint $d$-neighbourhoods, chosen greedily, since each chosen vertex excludes only its radius-$2d$ ball, which has at most $1 + k + \cdots + k^{2d}$ vertices (a cutoff such as $m k^{d}$ does not suffice: the cycle $C_7$ has $7 \gt 2 \cdot 3$ vertices but no three vertices with pairwise disjoint radius-one neighbourhoods); for tree-width less than $k$, $s = k$ works (via the sunflower lemma); for graphs without a $K_k$ minor, $s = k - 2$ works for every $k \ge 2$ (via Ramsey's theorem and an iterated bipartite argument; for $k = 2$ the graphs are edgeless and $s = 0$ is immediate, and $k \le 1$ is vacuous, since only the empty structure excludes $K_1$), and excluding a graph $H$ as a minor excludes $K_k$ for $k = |V(H)|$. No padding or disjoint union with an auxiliary structure is used in this step; the contradiction is obtained directly inside a large minimal model.

Key unstated prerequisites needed before this node is ready for formalization:

- Minimal models in a class closed under (not necessarily induced) substructures, canonical conjunctive queries, and the Chandra–Merlin theorem, giving the equivalence of Step 1.
- The Ajtai–Gurevich density theorem for minimal models of homomorphism-preserved first-order sentences, relativized to classes closed under substructures and disjoint unions, which rests on Gaifman's locality theorem.
- The scattered-set lemmas: bounded degree ($s = 0$), tree-width less than $k$ ($s \le k$, via the sunflower lemma) and excluded $K_k$ minor ($s \lt k - 1$, via Ramsey's theorem).

## Depends on

- [Unions of conjunctive queries are preserved under homomorphisms](../../../ComputerScience/databases/conjunctive-queries/cores-and-minimization/unions-of-conjunctive-queries-are-preserved-under-homomorphisms.md)

## Proof depends on

- [Gaifman's locality theorem](gaifman-locality-theorem.md)
- [Unions of conjunctive queries are preserved under homomorphisms](../../../ComputerScience/databases/conjunctive-queries/cores-and-minimization/unions-of-conjunctive-queries-are-preserved-under-homomorphisms.md)

## Sources

- A. Atserias, A. Dawar and Ph. G. Kolaitis, "On preservation under homomorphisms and unions of conjunctive queries", Journal of the ACM 53(2) (2006), 208–237, [doi:10.1145/1131342.1131344](https://doi.org/10.1145/1131342.1131344) (Theorems 4, 6 and 9 for bounded degree, bounded tree-width and excluded minors; Theorem 2 for minimal models, Theorem 3 for the relativized Ajtai–Gurevich theorem, Corollary 1 for the resulting criterion, and Lemmas 1–2 and Theorem 8 for the scattered-set lemmas, in the authors' 2006 version [https://www.cl.cam.ac.uk/~ad260/papers/jacm06.pdf](https://www.cl.cam.ac.uk/~ad260/papers/jacm06.pdf)).
