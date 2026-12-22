# Equivalence of first-order interpretations between graphs of bounded tree-depth is decidable

Whether two first-order interpretations that send graphs of tree-depth at most $k$ to graphs of tree-depth at most $\ell$ produce isomorphic graphs on every such input is decidable.

Graphs are undirected and without parallel edges, viewed as structures whose universe is the set of vertices, with one binary relation for the edges, and tree-depth means tree-depth in the source's sense, bounded [by vertex removal](tree-depth-by-vertex-removal.md).

**Theorem (Bojańczyk and Klin).** There is an algorithm that, given integers $k, \ell \ge 1$ and two [first-order interpretations](first-order-interpretation-with-components.md) $f$ and $g$ over the vocabulary of graphs, each of which sends every graph of tree-depth at most $k$ to a graph of tree-depth at most $\ell$, decides whether $f(G)$ and $g(G)$ are isomorphic for every graph $G$ of tree-depth at most $k$.

## Remarks

The source's claims beyond the statement above. Quoted from Bojańczyk and Klin, arXiv:2311.04180v1, CC BY 4.0: Section 7, after Theorem 7.2: "the above problem would remain decidable if mso logic was used instead of fo logic. This is because, as we have mentioned before, fo and mso have the same expressive power on graphs of bounded tree-depth [Elberfeld et al. 2016, Theorem 1.1]." On the requirement that every input whose tree-depth is at most $k$ has an output whose tree-depth is at most $\ell$: "This property is decidable, since fo logic is decidable on graphs of tree-depth at most $k$, and there is a fo formula that checks if a graph has tree-depth at most $\ell$." On the proof: "Theorem 7.2 is proved by a relatively straightforward reduction to the case of multiset types from Theorem 6.1."

## Depends on

- [First-order interpretation with components](first-order-interpretation-with-components.md)
- [Tree-depth bound by vertex removal](tree-depth-by-vertex-removal.md)

## Proof depends on

- [Equivalence of polyregular functions between multiset types is decidable](polyregular-equivalence-on-multiset-types.md)

## Sources

- M. Bojańczyk and B. Klin, "Polyregular functions on unordered trees of bounded height", *Proceedings of the ACM on Programming Languages* 8 (POPL), 2024, 1326–1351, [doi:10.1145/3632887](https://doi.org/10.1145/3632887); read in the authors' version [arXiv:2311.04180v1](https://arxiv.org/abs/2311.04180v1), whose numbering is cited here: Section 7, first paragraph (graphs as structures), Definition 7.1, Theorem 7.2 and the two paragraphs after it (instances given by the bounds $k$ and $\ell$ and the interpretations; the remarks quoted above), and Lemma 7.3 with Claims 7.4 and 7.5 (the reduction to Theorem 6.1).
