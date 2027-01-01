# Maps of pairs of topological spaces

Let $i\colon A \hookrightarrow X$ and $j\colon B \hookrightarrow Y$ be topological embeddings. Continuous maps $f\colon X \to Y$ and $g\colon A \to B$ satisfying $j \circ g = f \circ i$ form a *map of pairs* $(X,A) \to (Y,B)$.

When $i$ and $j$ are subspace inclusions, this amounts to giving a continuous map $f\colon X \to Y$ with $f(A) \subseteq B$: the second map is the restriction $g = f|_A\colon A \to B$.

## Sources

- The mathlib Community, *mathlib4*, [`TopPair.ofSubset`, `TopPair.ofHom` and `TopPair.Hom.w`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Topology/Category/TopPair.lean#L33-L80).
