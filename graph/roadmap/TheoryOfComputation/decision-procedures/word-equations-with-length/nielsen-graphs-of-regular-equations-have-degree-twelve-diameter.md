# Nielsen graphs of regular equations have $O(|E|^{12})$ diameter

Let the alphabet of constants have at least two letters, and let $E$ be a regular word equation, meaning that each variable occurs at most once on each side. Let $G^{\Rightarrow_{NT}}_{[E]}$ be the directed Nielsen graph of all equations reachable from $E$, with one labelled edge for each Nielsen transformation. Its diameter is the maximum length of a shortest directed path over ordered pairs joined by a directed path; pairs with no path are ignored. Then

$$
\operatorname{diam}(G^{\Rightarrow_{NT}}_{[E]})\in O(|E|^{12}),
$$

where the implied constant is independent of $E$.

## Depends on

- [Nielsen transformations of quadratic word equations](nielsen-transformations.md)
- [Quadratic, regular and regular-ordered word equations](restricted-classes-of-word-equations.md)

## Proof depends on

- [Nielsen graph diameter is controlled by length-preserving components](nielsen-graph-diameter-from-length-preserving-components.md)
- [Reachable regular Nielsen components have $O(|E|^{11})$ diameter](regular-components-have-degree-eleven-diameter.md)

## Sources

- Joel D. Day and Florin Manea, "On the structure of solution-sets to regular word equations", *Theory of Computing Systems* 68 (2024), 662–739, <https://doi.org/10.1007/s00224-021-10058-5>, Section 2 (alphabet, regular equations and directed-diameter convention) and Theorem 8.11, second statement and final paragraph of its proof.
