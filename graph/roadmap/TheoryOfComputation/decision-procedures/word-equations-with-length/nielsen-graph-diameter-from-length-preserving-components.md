# Nielsen graph diameter is controlled by length-preserving components

Let $E$ be a quadratic word equation and write $G^{\Rightarrow_{NT}}_{[E]}$ for the directed Nielsen graph on the equations reachable from $E$. Write $\Rightarrow$ for the length-preserving Nielsen transformations and set

$$
m = \max\{\operatorname{diam}(G^{\Rightarrow}_{[E']}) : E \Rightarrow_{NT}^* E'\}.
$$

Here diameter is the maximum length of a shortest directed path among ordered pairs joined by a directed path; pairs with no path are ignored. Then

$$
\operatorname{diam}(G^{\Rightarrow_{NT}}_{[E]})
\le (|E|+1)(1+m)-1.
$$

## Depends on

- [Nielsen transformations of quadratic word equations](nielsen-transformations.md)
- [Quadratic, regular and regular-ordered word equations](restricted-classes-of-word-equations.md)

## Proof depends on

None.

## Sources

- Joel D. Day and Florin Manea, "On the structure of solution-sets to regular word equations", *Theory of Computing Systems* 68 (2024), 662–739, <https://doi.org/10.1007/s00224-021-10058-5>, Section 2 (directed-diameter convention) and Proposition 3.5(1).
