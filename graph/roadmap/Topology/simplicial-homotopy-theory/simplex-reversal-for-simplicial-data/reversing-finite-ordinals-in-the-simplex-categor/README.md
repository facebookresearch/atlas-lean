# Reversing finite ordinals in the simplex category

Write $[n]=\{0,\ldots,n\}$ with its usual order. The reversal functor of the simplex category fixes each object $[n]$ and sends a monotone map $f:[n]\to[m]$ to the map $i\mapsto m-f(n-i)$. It is covariant: the new map has the same source and target as $f$.

## Idea

Reading the input backwards reverses the direction of comparison; reading the output backwards reverses it again. For example, the inclusion selecting the first vertex becomes the inclusion selecting the last vertex.

## Statements

- [Reversal on monotone maps (`SimplexCategory.rev`)](reversal-on-monotone-maps.md)
