# Gluing continuous maps on intervals

Let $\alpha$ be a linear order with its order topology and $a\le b\le c$ in $\alpha$. For continuous maps $f$ on $[a,b]$ and $g$ on $[b,c]$ into a space $E$, their concatenation is a continuous map on $[a,c]$: when $f(b)=g(b)$ it equals $f$ on $[a,b]$ and $g$ on $[b,c]$, and when $f(b)\ne g(b)$ it is the constant map with value $f(a)$.

## Idea

Two continuous pieces that agree at the junction glue to a continuous whole; this is how paths are concatenated.

## Statements

- [Concatenating continuous maps on adjacent intervals (`ContinuousMap.concat`)](concatenating-continuous-maps-on-adjacent-interv.md)
