# Stalks

Let $C$ be a category with all small colimits, and let $f:(X,F)\to(Y,G)$ be a morphism of $C$-valued presheafed spaces. The underlying point sets lie in the universe of the hom-sets of $C$; ‘small’ refers to that universe. For $x\in X$ it induces a morphism $f_x^\#:G_{f(x)}\to F_x$ in $C$, where each stalk is the colimit over shrinking open neighbourhoods of its point. The construction first applies the stalk at $f(x)$ to $G\to f_*F$, then uses inverse images of neighbourhoods to map $(f_*F)_{f(x)}$ to $F_x$.

## Idea

A neighbourhood of the image point pulls back to a neighbourhood of the source point. That is why the induced map on stalks goes in the opposite direction to the map on points.

## Statements

- [The stalk map of a morphism](stalk-map.md)
- [Pulling back a section commutes with taking its germ](compatibility-with-germs.md)
- [The stalk map of a composite](composition-of-stalk-maps.md)
- [Restriction along an open embedding preserves stalks](stalk-of-a-restriction.md)
