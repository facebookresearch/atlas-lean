# The class group map on representatives

Let $f : A \to B$ be an injective homomorphism
of integral domains, and let $K$ and $L$ be fraction fields of $A$ and $B$. For an invertible
fractional ideal $I$ of $A$ in $K$, the map of class groups induced by $f$
(`ClassGroup.map`) sends the class of $I$ to the class of the extended fractional ideal of $B$
in $L$ spanned by the image of $I$ under the map $K \to L$ induced by $f$
(`FractionalIdeal.extendedHom'`).
