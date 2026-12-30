# Recursive separated-palette colorings, as a claimed construction

This page describes the recursive construction that OpenAI's unrefereed Ten Advances (2026) claims, with the parameters of OpenAI's `openai/ten-proofs` formal development (revision `94bc0feb`) (not read; unverified). Fix an alphabet of size $H\ge2$ and let $w=\lceil 2H\log H\rceil$, $s=w(w+1)+1$, and $a=\max(2,\lceil\log H\rceil)$. The stage allocates $K(H)=Has$ colors. Within a copy of an old complete graph, relabel its colors using the palette assigned to the copy; between copies color edges using the palette differences and a coordinate-covering map on alphabet strings. It has been claimed in that formal development that the stage construction keeps each color graph $j$-colorable after stage $j\le H$ as well as triangle-free. A family of equal-cardinality palettes is separated at level $s$ when $|P\setminus Q|\ge s$ for any two distinct palettes. For maps $f,g$ from length-$s$ strings to length-$s$ strings on the alphabet, coordinate covering means that for any strings $x,y$, either $x_i=f(y)_i$ for some coordinate $i$, or $y_i=g(x)_i$ for some coordinate $i$. The saturation condition on an $s$-row array with the length-$w$ strings as columns requires that any set of $w+1$ columns has a row displaying every alphabet symbol on the set.

## Expansion

Separate the matrix saturation, separated-palette family, coordinate-covering maps, and recursive coloring into their own definitions and state the exact disjointness and colorability invariants (derived, not stated in the source).

## Sources

- OpenAI, *Ten Advances in Mathematics and Theoretical Computer Science* (2026), an unrefereed preprint.
- The only source given for this statement is OpenAI's published material (OpenAI, *Ten Advances in Mathematics and Theoretical Computer Science*), which we have not read; we have not checked the statement against a source.
