# Recursive separated-palette colorings, as a claimed construction

This page describes the recursive construction claimed in OpenAI's *Ten Advances in Mathematics and Theoretical Computer Science* (Chapter 9, Section 2, Lemmas 2.1–2.3, and Section 3, Proposition 3.1; version of 6 August 2026), with the parameters of OpenAI's `openai/ten-proofs` formal development (revision `94bc0feb`). The source is a preprint; no published version is listed. Fix an alphabet of size $H\ge2$ and let $w=\lceil 2H\log H\rceil$, $s=w(w+1)+1$, and $a=\max(2,\lceil\log H\rceil)$. The stage allocates $K(H)=Has$ colors. Within a copy of an old complete graph, relabel its colors using the palette assigned to the copy; between copies color edges using the palette differences and a coordinate-covering map on alphabet strings. It has been claimed in that formal development that the stage construction keeps each color graph $j$-colorable after stage $j\le H$ as well as triangle-free; Proposition 3.1 of the chapter states the corresponding invariant in its own stage indexing. A family of equal-cardinality palettes is separated at level $s$ when $|P\setminus Q|\ge s$ for any two distinct palettes. For maps $f,g$ from length-$s$ strings to length-$s$ strings on the alphabet, coordinate covering means that for any strings $x,y$, either $x_i=f(y)_i$ for some coordinate $i$, or $y_i=g(x)_i$ for some coordinate $i$. The saturation condition on an $s$-row array with the length-$w$ strings as columns requires that any set of $w+1$ columns has a row displaying every alphabet symbol on the set.

## Expansion

Separate the matrix saturation, separated-palette family, coordinate-covering maps, and recursive coloring into their own definitions and state the exact disjointness and colorability invariants (derived, not stated in the source).

## Sources

- OpenAI, [*Ten Advances in Mathematics and Theoretical Computer Science*](https://cdn.openai.com/pdf/ten-proofs-oai.pdf), Chapter 9, "Super-exponential lower bounds for $R(3,\dots,3)$" (version of 6 August 2026; a preprint): Section 2 (Lemmas 2.1–2.3) and Section 3 (Proposition 3.1).
