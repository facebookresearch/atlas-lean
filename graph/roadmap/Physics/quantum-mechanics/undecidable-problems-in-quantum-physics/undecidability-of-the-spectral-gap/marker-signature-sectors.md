# Marker signatures and bounded tape segments

Choose an orthonormal basis at each of $N\ge1$ sites, with one distinguished symbol $M$ for a marker. The signature of a basis word is the binary string $s$ whose $j$th bit is $1$ exactly at occurrences of $M$. Its sector is the span of all basis words with that signature.

A signature is properly bounded if both endpoint bits are $1$. A bounded segment is a nonempty maximal run of zeros flanked by ones. Its interior width $w$ counts only zeros. Including the two markers gives length $w+2$. If there are no adjacent markers, successive bounded segments share their intervening marker.

## Depends on

- [System Hilbert](system-hilbert.md)
- [Product Basis](product-basis.md)

## Sources

- J. Bausch, T. S. Cubitt, A. Lucia and D. Perez-Garcia, [*Undecidability of the spectral gap in one dimension*](https://arxiv.org/pdf/1810.01858v2), Physical Review X 10 (2020), 031038; read in arXiv:1810.01858v2, whose numbering and pages are used: §IV.B–D, pp. 8–9, including Lemma 4, and note [65], p. 23.
