# Monochromatic cylinder partition

A deterministic binary protocol on $k$ forehead
inputs, of depth $d$, partitions its input space into at most $2^d$ monochromatic regions.
Each region is an intersection of $k$ sets, the $i$th independent of the $i$th input. Every
input belongs to exactly one indexed region; unreachable leaves may have empty regions.

## Sources

- A. Rao and A. Yehudayoff, [*Communication Complexity and Applications*](https://doi.org/10.1017/9781108671644). S. Arora and B. Barak, [*Computational Complexity: A Modern Approach*](https://theory.cs.princeton.edu/complexity/book.pdf), January 2007 web draft, §12.3, p. 228, gives the tiling by at most two to the communication-cost power monochromatic cylinder intersections on bit-string inputs. The indexed partition for finite protocol trees, allowing empty regions, is proved here.
