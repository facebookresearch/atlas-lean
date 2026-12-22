# Product cells for two countable CW complexes

Let $X$ and $Y$ be Hausdorff spaces with classical CW structures, each having at most countably many cells in total. Give $X\times Y$ the ordinary product topology. Its product CW structure has one open cell $e\times f$ of dimension $p+q$ for each open $p$-cell $e$ of $X$ and open $q$-cell $f$ of $Y$, and no other cells.

Use the maximum norm for the characteristic disks, so $D^r=[-1,1]^r$ for $r\ge 0$. If $\phi_e\colon D^p\to X$ and $\phi_f\colon D^q\to Y$ are the characteristic maps, the map for $e\times f$ sends $(u,v)\in D^{p+q}$ to $(\phi_e(u),\phi_f(v))$, with $u$ the first $p$ coordinates and $v$ the last $q$.

## Sources

- ATLAS, `Topology.CWComplex.countableProd` in `MathlibExt.Topology.CWComplex.CountableProduct`, for the construction with the ordinary product topology; `Topology.CWComplex.countableProd_map_append` and `Topology.CWComplex.countableProd_openCell` for its maps and open cells.
- J. P. May, [*A Concise Course in Algebraic Topology*](https://math.uchicago.edu/~may/CONCISE/ConciseRevised.pdf), University of Chicago Press, 1999, author's revised PDF, §10.2, p. 75 (product cells), with the compactly generated product convention of §5.1, p. 39.
