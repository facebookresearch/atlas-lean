# The almost-quadratic Heilbronn conjecture

For a finite set $P\subset[0,1]^2$ of at least three points let $\Delta(P)$ be the least area of a triangle whose vertices are three pairwise distinct points of $P$ (so $\Delta(P)=0$ if three of its points are collinear), and for $N\ge3$ let $\Delta(N)$ be the largest value of $\Delta(P)$ over all $N$-point sets $P\subset[0,1]^2$.

The *almost-quadratic Heilbronn conjecture* asserts that for every $\varepsilon>0$ there is a constant $C_\varepsilon$ such that $\Delta(N)\le C_\varepsilon N^{-2+\varepsilon}$ for every $N\ge3$.

## Remarks

**The source's formulation.** Zakharov (Section 3): Heilbronn's conjecture is false, yet many, Szemerédi among them [1, 7], expect it to hold nearly, in the form $\Delta(N)\leqslant C_\varepsilon N^{-2+\varepsilon}$ for every $\varepsilon>0$; and later (Section 6) the conjectured bound $\Delta(N)\lesssim N^{-2+o(1)}$ remains far out of reach. His $\Delta(P)$ is the least area of a triangle with three pairwise distinct vertices in $P$ (so $\Delta(P)=0$ when some $pqr$ are collinear), and $\Delta(N)=\max_P\Delta(P)$ over all sets $P$ of size $N$ in the unit square (Section 1).

**Heilbronn's original conjecture and its disproof.** Heilbronn conjectured a far stronger bound: any $N$ points of the unit square span a triangle whose area is at most $CN^{-2}$, $C$ an absolute constant, that is, $\Delta(N)\leqslant CN^{-2}$ (Zakharov, Section 1). Komlós, Pintz and Szemerédi disproved it, exhibiting, as Zakharov puts it, $N$ points of $[0,1]^2$ all of whose triangles have area at least $\Delta(N)\geqslant\frac{c\log N}{N^2}$ (Section 2).

**Known bounds.** Below, the bound of Komlós, Pintz and Szemerédi above. Above, Cohen, Pohoata and Zakharov prove: "For any $\varepsilon>0$, every set of $n$ points in the unit square contains a triangle of area $\Delta\lesssim_\varepsilon n^{-7/6+\varepsilon}$." (Theorem 1.8).

**An unrefereed claim.** OpenAI (2026), unrefereed preprint, is cited for this page's question; its claim is not stated here.

## Sources

- Dmitrii Zakharov, "Small triangles", *Journal of the London Mathematical Society* 113(3) (2026), e70447, Sections 1–3 and 6, <https://doi.org/10.1112/jlms.70447>.
- János Komlós, János Pintz, Endre Szemerédi, "A lower bound for Heilbronn's problem", *Journal of the London Mathematical Society* (2) 25 (1982), 13–24, <https://doi.org/10.1112/jlms/s2-25.1.13>. Its lower bound is quoted from Zakharov, Section 2.
- Alex Cohen, Cosmin Pohoata, Dmitrii Zakharov, "Lower bounds for incidences", *Inventiones mathematicae* 240(3) (2025), 1045–1118, <https://doi.org/10.1007/s00222-025-01331-2>. The refereed version of the manuscript cited next. Locators and quotations are those of that manuscript.
- Alex Cohen, Cosmin Pohoata, Dmitrii Zakharov, "Lower bounds for incidences", authors' manuscript in the NSF Public Access Repository, Section 1.3, Theorem 1.8, <https://par.nsf.gov/servlets/purl/10587111>; also arXiv:2409.07658.
- OpenAI (2026), unrefereed preprint.
