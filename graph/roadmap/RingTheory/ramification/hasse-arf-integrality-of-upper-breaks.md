# Hasse–Arf integrality of upper ramification breaks

Let $L/K$ be a finite abelian Galois extension of complete discretely valued fields such that the residue field extension is separable. Write $G=\operatorname{Gal}(L/K)$ and $G^v$ for its upper ramification groups, with the lower groups indexed at real arguments by rounding up.

If a real number $v\ge -1$ satisfies $G^{v+\varepsilon}\subsetneq G^v$ for every real $\varepsilon>0$, then $v$ is an integer.

## Depends on

- [Discrete valuation rings](../valuation-rings/discrete-valuation-rings/discrete-valuation-ring.md), for the valuation rings of $K$ and $L$
- [Upper numbering of the ramification groups of a finite Galois extension](herbrand-s-function-and-the-upper-numbering/upper-numbering-of-a-finite-galois-extension.md), for the convention $G^v=G_{\psi(v)}$

## Proof depends on

- [The upper numbering is compatible with quotients](herbrand-s-function-and-the-upper-numbering/upper-numbering-and-quotients.md), for passage to a cyclic quotient detecting a given break
- [Hilbert's Theorem 90 for the multiplicative group](../../FieldTheory/galois-theory/hilbert-90-and-galois-descent/multiplicative-hilbert-s-theorem-90.md), for the description of the norm kernel in the cyclic case
- [Principal units of a local ring](../local-rings/units-residues-dimension-and-depth-of-local-ring/principal-units.md), for the filtration of the norm kernel by units
- The last-break calculation for a totally ramified cyclic extension, including the comparison of the induced unit filtrations.

## Expansion

- Separate the possible jumps at $-1$ and $0$. For a positive break pass to the inertia field and then to a cyclic quotient in which this is the last break.
- For a totally ramified cyclic extension compare the lower filtration with the filtration on the norm kernel modulo the coboundaries of units. Track the unramified enlargement used for a prime residue field and prove integrality of the Herbrand value at the last lower break.

## Sources

- L. Kindler and K. Rülling, [*Introductory course on $\ell$-adic sheaves and their ramification theory on curves*](https://arxiv.org/pdf/1409.6899v3#page=30), 2014 Clay Mathematics Institute Summer School lecture notes, version of 12 December 2016, §3.7, Definition 3.52 and Proposition 3.53, p. 25, for the upper numbering and quotients; §3.9, Definition 3.61 and Theorem 3.63, p. 30, for the jumps and their integrality. Proposition 3.66 and Lemma 3.67, pp. 31–32, reduce to the cyclic case; §3.10, pp. 32–35, proves it.
