# Marker Hamiltonian with a prescribed path evolution

Use the marker construction with two-site transition rules realizing a path on $f(w)\ge1$ configurations in each legal interior of width $w$. Here $f$ counts vertices, the start and finish of the path replace the two ends of the arrow walk, and the last configuration receives the unit bonus. Keep the invalid-configuration penalties, boundary terms and half-unit charge per marker of the rewarded walk. Add the constant open-chain shift $7/2$ and denote the result by $H(f)$.

This Hamiltonian splits into marker signature sectors. The sector with no markers is nonnegative. For a properly bounded signature $s$ of separated markers with interior widths $w_1,\ldots,w_k$ ($k\ge1$), the legal path sector has lowest energy $E_s$ satisfying

$$
-\sum_{i=1}^k 2^{-f(w_i)}\le E_s\le-\sum_{i=1}^k 4^{-f(w_i)}.
$$

The path evolution can be chosen to have exponentially many configurations in $w$ with a fixed enlarged local alphabet.

## Depends on

- [Marker signatures and bounded tape segments](marker-signature-sectors.md)
- [Local moves and penalties of the three-symbol marker walk](three-symbol-marker-walk.md)
- [Energy of a legal walk with a reward at each right marker](marker-walk-with-endpoint-rewards.md)
- [A constant energy shift from repeated local terms](open-chain-identity-shift.md)
- [Ground Energy](ground-energy.md)
- [Path Laplacian with a bonus at the last vertex](endpoint-bonus-path.md)

## Proof depends on

- [Path factors of a bounded marker walk](legal-marker-walk-grid.md)
- [Lower bound on the endpoint-bonus energy](lower-bound-for-marker-path.md)
- [Upper bound on the endpoint-bonus energy](upper-bound-for-marker-path.md)
- [Gottesman–Irani clock with a reversible counter](six-track-history-clock.md)

## Expansion

Give the two-site counter rules, identify the legal path for one segment and separate other components by their penalties. Track the endpoint charges before estimating the sum of bonuses. Distinguish the counter length from the number of physical sites.

## Sources

- J. Bausch, T. S. Cubitt, A. Lucia and D. Perez-Garcia, [*Undecidability of the spectral gap in one dimension*](https://arxiv.org/pdf/1810.01858v2), Physical Review X 10 (2020), 031038; read in arXiv:1810.01858v2, whose numbering and pages are used: §IV.E, Theorem 11 and Remark 12, p. 12.
