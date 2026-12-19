# $XZZX$ surface code

The $XZZX$ surface code is defined by uniform four-body bulk plaquette stabilizers $S_p = X_N Z_W Z_E X_S$ (unrotated) or $X_{TL} Z_{TR} Z_{BL} X_{BR}$ (rotated); on bipartite lattices (open planar patches or periodic tori with both dimensions even), it coincides with the CSS surface code deformed by Hadamard gates on one sublattice.

Consider the two-dimensional $XZZX$ surface code on periodic or open square lattices (Bonilla Ataides et al. 2021, Results and Methods).

**(1) Uniform plaquette definition on a periodic rotated torus $\Lambda_{L_x, L_z}$.** On a periodic square lattice $\mathbb{Z}_{L_x} \times \mathbb{Z}_{L_z}$ ($L_x, L_z \ge 3$) with one qubit per vertex $(r, c)$, the *$XZZX$ surface code* is generated directly by one uniform weight-four plaquette stabilizer per cell $(r, c)$:

$$
S_{r, c} = X_{r, c}\, Z_{r, c+1}\, Z_{r+1, c}\, X_{r+1, c+1},
$$

with indices modulo $(L_x, L_z)$. These plaquettes commute pairwise for all $L_x, L_z \ge 3$, regardless of parity. When both $L_x$ and $L_z$ are even, the torus is bipartite and applying single-qubit Hadamard gates $H$ to one checkerboard sublattice maps the CSS toric code onto this $XZZX$ code; when at least one side is odd (as in the $d \times (d + 1)$ torus), the vertex grid has an odd cycle so no global checkerboard sublattice exists, and the code is defined directly by the uniform plaquettes $S_{r, c}$ above.

**(2) Open rectangular unrotated ($45^\circ$-oriented) patch.** On an open $d_x \times d_z$ unrotated planar CSS surface-code patch ($d_x, d_z \ge 2$) with $d_x d_z$ horizontal-edge qubits $H(r, c)$ ($0 \le r < d_x$, $0 \le c < d_z$) and $(d_x - 1)(d_z - 1)$ vertical-edge qubits $V(r, c)$ ($0 \le r < d_x - 1$, $0 \le c < d_z - 1$), applying $H$ to every vertical-edge qubit $V(r, c)$ produces bulk checks of the uniform form $S_p = X_W Z_N Z_S X_E$ (or rotated $90^\circ$ as $X_N Z_W Z_E X_S$).

**(3) Open rotated square patch.** Because an open rotated $d \times d$ planar CSS patch is bipartite, applying single-qubit Hadamards to the alternating sublattice $r + c \equiv 1 \pmod 2$ maps it unitarily to the rotated planar $XZZX$ patch with bulk $X_{TL} Z_{TR} Z_{BL} X_{BR}$ checks, leaving the $[[n, k, d]]$ parameters unchanged (Bonilla Ataides et al. 2021, Results).

## Depends on

- [Clifford-deformed stabilizer codes](clifford-deformed-stabilizer-codes.md)
- [Planar surface code](../topological-codes/planar-surface-code.md)
- [Toric code](../topological-codes/toric-code.md)

## Proof depends on

- [Clifford-deformed stabilizer codes](clifford-deformed-stabilizer-codes.md)
- [Planar surface code](../topological-codes/planar-surface-code.md)

## Sources

- J. P. Bonilla Ataides, D. K. Tuckett, S. D. Bartlett, S. T. Flammia and B. J. Brown, *The XZZX surface code*, Nat. Commun. 12 (2021), 2172 (`arXiv:2009.07851v3`), Results and Methods. [https://doi.org/10.1038/s41467-021-22274-1](https://doi.org/10.1038/s41467-021-22274-1), [https://arxiv.org/abs/2009.07851v3](https://arxiv.org/abs/2009.07851v3)
