# One-dimensional decoupling of the $XZZX$ surface code under pure dephasing

Under pure Pauli-$Z$ noise, a single Pauli-$Z$ error on the $XZZX$ surface code creates two nearby defects and Pauli-$Z$ error strings align along one direction, so Pauli-$Z$ errors decouple into one-dimensional repetition codes.

Consider the $XZZX$ surface code under pure $Z$-noise ($p_X = p_Y = 0$).

**(Bonilla Ataides et al. 2021, Results and Methods.)**

**(1) Exact 1D syndrome confinement.** On the periodic rotated torus $\Lambda_{L_x, L_z}$ with $S_{r, c} = X_{r, c} Z_{r, c+1} Z_{r+1, c} X_{r+1, c+1}$, a single-qubit $Z$-error $Z_{r, c}$ anticommutes exclusively with the two plaquettes $S_{r, c}$ and $S_{r-1, c-1}$ along the diagonal $r - c = \text{const}$, while $X_{r, c}$ anticommutes exclusively with $S_{r, c-1}$ and $S_{r-1, c}$ along the orthogonal anti-diagonal $r + c = \text{const}$. On the unrotated $d_x \times d_z$ open patch, these two orthogonal axes align directly with the horizontal rows ($Z$-errors) and vertical columns ($X$-errors).

**(2) Decoupling.** The product of the face stabilizers along a diagonal commutes with Pauli-$Z$ errors, so Pauli-$Z$ errors can be decoded as a series of disjoint repetition codes, by one-dimensional matching along the diagonals at infinite bias; Pauli-$X$ errors align along the orthogonal direction. On a periodic $d \times (d + 1)$ lattice the code has a single logical operator consisting of only Pauli-$Z$ terms, of weight $d(d + 1)$, which coils around the torus and is supported on all qubits.

## Depends on

- [$XZZX$ surface code](xzzx-surface-code.md)
- [Phase-flip repetition code under biased Pauli noise](phase-flip-repetition-code-under-biased-noise.md)

## Proof depends on

- [$XZZX$ surface code](xzzx-surface-code.md)
- [Phase-flip repetition code under biased Pauli noise](phase-flip-repetition-code-under-biased-noise.md)

## Sources

- J. P. Bonilla Ataides, D. K. Tuckett, S. D. Bartlett, S. T. Flammia and B. J. Brown, *The XZZX surface code*, Nat. Commun. 12 (2021), 2172, Results and Methods. [https://doi.org/10.1038/s41467-021-22274-1](https://doi.org/10.1038/s41467-021-22274-1)
