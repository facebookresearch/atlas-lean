# Splitting a planar surface code patch

Let a [planar surface code](planar-surface-code.md) patch of size $d \times 2d$, of distance $d$, hold the logical state
$\alpha|0\rangle_L + \beta|1\rangle_L$. Measure the middle row of qubits in the $X$ basis and run $d$ rounds of error correction on
the two halves, the *smooth split*, and fix on both halves the same choice of logical $\bar X$ line, or pair the three-qubit
$X$-type checks of negative parity along the cut. Then the two halves are planar patches of distance $d$ in the state

$$\alpha|00\rangle_L + \beta|11\rangle_L.$$

Exchanging the roles of $X$ and $Z$, the *rough split* maps $a|+\rangle_L + b|-\rangle_L$ to $a|{+}{+}\rangle_L + b|{-}{-}\rangle_L$.

## Depends on

- [Planar surface code](planar-surface-code.md)

## Proof depends on

- [Positive-operator-valued measurements and the Born rule](../../quantum-operations/povms-and-measurement-readout/povm-and-born-rule.md)

## Expansion

- Prove that measuring out the middle row leaves the $Z$-type check operators of the two halves as checks of the original patch, so that the logical $\bar Z$ of the original patch is the logical $\bar Z$ of each half (Horsman et al., 2013, arXiv:1111.4022v3, Section 3.2).
- Prove that, with the same logical $\bar X$ line fixed on both halves or the negative three-qubit checks along the cut paired, the logical $\bar X$ of the original patch is the product of the logical $\bar X$ of the two halves (Horsman et al., 2013, arXiv:1111.4022v3, Section 3.2).
- Prove that a rough split, measuring the middle row in the $Z$ basis, leaves the logical $\bar X$ of the original patch as the logical $\bar X$ of each half and makes its logical $\bar Z$ the product of those of the two halves (Horsman et al., 2013, arXiv:1111.4022v3, Section 3.2, before equation (9)).

## Sources

- C. Horsman, A. G. Fowler, S. Devitt and R. Van Meter, *Surface code quantum computing by lattice surgery*, New J. Phys. 14 (2012), 123011, arXiv:1111.4022v3, Section 3.2 (lattice splitting, equations (8) and (9)).
