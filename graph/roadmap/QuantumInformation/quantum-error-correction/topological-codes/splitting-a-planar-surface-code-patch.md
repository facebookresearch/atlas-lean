# Splitting a planar surface code patch

For $d\ge2$, extend the square [planar surface code](planar-surface-code.md) check lattice to width
$2d$ and height $d$: use columns $x=0,\ldots,2d-1$ and rows $y=1,\ldots,d-1$, keeping the same
edge qubits, dangling vertical edges, vertex checks and face checks. Let the patch hold
$\alpha|0\rangle_L+\beta|1\rangle_L$. For a *smooth split*, measure in the $X$ basis the horizontal
edges between columns $d-1$ and $d$. This cuts the long dimension in half, leaving two $d\times d$
patches with smooth boundaries facing each other. Run $d$ rounds of error correction. Correct or
track in the Pauli frame every negative boundary check along the cut. Fix matching logical $\bar X$
lines on the two halves. Choose the corrections so that they preserve the logical $\bar X$ of the
original patch as the product of the logical $\bar X$ of the two halves and the logical $\bar Z$ of the
original patch as the logical $\bar Z$ of each half, or track the sign of that product and the sign of
each half's $\bar Z$ relative to the original one in the Pauli frame as well. An extra $\bar Z$ on one
half leaves every check positive and the lines unchanged, but turns the state below into
$\alpha|00\rangle_L - \beta|11\rangle_L$. An extra $\bar X$ on the first half also leaves the product
of the two $\bar X$ unchanged, but turns the state into $\alpha|10\rangle_L + \beta|01\rangle_L$. In this
frame and in their positive-check code spaces the distance-$d$ outputs then have state

$$\alpha|00\rangle_L + \beta|11\rangle_L.$$

On the dual lattice, exchange $X$ and $Z$ and smooth and rough boundaries. Then the *rough split* maps $a|+\rangle_L + b|-\rangle_L$ to $a|{+}{+}\rangle_L + b|{-}{-}\rangle_L$.

## Depends on

- [Planar surface code](planar-surface-code.md)

## Proof depends on

- [Positive-operator-valued measurements and the Born rule](../../quantum-operations/povms-and-measurement-readout/povm-and-born-rule.md)

## Expansion

- Prove that measuring the edges crossing the cut leaves the $Z$-type check operators of the two halves as checks of the original patch, so that, up to signs fixed by the recorded outcomes and corrections, the logical $\bar Z$ of the original patch is the logical $\bar Z$ of each half, and that these signs can be corrected or tracked (Horsman et al., 2013, arXiv:1111.4022v3, Section 3.2).
- Prove that, after correcting or tracking all negative boundary checks and choosing matching logical $\bar X$ lines on the two halves, the logical $\bar X$ of the original patch is, up to a sign fixed by the recorded outcomes and corrections, the product of the logical $\bar X$ of the two halves, and that this sign can be corrected or tracked (Horsman et al., 2013, arXiv:1111.4022v3, Section 3.2).
- Prove that a rough split, measuring the qubits crossing the dual cut in the $Z$ basis, leaves the logical $\bar X$ of the original patch as the logical $\bar X$ of each half and makes its logical $\bar Z$ the product of those of the two halves (Horsman et al., 2013, arXiv:1111.4022v3, Section 3.2, before equation (9)).

## Sources

- C. Horsman, A. G. Fowler, S. Devitt and R. Van Meter, *Surface code quantum computing by lattice surgery*, New J. Phys. 14 (2012), 123011, arXiv:1111.4022v3, Section 3.2 (lattice splitting, equations (8) and (9)).
