# CNOT by lattice surgery

Let a control patch $C$ in the state $\alpha|0\rangle_L + \beta|1\rangle_L$ and a target patch $T$ in the state $|\tau\rangle$ be
[planar surface code](planar-surface-code.md) patches of distance $d$, and let an intermediate patch $I$ of distance $d$ hold
$|+\rangle_L$. Smooth-merge $C$ with $I$. For parity eigenvalue $(-1)^M$, identify
$|b,b\oplus M\rangle_L$ with the merged logical $|b\rangle_L$ for $b\in\{0,1\}$ before splitting.
Smooth-split the patch into $C$ and $I$, and correct or track the sign of the product of their
logical $\bar X$ relative to the logical $\bar X$ of the merged patch and the sign of the logical
$\bar Z$ of each of them relative to the logical $\bar Z$ of the merged patch, as described for the
[split](splitting-a-planar-surface-code-patch.md). Then rough-merge $I$ with $T$. In the corrected or
tracked logical frames, these signs included, for a last-merge outcome of eigenvalue $(-1)^{M'}$, the
patches hold

$$\alpha|0\rangle_L |\tau\rangle + (-1)^{M'} \beta |1\rangle_L \bar X |\tau\rangle,$$

the image of the input under a logical CNOT with control $C$ and target $T$ followed by the logical Pauli operator $\bar Z^{M'}$ on
$C$, and no patch has distance below $d$ at any stage.

## Depends on

- [Planar surface code](planar-surface-code.md)

## Proof depends on

- [Merging two planar surface code patches measures a joint logical Pauli operator](merging-planar-surface-code-patches.md)
- [Splitting a planar surface code patch](splitting-a-planar-surface-code-patch.md)

## Expansion

- Prove that the smooth merge of $C$ with $I$ leaves one patch in the state $\alpha|0\rangle_L + \beta|1\rangle_L$ under the identification $|b,b\oplus M\rangle_L\mapsto|b\rangle_L$ for outcome $(-1)^M$ (Horsman et al., 2013, arXiv:1111.4022v3, Section 4.1, equations (12) and (13)).
- Prove that the smooth split of that patch leaves $C$ and $I$ in the state $\alpha|00\rangle_L + \beta|11\rangle_L$, once the sign of the product of their logical $\bar X$ and the signs of their logical $\bar Z$, relative to that patch, are corrected or tracked (Horsman et al., 2013, arXiv:1111.4022v3, Section 4.1, equation (14)).

## Sources

- C. Horsman, A. G. Fowler, S. Devitt and R. Van Meter, *Surface code quantum computing by lattice surgery*, New J. Phys. 14 (2012), 123011, arXiv:1111.4022v3, Section 4.1 (the CNOT gate, equations (10)–(15)).
