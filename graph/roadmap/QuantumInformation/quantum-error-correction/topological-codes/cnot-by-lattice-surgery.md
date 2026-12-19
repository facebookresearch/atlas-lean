# CNOT by lattice surgery

Let a control patch $C$ in the state $\alpha|0\rangle_L + \beta|1\rangle_L$ and a target patch $T$ in the state $|\tau\rangle$ be
[planar surface code](planar-surface-code.md) patches of distance $d$, and let an intermediate patch $I$ of distance $d$ hold
$|+\rangle_L$. Smooth-merge $C$ with $I$, smooth-split the result back into two patches, and rough-merge $I$ with $T$, redefining
the logical basis after each merge according to its outcome. Then, with $M'$ the outcome of the last merge, the patches hold

$$\alpha|0\rangle_L |\tau\rangle + (-1)^{M'} \beta |1\rangle_L \bar X |\tau\rangle,$$

the image of the input under a logical CNOT with control $C$ and target $T$ followed by the logical Pauli operator $\bar Z^{M'}$ on
$C$, and no patch has distance below $d$ at any stage.

## Depends on

- [Planar surface code](planar-surface-code.md)

## Proof depends on

- [Merging two planar surface code patches measures a joint logical Pauli operator](merging-planar-surface-code-patches.md)
- [Splitting a planar surface code patch](splitting-a-planar-surface-code-patch.md)

## Expansion

- Prove that the smooth merge of $C$ with $I$ leaves one patch in the state $\alpha|0\rangle_L + \beta|1\rangle_L$ after the logical basis is redefined according to the outcome (Horsman et al., 2013, arXiv:1111.4022v3, Section 4.1, equations (12) and (13)).
- Prove that the smooth split of that patch leaves $C$ and $I$ in the state $\alpha|00\rangle_L + \beta|11\rangle_L$ (Horsman et al., 2013, arXiv:1111.4022v3, Section 4.1, equation (14)).

## Sources

- C. Horsman, A. G. Fowler, S. Devitt and R. Van Meter, *Surface code quantum computing by lattice surgery*, New J. Phys. 14 (2012), 123011, arXiv:1111.4022v3, Section 4.1 (the CNOT gate, equations (10)–(15)).
