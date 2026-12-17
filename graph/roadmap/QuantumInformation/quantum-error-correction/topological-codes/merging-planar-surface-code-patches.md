# Merging two planar surface code patches measures a joint logical Pauli operator

Let two [planar surface code](planar-surface-code.md) patches of distance $d$ each encode one logical qubit, in the states
$|\psi\rangle = \alpha|0\rangle_L + \beta|1\rangle_L$ and $|\varphi\rangle = \alpha'|0\rangle_L + \beta'|1\rangle_L$, with a row of
intermediate qubits between two of their rough boundaries. Prepare the intermediate qubits in $|0\rangle$ and measure the check
operators of the merged patch for $d$ rounds, the *rough merge*. The product of the new $X$-type checks spanning the join is the
logical operator $\bar X_1 \bar X_2$, so the merge measures $\bar X_1 \bar X_2$. For a nonzero-probability
outcome with eigenvalue $(-1)^M$, $M\in\{0,1\}$, correct or track the measured check signs in the
Pauli frame with a fixed reference chain for $\bar Z$. In this frame identify the merged
patch's logical basis by $|0\rangle_L \mapsto (|00\rangle_L + (-1)^M |11\rangle_L)/\sqrt 2$ and
$|1\rangle_L \mapsto (|01\rangle_L + (-1)^M |10\rangle_L)/\sqrt 2$, and write $|\bar\chi\rangle = \bar X |\chi\rangle$. Then the merged
patch holds, up to normalization,

$$\alpha |\varphi\rangle + (-1)^M \beta |\bar\varphi\rangle.$$

Exchanging the roles of $X$ and $Z$, a *smooth merge*, with the intermediate qubits prepared in $|+\rangle$ between two smooth
boundaries, measures $\bar Z_1 \bar Z_2$. For a nonzero-probability outcome of eigenvalue $(-1)^M$,
use the corrected or tracked frame and identify $|b,b\oplus M\rangle_L$ with the merged
$|b\rangle_L$ for each $b\in\{0,1\}$.

## Depends on

- [Planar surface code](planar-surface-code.md)

## Proof depends on

- [Positive-operator-valued measurements and the Born rule](../../quantum-operations/povms-and-measurement-readout/povm-and-born-rule.md)

## Expansion

- Prove that the product of the new $X$-type check operators spanning the join of the two rough boundaries equals $\bar X_1 \bar X_2$ (Horsman et al., 2013, arXiv:1111.4022v3, Section 3.1).
- Prove that when an odd number of the new checks along the join report $-1$, tracking the remaining one in the Pauli frame, with a fixed reference chain for $\bar Z$, leaves the merged patch in its code space up to that recorded frame (Horsman et al., 2013, arXiv:1111.4022v3, Section 3.1).
- Prove that after the measurement of $\bar X_1 \bar X_2$ with outcome $M$ the two-patch logical state is proportional to $|\psi\rangle|\varphi\rangle + (-1)^M |\bar\psi\rangle|\bar\varphi\rangle$ (Horsman et al., 2013, arXiv:1111.4022v3, Section 3.1, equations (2) and (3)).
- Prove that the logical $\bar Z$ of the merged patch is the product $\bar Z_1 \bar Z_2$ of the logical $\bar Z$ operators of the two patches (Horsman et al., 2013, arXiv:1111.4022v3, Section 3.1, before equation (4)).
- Prove that the product of the new $Z$-type check operators spanning the join of two smooth boundaries equals $\bar Z_1 \bar Z_2$ (Horsman et al., 2013, arXiv:1111.4022v3, Section 3.1, before equation (7)).

## Sources

- C. Horsman, A. G. Fowler, S. Devitt and R. Van Meter, *Surface code quantum computing by lattice surgery*, New J. Phys. 14 (2012), 123011, arXiv:1111.4022v3, Section 3.1 (lattice merging, equations (2)–(7)).
