# Bias-aware minimum-weight perfect matching decoder for the $XZZX$ code

The bias-aware minimum-weight perfect matching (MWPM) decoder for the $XZZX$ surface code assigns anisotropic edge weights $w_Z = \ln((1 - p) / p_Z)$ along $Z$-chains and $w_X = \ln((1 - p) / p_X)$ along orthogonal $X$-chains (pairing open-patch defects either in pairs or to virtual boundary vertices), reducing to decoupled 1D matching as $\eta \to \infty$.

Consider the $XZZX$ surface code on a periodic torus $\Lambda_{L_x, L_z}$ or an open planar patch under i.i.d. biased Pauli noise with total rate $p \in (0, 1/2)$, $p_Z = p\eta / (\eta + 1)$, and $p_X = p_Y = p / (2(\eta + 1))$ ($\eta \in (0, \infty)$).

**(1) Anisotropic matching graph and boundary edges.** (Bonilla Ataides et al. 2021, Fig. 1(b–d, h) and Methods, Eq. (5).) Construct the weighted syndrome graph $G = (V_{\mathrm{check}} \cup V_{\mathrm{bdry}}, E, w)$, where $V_{\mathrm{check}}$ indexes measured stabilizer checks and $V_{\mathrm{bdry}}$ (empty on a periodic torus) consists of virtual boundary vertices for open patches. Edges fall into two directional families:

- *$Z$-chain edges* $e_Z(q)$ with weight $w_Z = \ln((1 - p) / p_Z) > 0$, joining the two checks carrying $X$ on a bulk qubit $q$ (along diagonal translation orbits on a rotated lattice, or horizontal rows on an unrotated patch), or joining the single measured check incident to a dangling $Z$-boundary qubit $q$ to its virtual boundary vertex in $V_{\mathrm{bdry}}$;
- *$X$-chain edges* $e_X(q)$ with weight $w_X = \ln((1 - p) / p_X) > 0$, joining the two checks carrying $Z$ on a bulk qubit $q$ (along orthogonal anti-diagonal orbits or vertical columns), or joining a dangling $X$-boundary qubit's single incident check to its virtual boundary vertex in $V_{\mathrm{bdry}}$.

In the bulk, a $Y_q = i X_q Z_q$ error excites four checks and decomposes into the crossing edge pair $(e_Z(q), e_X(q))$ (with two checks excited at open boundaries).

**(2) Minimum-weight matching rule and infinite-bias limit.** On a periodic torus, every Pauli error excites an even number of defects $D \subseteq V_{\mathrm{check}}$ and the decoder computes a minimum-weight perfect matching of $D$ in the shortest-path metric induced by $(w_Z, w_X)$. On an open patch, a single $Z$-error at a rough boundary can flip a single measured check, so $|D|$ may be odd; the decoder augments $D$ with one virtual boundary partner per defect (connected to $u \in D$ by the minimum-weight path from $u$ to $V_{\mathrm{bdry}}$ of cost $d_w(u, V_{\mathrm{bdry}})$, with zero-weight edges among virtual boundary partners) and finds a minimum-weight perfect matching on the augmented graph, thereby allowing each defect to pair either with another defect or to terminate at a boundary (Bonilla Ataides et al. 2021, Methods, Eq. (5)). As $\eta \to \infty$, $w_X / w_Z = \ln((1 - p)/p_X) / \ln((1 - p)/p_Z) \to \infty$, infinitely penalizing transitions between distinct $Z$-chains so the 2D MWPM decoder reduces to exact decoupled 1D matching on each $Z$-chain with threshold $p_c = 1/2$.

## Depends on

- [$XZZX$ surface code](xzzx-surface-code.md)
- [Threshold for minimum-weight decoding of the toric code](../topological-codes/threshold-for-minimum-weight-decoding-of-the-toric-code.md)

## Proof depends on

- [One-dimensional decoupling of the $XZZX$ surface code under pure dephasing](xzzx-surface-code-one-dimensional-decoupling-under-pure-dephasing.md)

## Sources

- J. P. Bonilla Ataides, D. K. Tuckett, S. D. Bartlett, S. T. Flammia and B. J. Brown, *The XZZX surface code*, Nat. Commun. 12 (2021), 2172 (`arXiv:2009.07851v3`), Results, Fig. 1(b–d, h), and Methods, Eq. (5). [https://doi.org/10.1038/s41467-021-22274-1](https://doi.org/10.1038/s41467-021-22274-1), [https://arxiv.org/abs/2009.07851v3](https://arxiv.org/abs/2009.07851v3)
