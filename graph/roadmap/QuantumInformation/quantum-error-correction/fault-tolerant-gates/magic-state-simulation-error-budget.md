# Abort and error bounds for budgeted magic-state simulation

Consider a circuit with an integer $L\ge2$ of non-Clifford gates and otherwise ideal operations. Suppose that, with ideal magic states, each gate simulation without a cutoff terminates successfully almost surely and implements the intended gate exactly, and that, for every integer $K\ge1$, it needs more than $K$ resource states with probability at most $C e^{-\alpha K}$, uniformly over the data input. The constants $C,\alpha>0$ are independent of $L$ and $K$. For a chosen per-gate budget $K\ge1$, abort on any request beyond that budget; nothing else can abort a simulation. For each requested pure one-qubit magic state $|M\rangle$, supply a fresh independent state $(1-\varepsilon)|M\rangle\langle M|+\varepsilon|M^\perp\rangle\langle M^\perp|$, where $|M^\perp\rangle$ is a unit vector orthogonal to $|M\rangle$ and $0\le\varepsilon\le1$. For any final measurement with finitely many outcomes, the simulated output distribution differs from the ideal circuit's by total variation distance at most $LCe^{-\alpha K}+LK\varepsilon$. Total variation distance is half the sum of the absolute differences of the outcome probabilities, with abort included as an extra outcome of ideal probability zero. Thus for every tolerance $\delta\in(0,1)$ there exist constants $c,b>0$ depending only on $C,\alpha,\delta$ such that, for every integer $L\ge2$, choosing $K=\lceil c\log L\rceil$ and any $\varepsilon\in[0,1]$ with $\varepsilon\le b/(L\log L)$ gives total variation distance at most $\delta$. Here $\log$ denotes the natural logarithm.

## Depends on

- [Magic states](magic-state.md)

## Proof depends on

None.

## Sources

- S. Bravyi and A. Kitaev, "Universal quantum computation with ideal Clifford gates and noisy ancillas", Phys. Rev. A 71 (2005), 022316, arXiv:quant-ph/0403025v2, Section IV, pp. 5–6, Eq. (5) and note [33].
