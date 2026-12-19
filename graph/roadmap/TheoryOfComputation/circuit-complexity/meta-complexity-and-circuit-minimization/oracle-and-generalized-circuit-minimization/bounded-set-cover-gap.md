# Gap hardness for bounded Set Cover

For every constant $\alpha\ge 1$ there is a positive integer $r$ with the following property. For every language $L\in\mathrm{NP}$, a deterministic polynomial-time algorithm maps $x$ to a threshold $k$ and an $r$-bounded Set Cover instance $(1^n,\mathcal S)$ such that

$$
\begin{aligned}
x\in L &\implies \operatorname{cover}([n],\mathcal S)\le k,\\
x\notin L &\implies \operatorname{cover}([n],\mathcal S)>\alpha k.
\end{aligned}
$$

The bound $r$ is chosen for the approximation factor and does not grow with the input.

## Depends on

- [The bounded Set Cover problem](bounded-set-cover-number.md)
- [The complexity class NP](../../../complexity-classes/the-classes-p-np-and-conp/np.md)

## Proof depends on

- [Bounding the set sizes in Feige’s reduction](bounded-set-size-in-feiges-reduction.md)

## Sources

- R. Ilango, B. Loff and I. C. Oliveira, [“NP-Hardness of Circuit Minimization for Multi-Output Functions”](https://doi.org/10.4230/LIPIcs.CCC.2020.22), CCC 2020, Theorem 8, p. 22:14 (attributed to Trevisan).
- L. Trevisan, [“Non-approximability Results for Optimization Problems on Bounded Degree Instances”](https://lucatrevisan.github.io/pubs/stoc01.pdf), STOC 2001, §3, “Feige’s Reduction and Set Cover”.
