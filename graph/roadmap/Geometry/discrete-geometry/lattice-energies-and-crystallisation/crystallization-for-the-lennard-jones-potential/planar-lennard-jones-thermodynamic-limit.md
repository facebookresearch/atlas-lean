# Thermodynamic limit of the planar Lennard-Jones energy

For $N\ge1$ let $E(N)=\inf E_N(x_1,\dots,x_N)$, the infimum over all pairwise distinct $x_1,\dots,x_N\in\mathbb R^2$. The limit $e_\infty=\lim_{N\to\infty}E(N)/N$ exists and is finite, $e_\infty=\inf_{N\ge1}E(N)/N$, and $e_\infty<0$. The infimum has no lattice constraint and no confinement.

## Depends on

- [Lennard-Jones energy of finitely many points in the plane](planar-lennard-jones-energy.md)

## Proof depends on

- [Stability of the planar Lennard-Jones energy](planar-lennard-jones-stability.md), giving $E(N)\ge -CN$.
- The subadditivity $E(N+P)\le E(N)+E(P)$, obtained by sending $P$ of the points to infinity, and Fekete's subadditive lemma.
- The bound $E(N)/N\le\frac{E(2)}2\left(1-\frac1N\right)<0$ for $N\ge2$, where $E(2)=\min V_{\mathrm{LJ}}<0$.

## Sources

- Xavier Blanc and Mathieu Lewin, *The crystallization conjecture: a review*, arXiv:1504.01153v2 (2015), §1.2, equations (2) and (4)–(5), and §1.3, equations (8)–(9) and the paragraph after them. <https://arxiv.org/abs/1504.01153v2>
