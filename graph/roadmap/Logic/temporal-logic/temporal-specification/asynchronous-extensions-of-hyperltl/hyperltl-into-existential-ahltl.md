# HyperLTL embeds into existential asynchronous HyperLTL

Let $\varphi=Q_0x_0\cdots Q_{k-1}x_{k-1}\,\psi$ be a synchronous HyperLTL sentence, with $k\ge 1$, pairwise distinct trace variables $x_0,\ldots,x_{k-1}$, $Q_j\in\{\exists,\forall\}$ for $0\le j<k$, and quantifier-free temporal matrix $\psi$. Let $\dagger$ be a proposition not occurring in $\varphi$, enlarging the proposition alphabet if necessary. Then $\varphi$ is satisfiable if and only if the following existential-trajectory sentence is satisfiable:

$$
Q_0x_0\cdots Q_{k-1}x_{k-1}\,\mathsf E\left(\left(\bigwedge_{j=0}^{k-1}\mathbf G(\dagger_{x_j}\leftrightarrow\neg\mathbf X\dagger_{x_j})\right)\land\psi\right).
$$

In each sentence, the trace quantifiers range over a single nonempty set of infinite traces. The synchronous semantics evaluates $\psi$ from zero pointers with every pointer advancing at each temporal step, as on the lockstep schedule $t(i)=\{x_0,\ldots,x_{k-1}\}$ for every $i\in\mathbb N$. Variables not occurring in $\psi$ do not affect its evaluation. In the translated sentence, $\mathsf E$ selects a trajectory after the trace variables have been assigned. With proposition names coded by natural numbers, choosing the least unused name for $\dagger$ makes this a computable translation.

## Depends on

- [Asynchronous HyperLTL](asynchronous-hyperltl.md)

## Proof depends on

- [An alternating clock detects lockstep advancement](alternating-clock-detects-advancement.md)

## Sources

- G. Regaud and M. Zimmermann, "The Complexity of Asynchronous HyperLTL", Electronic Proceedings in Theoretical Computer Science 454 (GandALF 2026), doi:10.4204/EPTCS.454.13, arXiv:2606.06091v2, Section 3, proof of Theorem 2, p. 190 (recalling Bozzelli, Peron and Sánchez, Theorem 3).
