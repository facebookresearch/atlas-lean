# Superpolynomial circuit lower bound for QP with a polynomial-hierarchy oracle

If $\mathrm{NP}\subseteq\mathrm{QP}$, where $\mathrm{QP}=\mathrm{DTIME}(n^{\mathrm{polylog}(n)})$, then $\mathrm{PH}\subseteq\mathrm{QP}$, and for some $k\in\mathbb{N}$ the class $\mathrm{QP}^{\Sigma_k^p}$ contains a language of superpolynomial circuit complexity; hence $\mathrm{NP}\subseteq\mathrm{QP}$ implies that $\mathrm{E}$ contains a family of Boolean functions not in P/poly.

## Expansion

Kabanets and Cai state both facts in the proof of their Theorem 15 and say only that the second "can be easily shown": the quasi-polynomial-time computation with a $\Sigma_k^p$ oracle can diagonalize against all circuits of a fixed super-polynomial size. A good expansion proves the unconditional circuit lower bound in $\mathrm{QP}^{\Sigma_k^p}$, in the style of Kannan's circuit-size lower bounds for the polynomial hierarchy, from a source that can be read, gives the collapse $\mathrm{NP}\subseteq\mathrm{QP}\Rightarrow\mathrm{PH}\subseteq\mathrm{QP}$ and the closure $\mathrm{QP}^{\mathrm{QP}}=\mathrm{QP}$, and states the final inclusion $\mathrm{QP}\subseteq\mathrm{E}$.

## Depends on

- [The class E](../../../complexity-classes/time-and-space-complexity-classes/e.md)
- [Polynomial time with polynomial advice](../../../complexity-classes/time-and-space-complexity-classes/ppoly.md)
- [The complexity class NP](../../../complexity-classes/the-classes-p-np-and-conp/np.md)

## Proof depends on

None.

## Sources

- Valentine Kabanets, Jin-Yi Cai, "Circuit Minimization Problem", *Proceedings of the 32nd Annual ACM Symposium on Theory of Computing (STOC)*, 2000, https://doi.org/10.1145/335305.335314; read in the full version dated 15 November 1999 (ECCC TR99-045), whose numbering is used here: Theorem 15, proof of statement 1.
