# Schwarz bound for the deviation of a macroscopic observable

The deviation of a macroscopic observable's expectation from its microcanonical value is controlled, uniformly over all such observables, by a weighted sum of the squared deviations of the subspace weights from their dimension fractions.

Let $\mathcal H$ be a complex Hilbert space of finite dimension $D \ge 1$ and $\{\mathcal H_\nu\}_{\nu = 1}^{n}$ an orthogonal decomposition of $\mathcal H$ into subspaces of dimensions $d_\nu \ge 1$ with orthogonal projections $P_\nu$, and let $\rho_{mc} = I/D$. For every unit vector $\psi \in \mathcal H$ and all real $a_1, \dots, a_n$, the operator $A = \sum_\nu a_\nu P_\nu$ satisfies

$$
\big( \langle \psi, A \psi \rangle - \operatorname{tr}(\rho_{mc} A) \big)^2 \le \operatorname{tr}(\rho_{mc} A^2) \sum_{\nu = 1}^{n} \frac{D}{d_\nu} \Big( \|P_\nu \psi\|^2 - \frac{d_\nu}{D} \Big)^2 ,
$$

where $\operatorname{tr}(\rho_{mc} A) = \sum_\nu a_\nu d_\nu / D$ and $\operatorname{tr}(\rho_{mc} A^2) = \sum_\nu a_\nu^2 d_\nu / D$.

## Depends on

None.

## Proof depends on

None.

## Sources

- J. von Neumann, "Proof of the ergodic theorem and the H-theorem in quantum mechanics", translated by R. Tumulka, *The European Physical Journal H* 35 (2010), 201–237; arXiv:1003.2133v2, §2.2, Eqs. (63)–(69) (the translation's numbering): the Schwarz-inequality estimate of the deviation of a macroscopic observable's expectation, whose first factor is the microcanonical average of $A^2$; the statement above is its case of a single energy shell. [doi:10.1140/epjh/e2010-00008-5](https://doi.org/10.1140/epjh/e2010-00008-5)
- J. von Neumann, "Beweis des Ergodensatzes und des H-Theorems in der neuen Mechanik", *Zeitschrift für Physik* 57 (1929), 30–70. [doi:10.1007/BF01339852](https://doi.org/10.1007/BF01339852)
