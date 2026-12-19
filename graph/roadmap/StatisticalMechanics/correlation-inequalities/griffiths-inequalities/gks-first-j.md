# Griffiths' first inequality for inhomogeneous couplings

Let $V$ be a finite set, $E$ a finite set of unordered pairs of elements of $V$ (loops $\{x, x\}$ allowed), $J$ real couplings on the pairs and $h \colon V \to \mathbb{R}$ site fields, with $J_e \ge 0$ for every $e \in E$ and $h_x \ge 0$ for every $x$. For all
$A \subseteq V$, the [Gibbs expectation](exp-j.md) $\langle \cdot \rangle_{E, J, h}$ with weights $\exp\bigl(\sum_{e \in E} J_e \sigma_e + \sum_x h_x \sigma_x\bigr)$, $\sigma_{\{x,y\}} = \sigma_x \sigma_y$, satisfies

$$\langle \sigma_A \rangle_{E,J,h} \ge 0,$$

where $\sigma_A$ is the [spin product](spin-prod.md) over $A$: the pair-coupling-and-site-field special case of Kelly and Sherman's general many-spin-interaction GKS I inequality.

(R. B. Griffiths, "Correlations in Ising ferromagnets. I", J. Math. Phys. 8 (1967) 478–483, for a purely ferromagnetic interaction with arbitrary nonnegative pair couplings $J_{ij} \ge 0$ and zero field; R. B. Griffiths, "Correlations in Ising ferromagnets. II. External magnetic fields", J. Math. Phys. 8 (1967) 484–489, extending the first paper's results to a nonzero field; D. G. Kelly and S. Sherman, "General Griffiths' inequalities on correlations in Ising ferromagnets", J. Math. Phys. 9 (1968) 466–484, the general many-spin-interaction form ($\langle \sigma_A \rangle \ge 0$ for arbitrary nonnegative couplings $J_A \ge 0$ on every subset $A$); S. Friedli and Y. Velenik, *Statistical Mechanics of Lattice Systems*, Cambridge University Press, 2017, Theorem 3.49, p. 127 (the general form stated and proved, credited there to Kelly and Sherman), [doi:10.1017/9781316882603](https://doi.org/10.1017/9781316882603)).
