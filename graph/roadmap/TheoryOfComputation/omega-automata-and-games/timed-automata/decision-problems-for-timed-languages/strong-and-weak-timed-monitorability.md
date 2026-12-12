# Strong and weak timed monitorability

Whether a verdict can always still be reached, however the observation continues, or merely can be reached from where it stands.

**Definition.** Fix an observation $(\rho, t)$ and a property $\varphi \subseteq T\Sigma^\omega$, and let $V_\varphi$ be the [monitoring function](the-timed-monitoring-function.md).

- $\varphi$ is *strongly $(\rho, t)$-monitorable* if for all $\rho' \in T\Sigma^*$ there exists $\rho'' \in T\Sigma^*$ with $V_\varphi(\rho \cdot_t \rho' \cdot \rho'') \in \{\top, \bot\}$.
- $\varphi$ is *weakly $(\rho, t)$-monitorable* if there exists $\rho'' \in T\Sigma^*$ with $V_\varphi(\rho \cdot_t \rho'') \in \{\top, \bot\}$.
- $\varphi$ is *strongly monitorable* if it is strongly $(\varepsilon, 0)$-monitorable, and *weakly monitorable* if it is weakly $(\varepsilon, 0)$-monitorable.

## Depends on

- [Observations and the timed monitoring function](the-timed-monitoring-function.md)

## Proof depends on

None.

## Sources

- T. M. Grosen, S. Kauffman, K. G. Larsen and M. Zimmermann, "Time for Timed Monitorability", in *36th International Conference on Concurrency Theory (CONCUR 2025)*, Leibniz International Proceedings in Informatics 348, article 19, 2025, doi:[10.4230/LIPIcs.CONCUR.2025.19](https://doi.org/10.4230/LIPIcs.CONCUR.2025.19), whose numbering is used; also read in arXiv:2504.10008v3, which numbers the results differently: Definition 9 (Timed Monitorability), which arXiv v3 numbers 3.
