# Executions with system, environment and shared processes

Fix a finite alphabet $A=A_{\mathrm s}\uplus A_{\mathrm e}$ of system and environment actions. A process population consists of three pairwise disjoint finite sets $P_{\mathrm s}$, $P_{\mathrm e}$ and $P_{\mathrm{se}}$. Only System can act on the first set, only Environment on the second, and either player on the third. Any of the sets may be empty.

A system event is a pair in $\Sigma_{\mathrm s}=A_{\mathrm s}\times(P_{\mathrm s}\cup P_{\mathrm{se}})$; an environment event is a pair in $\Sigma_{\mathrm e}=A_{\mathrm e}\times(P_{\mathrm e}\cup P_{\mathrm{se}})$. An execution is a finite word (possibly empty) or an infinite sequence over $\Sigma_{\mathrm s}\cup\Sigma_{\mathrm e}$. Each event records both its action and the identity of the process that performed it. A process need not occur in the execution.

## Depends on

None.

## Proof depends on

None.

## Sources

- B. Bérard, B. Bollig, M. Lehaut and N. Sznajder, [Parameterized Synthesis for Fragments of First-Order Logic over Data Words](https://doi.org/10.1007/978-3-030-45231-5_6), FoSSaCS 2020, §2, “Executions”.
