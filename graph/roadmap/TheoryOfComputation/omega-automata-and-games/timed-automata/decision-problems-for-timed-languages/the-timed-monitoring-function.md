# Observations and the timed monitoring function

The three-valued verdict a finite observation gives about a property of infinite timed words: already satisfied, already violated, or neither.

Following the source, a timed word, finite or infinite, has non-decreasing nonnegative timestamps: the first letter may occur at time $0$, several letters may occur at the same time, and time need not diverge. Write $T\Sigma^*$ and $T\Sigma^\omega$ for the finite and infinite timed words over $\Sigma$, and $\tau(\rho)$ for the last timestamp of $\rho$.

**Definition (observation).** An *observation* is a pair $(\rho, t)$ with $\rho \in T\Sigma^*$ a finite timed word and $t \ge \tau(\rho)$ a timepoint, the current time, which may be later than the last observed event. All timepoints in $\rho$ and $t$ are rational, observations being inputs to algorithms. Write $\rho \cdot_t \mu$ for the extension of $\rho$ by $\mu$ shifted to start at time $t$, that is, with every timestamp of $\mu$ increased by $t$, and $\rho \cdot \rho'$ as shorthand for $\rho \cdot_{\tau(\rho)} \rho'$.

**Definition (monitoring function).** For a property $\varphi \subseteq T\Sigma^\omega$ and an observation $(\rho, t)$, the *monitoring function* $V_\varphi(\rho, t)$ is $\top$ if $\rho \cdot_t \mu \in \varphi$ for every $\mu \in T\Sigma^\omega$; $\bot$ if $\rho \cdot_t \mu \notin \varphi$ for every $\mu \in T\Sigma^\omega$; and $?$ otherwise.

$V_\varphi(\rho)$ abbreviates $V_\varphi(\rho, \tau(\rho))$.

## Depends on

- [Timed words and timed languages](../timed-words-and-timed-languages.md)

## Proof depends on

None.

## Sources

- T. M. Grosen, S. Kauffman, K. G. Larsen and M. Zimmermann, "Time for Timed Monitorability", in *36th International Conference on Concurrency Theory (CONCUR 2025)*, Leibniz International Proceedings in Informatics 348, article 19, 2025, doi:[10.4230/LIPIcs.CONCUR.2025.19](https://doi.org/10.4230/LIPIcs.CONCUR.2025.19), whose numbering is used; also read in arXiv:2504.10008v3, which numbers the results differently: Section 2 for the timed words, Definition 5 (Observation) and Definition 6 (Timed Monitoring Function), which arXiv v3 numbers 1 and 2.
