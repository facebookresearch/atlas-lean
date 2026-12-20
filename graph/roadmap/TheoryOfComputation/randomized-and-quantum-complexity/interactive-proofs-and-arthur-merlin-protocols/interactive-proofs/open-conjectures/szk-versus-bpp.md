# SZK versus BPP

Does statistical zero knowledge contain problems outside bounded-error probabilistic polynomial time? The question asks whether $\mathsf{BPP} \subsetneq \mathsf{SZK}$, together with the related questions of how $\mathsf{SZK}$ sits relative to $\mathsf{NP}$ and $\mathsf{coNP}$.

$\mathsf{SZK}$ is the class of promise problems $\Pi = (\Pi_{\mathrm{yes}}, \Pi_{\mathrm{no}})$ with an interactive proof between a computationally unbounded prover and a probabilistic polynomial-time verifier, with completeness and soundness errors at most $1/3$, such that for every probabilistic polynomial-time verifier strategy $V^*$ some probabilistic polynomial-time simulator produces, on every $x \in \Pi_{\mathrm{yes}}$, an output within statistical distance negligible in $|x|$ of the view of $V^*$. $\mathsf{BPP}$ is the corresponding class of promise problems decided by probabilistic polynomial-time machines with error at most $1/3$. Always $\mathsf{BPP} \subseteq \mathsf{SZK}$, since the verifier can decide alone.

**Question.** Is $\mathsf{SZK} \ne \mathsf{BPP}$?

**Related questions.** Comparisons with $\mathsf{NP}$ and $\mathsf{coNP}$ use promise semantics. Write $\mathsf{prNP}$ for the promise problems $(\Pi_{\mathrm{yes}}, \Pi_{\mathrm{no}})$ with a polynomial $p$ and a deterministic polynomial-time verifier $V$ such that every $x \in \Pi_{\mathrm{yes}}$ has some $w$ with $|w| \le p(|x|)$ and $V(x, w) = 1$, while no $x \in \Pi_{\mathrm{no}}$ has one; write $\mathsf{prcoNP}$ for the promise problems whose swap $(\Pi_{\mathrm{no}}, \Pi_{\mathrm{yes}})$ is in $\mathsf{prNP}$; and identify a language $L$ with the promise problem $(L, \{0,1\}^* \setminus L)$. Is every language in $\mathsf{NP}$ in $\mathsf{SZK}$? Is $\mathsf{SZK} \subseteq \mathsf{prNP}$, or $\mathsf{SZK} \subseteq \mathsf{prNP} \cap \mathsf{prcoNP}$?

## Depends on

- [Promise-SZK and HVSZK: statistical zero-knowledge proofs for promise problems](../statistical-zero-knowledge-structure/promise-szk-and-hvszk.md)
- [BPP](../../../../complexity-classes/time-and-space-complexity-classes/bpp.md)

## Proof depends on

None.

## What would settle it

- A proof that a promise problem in $\mathsf{SZK}$, for instance the complete problem Statistical Difference of Sahai and Vadhan, has no probabilistic polynomial-time algorithm would prove $\mathsf{SZK} \ne \mathsf{BPP}$. This implies $\mathsf{P} \ne \mathsf{NP}$: if $\mathsf{P} = \mathsf{NP}$ then $\mathsf{SZK}$ is contained in the promise version of $\mathsf{AM}$, hence in the promise version of $\Pi_2^p$, which then equals the class of promise problems decidable in deterministic polynomial time.
- A probabilistic polynomial-time algorithm for Statistical Difference would prove $\mathsf{SZK} = \mathsf{BPP}$ and would in particular solve Graph Isomorphism and Quadratic Residuosity in $\mathsf{BPP}$.

## Status

As of 2026-12-12, the sources cited below pose this as an open question in the versions cited; this page does not certify its present status. Known: $\mathsf{SZK}$ is closed under complement (Okamoto) and $\mathsf{SZK} \subseteq \mathsf{AM} \cap \mathsf{coAM}$ (Fortnow; Aiello and Håstad), where these classes are taken as promise classes, so containment of every $\mathsf{NP}$ language in $\mathsf{SZK}$ would collapse the polynomial hierarchy (see [SZK cannot contain NP unless the polynomial hierarchy collapses to its second level](../statistical-zero-knowledge-structure/szk-not-np-hard-unless-ph-collapses.md)). Graph Non-Isomorphism lies in $\mathsf{SZK}$ but is not known to lie in $\mathsf{NP}$. Relative to an oracle, $\mathsf{SZK}$ is not contained in $\mathsf{BQP}$, by the quantum query lower bound for the collision problem of Aaronson and Shi.

## Sources

- S. Goldwasser, S. Micali and C. Rackoff, "The knowledge complexity of interactive proof systems", *SIAM Journal on Computing* 18(1) (1989), 186–208, https://doi.org/10.1137/0218012.
- L. Fortnow, "The complexity of perfect zero-knowledge", *Proceedings of the 19th Annual ACM Symposium on Theory of Computing (STOC 1987)*, 204–209, https://doi.org/10.1145/28395.28418.
- W. Aiello and J. Håstad, "Statistical zero-knowledge languages can be recognized in two rounds", *Journal of Computer and System Sciences* 42(3) (1991), 327–345, https://doi.org/10.1016/0022-0000(91)90006-Q.
- T. Okamoto, "On relationships between statistical zero-knowledge proofs", *Journal of Computer and System Sciences* 60(1) (2000), 47–108, https://doi.org/10.1006/jcss.1999.1664.
- A. Sahai and S. Vadhan, "A complete problem for statistical zero knowledge", *Journal of the ACM* 50(2) (2003), 196–249, https://doi.org/10.1145/636865.636868.
- S. Aaronson and Y. Shi, "Quantum lower bounds for the collision and the element distinctness problems", *Journal of the ACM* 51(4) (2004), 595–605, https://doi.org/10.1145/1008731.1008735.
