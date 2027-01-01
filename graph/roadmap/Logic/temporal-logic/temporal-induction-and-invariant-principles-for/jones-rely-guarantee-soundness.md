# Jones's rely–guarantee method and its soundness

The rely–guarantee proof rules for shared-variable concurrent programs, whose parallel rule requires each component's postcondition to be stable under the interference of the other component and the environment, are sound and relatively complete for partial correctness.

**Theorem (Jones, 1983; Xu, de Roever and He, 1997).** A rely–guarantee specification of a program $P$ is a quadruple $(\mathit{pre}, \mathit{rely}, \mathit{guar}, \mathit{post})$ of a precondition and a postcondition on states and two binary relations on states. Computations of $P$ interleave program steps of $P$ with environment steps, and environment steps may also occur after $P$ has terminated, until the enclosing composition terminates. $P$ satisfies the specification if every computation of $P$ that starts in $\mathit{pre}$ and in which every environment step satisfies $\mathit{rely}$ has only program steps satisfying $\mathit{guar}$ and, if it terminates, ends in a state satisfying $\mathit{post}$. A predicate $q$ is *stable* under a relation $\rho$ if $q(s)$ and $\rho(s, s')$ imply $q(s')$. The parallel rule infers $(\mathit{pre}, \mathit{rely}, \mathit{guar}, \mathit{post}_1 \wedge \mathit{post}_2)$ for $P_1 \parallel P_2$ from the premises: $P_1$ satisfies $(\mathit{pre}, \mathit{rely} \vee \mathit{guar}_2, \mathit{guar}_1, \mathit{post}_1)$; $P_2$ satisfies $(\mathit{pre}, \mathit{rely} \vee \mathit{guar}_1, \mathit{guar}_2, \mathit{post}_2)$; $\mathit{guar}_1 \vee \mathit{guar}_2 \Rightarrow \mathit{guar}$; $\mathit{post}_1$ is stable under $\mathit{rely} \vee \mathit{guar}_2$; and $\mathit{post}_2$ is stable under $\mathit{rely} \vee \mathit{guar}_1$. Together with the rules for sequential constructs, which carry the corresponding stability premises for intermediate assertions, and a consequence rule, the proof system is sound with respect to this semantics and, with auxiliary variables, complete relative to the validity of assertions over an expressive domain (Xu, de Roever and He).

## Expansion

In this semantics a computation of a component continues with environment steps until the composition terminates, so its postcondition has to hold at the end of the composition and not only at the moment when the component itself terminates. Stability of the postcondition is a sufficient condition for this. For example, let $P_1 = \mathit{skip}$ with precondition $x = 0$ and $\mathit{post}_1$ the assertion $x = 0$, and let $P_2$ be the assignment $x := 1$ with a guarantee permitting that write. If $P_1$ runs first, $\mathit{post}_1$ holds when $P_1$ terminates but is destroyed by the later step of $P_2$. The rule does not apply: the stability premise for $\mathit{post}_1$ under $\mathit{guar}_2$ fails, and the premise that $P_1$ satisfies its specification fails as well, because the computation of $P_1$ that ends with the step of $P_2$ violates $\mathit{post}_1$. (So the example does not show that stability has to be required in addition to the premises on the components.) Soundness is proved over the interleaving semantics by induction on the derivation; for the parallel rule an induction on the length of the computation shows that each component's environment steps, consisting of the other component's steps and external steps, satisfy the corresponding rely condition, and stability carries each postcondition from the component's termination to the end of the composition. Relative completeness constructs the strongest guarantees and reachable-state assertions under a given rely, expressible over an expressive domain, using auxiliary variables.

Key unstated prerequisites needed before this node is ready for formalization:

- Interleaving semantics with environment steps, including steps after a component terminates
- Stability of assertions under rely and guarantee relations
- Auxiliary variables and expressiveness for relative completeness

## Depends on

None.

## Proof depends on

- [Cook's relative completeness theorem for Hoare logic](../../../ComputerScience/program-logics-and-verification/hoare-style-program-logics-and-verification-conditions/hoare-logic/cook-s-relative-completeness-theorem-for-hoare.md)

## Sources

- C. B. Jones, "Tentative steps toward a development method for interfering programs", ACM Transactions on Programming Languages and Systems 5(4) (1983), 596–619, [doi:10.1145/69575.69577](https://doi.org/10.1145/69575.69577) (the rely–guarantee rules).
- Q. Xu, W.-P. de Roever and J. He, "The rely-guarantee method for verifying shared variable concurrent programs", Formal Aspects of Computing 9(2) (1997), 149–174, [doi:10.1007/BF01211617](https://doi.org/10.1007/BF01211617) (semantics, stability side conditions, soundness and relative completeness).
