# Concept inclusions as constraint expressions in ALCSCC++

Let $C$ and $D$ be concepts of $\mathcal{ALCSCC}^{++}$ or of $\mathcal{ALCISCC}^{++}$, and let $\mathcal I$ be a finite interpretation with domain $\Delta^{\mathcal I}$. The constraint expression $\mathrm{sat}(C \subseteq D)$, with the concepts $C$ and $D$ as set variables, has the extension

$$
\mathrm{sat}(C \subseteq D)^{\mathcal I} =
\begin{cases} \Delta^{\mathcal I} & \text{if } C^{\mathcal I} \subseteq D^{\mathcal I}, \\ \emptyset & \text{otherwise.} \end{cases}
$$

More generally, if $\mathit{con}$ is a set or cardinality constraint whose set variables are concepts only, without role names or inverse roles, then $\mathrm{sat}(\mathit{con})^{\mathcal I}$ is $\Delta^{\mathcal I}$ or $\emptyset$, according to whether the extensions of these concepts satisfy $\mathit{con}$.

Consequently, for finitely many such constraints $\mathit{con}_1, \dots, \mathit{con}_m$ the concept $\mathrm{sat}(\mathit{con}_1) \sqcap \dots \sqcap \mathrm{sat}(\mathit{con}_m)$ is satisfiable if and only if some finite interpretation satisfies all of them.

## Depends on

- [The description logic ALCSCC++ with global and local cardinality constraints](alcscc-with-global-and-local-cardinality.md)
- [Semantics](semantics.md)
- [Satisfiable](satisfiable.md)

## Expansion

A good expansion first compares the statement with the way in which the paper of Baader, Bednarczyk and Rudolph expresses terminologies by concepts, and finds its locator there.

## Sources

- F. Baader, B. Bednarczyk and S. Rudolph, *Satisfiability and Query Answering in Description Logics with Global and Local Cardinality Constraints*, in ECAI 2020, Frontiers in Artificial Intelligence and Applications 325, IOS Press, 2020, 616–623, <https://doi.org/10.3233/FAIA200146>, §2, Definition 1, p. 617 (not read; unverified), for constraint expressions and the global interpretation of concepts in them.

The main result is derived here.
