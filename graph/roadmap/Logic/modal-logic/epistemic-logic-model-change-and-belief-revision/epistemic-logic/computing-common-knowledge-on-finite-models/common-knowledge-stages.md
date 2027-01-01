# Finite stages of the common-knowledge iteration

Let $M$ be an [epistemic model](../model.md) with nonempty set of worlds $W$, let $G$ be a
possibly empty set of agents and let $S \subseteq W$ be an event. Write $w R_G v$ for
[one step by a group member](../group-rel.md): $w R_i v$ for some $i \in G$, where $R_i$ is
the accessibility relation of agent $i$.

For $X \subseteq W$, put $E_G(X) = \{w \in W : \forall v \in W,\ w R_G v \implies v \in X\}$.
The stages of common knowledge of $S$ are the sets $X_k$ for $k \in \mathbb{N}$ defined by

$$X_0 = S, \qquad X_{k+1} = S \cap E_G(X_k).$$

A world with no successors under $R_G$ passes the successor test vacuously, but must still
belong to $S$. In particular, if $G$ is empty then every stage is $S$.

The definition needs no finiteness assumption. To decide membership in a stage by scanning
worlds and group members, take finite enumerations of $W$ and $G$, decidable membership in
$S$ and decidable relations $R_i$ for $i \in G$. Agents outside $G$ need not be enumerated.

## Sources

- R. Rendsvig, J. Symons and Y. Wang, [*Epistemic Logic*](https://plato.stanford.edu/archives/sum2025/entries/logic-epistemic/),
  Stanford Encyclopedia of Philosophy, Summer 2025, §3.2 (not read; unverified).
- J. Bradfield and I. Walukiewicz, “The mu-calculus and Model Checking”,
  *Handbook of Model Checking*, Springer, 2018, [author manuscript](https://www.labri.fr/perso/igw/Papers/igw-mu.pdf),
  §2.1, pp. 4–5 (not read; unverified).
