# Ajtai–Fagin theorem: directed reachability is not expressible in Monadic NP

Restricting the existential second-order quantifiers of $\mathsf{NP}$ to unary (monadic) predicates cannot express directed $s$-$t$ connectivity on finite graphs.

**Theorem (Ajtai and Fagin, 1990).** Let $\mathsf{Monadic\ NP}$ (monadic existential second-order logic, $\exists \mathsf{MSO}$) be the class of properties of finite relational structures definable by sentences of the form $\exists S_1 \cdots \exists S_k \, \varphi(S_1, \dots, S_k)$ where each $S_i$ is a unary relation symbol and $\varphi$ is first-order (where structures are finite directed graphs with two distinguished vertices $s, t$). Then directed $s$-$t$ reachability (deciding whether a finite directed graph with distinguished vertices $s, t$ contains a directed path from $s$ to $t$) is not in $\mathsf{Monadic\ NP}$.

## Depends on

- [Satisfaction of an existential second-order sentence](fagin-esosat.md)
- [First-order formulas over graphs](fagin-fo.md)

## Proof depends on

- [Ehrenfeucht–Fraïssé theorem](../finite-model-theory/ehrenfeuchtfraisse-theorem.md)

## Expansion

Formalize monadic existential second-order logic ($\exists \mathsf{MSO}$) on directed graphs with distinguished vertices $s, t$, and the Ajtai–Fagin game for proving non-expressibility in $\mathsf{Monadic\ NP}$: Spoiler picks a number of monadic colors $c$ and quantifier rank $r$; Duplicator chooses a YES instance $G_0$; Spoiler colors $G_0$ with $c$ colors; Duplicator constructs a NO instance $G_1$ and colors $G_1$ with $c$ colors; and Spoiler and Duplicator play the $r$-round Ehrenfeucht–Fraïssé game ([the Ehrenfeucht–Fraïssé theorem](../finite-model-theory/ehrenfeuchtfraisse-theorem.md)) on the colored graphs. Construct Duplicator's randomized YES graph $G_0$ (sparse high-girth directed graphs with long cycles and chords) and prove that for every coloring chosen by Spoiler, Duplicator can delete a small edge cut to form a disconnected NO graph $G_1$ satisfying $G_0 \equiv_r G_1$ with positive probability, separating directed reachability from $\mathsf{Monadic\ NP}$. (As an immediate consequence, since directed non-reachability is in $\mathsf{Monadic\ NP}$ via a single unary cut predicate containing $s$, omitting $t$, and closed under outgoing edges, $\mathsf{Monadic\ NP}$ is not closed under complementation.)

## Sources

- M. Ajtai and R. Fagin, "Reachability is harder for directed than for undirected finite graphs", *Journal of Symbolic Logic* 55(1) (1990), 113–150.
