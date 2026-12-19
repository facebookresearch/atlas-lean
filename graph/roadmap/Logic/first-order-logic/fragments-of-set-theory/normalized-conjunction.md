# Normalized $\forall^{\pi}_{0,2}$-conjunctions

A *normalized $\forall^{\pi}_{0,2}$-conjunction* is a conjunction $\psi_1 \wedge \cdots \wedge \psi_k$ of simple prenex formulas of the language [$\forall^{\pi}_{0,2}$](language-forall-pi-0-2.md) of the universal form

$$
(\forall x_1 \in z_1) \cdots (\forall x_h \in z_h)(\forall [x_{h+1}, y_{h+1}] \in f_{h+1}) \cdots (\forall [x_n, y_n] \in f_n)\, \delta,
$$

with $0 \le h \le n$, set variables $x_i, y_i, z_i$, map variables $f_j$, a quantifier-free formula $\delta$, and no quantified variable among the domain variables $z_1, \ldots, z_h$. A conjunct with $n = 0$ is a quantifier-free formula. A normalized $\forall^{\pi}_{0,2}$-conjunction is a formula of $\forall^{\pi}_{0,2}$, and a [pair-aware interpretation](pair-aware-interpretation.md) is a model of it if and only if it is a model of each conjunct.

## Remarks

The source's claims beyond the statement above. A normalization through disjunctive normal form reduces satisfiability of $\forall^{\pi}_{0,2}$-formulas to satisfiability of conjunctions of simple prenex formulas of the forms (3) and (4). A conjunction $\psi \wedge (\exists x_1 \in z_1) \cdots (\exists x_h \in z_h)(\exists [x_{h+1}, y_{h+1}] \in f_{h+1}) \cdots (\exists [x_n, y_n] \in f_n)\,\delta$ has a model exactly when $\psi \wedge \delta'_+$ has one, where $\delta'_+$ arises from the quantifier-free formula $\delta_+ = \bigwedge_{i=1}^{h} x_i \in z_i \wedge \bigwedge_{j=h+1}^{n} [x_j, y_j] \in f_j \wedge \delta$ once the quantified variables $x_1, \ldots, x_n, y_{h+1}, \ldots, y_n$ are suitably renamed. So satisfiability of $\forall^{\pi}_{0,2}$-formulas reduces to satisfiability of normalized conjunctions (p. 228).

## Depends on

- [The two-sorted language $\forall^{\pi}_{0,2}$ of sets and maps with restricted quantifiers](language-forall-pi-0-2.md)
- [Pair-aware interpretations of set and map variables](pair-aware-interpretation.md)

## Proof depends on

None.

## Sources

- D. Cantone and C. Longo, "A decidable quantified fragment of set theory with ordered pairs and some undecidable extensions", in M. Faella and A. Murano (eds.), *Games, Automata, Logics and Formal Verification (GandALF 2012)*, Electronic Proceedings in Theoretical Computer Science 96, 2012, pp. 224–237, <https://doi.org/10.4204/EPTCS.96.17> (CC BY), read in arXiv:1210.2461v1, the copy EPTCS deposited, with its published page numbers: §3, pp. 227–228.
