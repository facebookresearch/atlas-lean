# Algorithmic stackability

Let $G$ be a group with a finite inverse-closed generating set $X$ excluding the identity. It is **algorithmically stackable over $X$** if there is a spanning tree $T$ of its Cayley graph with a bounded flow function whose stacking map $\phi$ has decidable graph. More precisely, writing $y_g$ for the word along the simple tree path from $1$ to $g$, the set to be decided is

$$
\{(y_g,a,\phi(y_g,a)):g\in G,\ a\in X\}\subseteq X^*\times X\times X^*.
$$

An algorithm must halt and answer correctly for every triple of two words and an intervening letter, even if the first word is not a tree normal form. A group is **algorithmically stackable** if such a generating set exists.

## Remarks

The source's claims beyond the statement above. Hermiller and Martínez-Pérez, Definition 1.1(iii) and §2.2, call $G$ **autostackable over $X$** if one can choose the tree and bounded flow so that the graph is synchronously regular. Regard the middle letter as a one-letter word. Pad the shorter words on the right with a new symbol to the length of the longest, and read the three rows column by column. The resulting language of column words must be accepted by a finite automaton.

## Depends on

- [Stackable group](stackable-group.md)
- [Decidability by multi-stack machines](../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

None.

## Sources

- S. Hermiller and C. Martínez-Pérez, [*HNN extensions and stackable groups*](https://shermiller.github.io/Susan_Hermiller/webppr/stackablehnn.pdf), Groups, Geometry, and Dynamics 12 (2018), 1123–1158, Definition 1.1(ii)–(iii), §2, opening paragraph, and §2.2 (pp. 2, 5–6 of the authors' copy).
