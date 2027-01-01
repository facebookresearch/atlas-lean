# Oppositely marked two-step paths have the same endpoint

**Lemma (Gómez Álvarez and Rudolph, §5.2, argument after Theorem 29).** In a model of the [rigid-role pointer TBox](rigid-role-pointer-tbox.md) with $E$ rigid, let $x,u,v,y,z$ be domain elements. Suppose $(x,u)$, $(u,y)$, $(x,v)$, and $(v,z)$ belong to the interpretation of $E$ in some precisification (equivalently, in every precisification). If $u$ and $z$ belong to $\mathtt{Even}$ in every precisification and $v$ and $y$ belong to $\mathtt{Odd}$ in every precisification, then $y=z$.

## Proof

The first inclusion gives a precisification in which $x$ belongs to $\mathtt{Pick}$. Both paths are present there because $E$ is rigid. The second inclusion, applied along $x,u,y$, makes $y$ a $\mathtt{Point}$-successor of the element named by $o$. The third, applied along $x,v,z$, makes $z$ a $\mathtt{Point}$-successor of that same element. Functionality of $\mathtt{Point}$ gives $y=z$.

## Depends on

- [The rigid-role pointer TBox](rigid-role-pointer-tbox.md)
- [Satisfaction of monodic standpoint ALCOIF TBoxes](semantics-of-monodic-standpoint-alcoif.md)
- [Rigid predicates of a standpoint structure](rigid-predicates.md)

## Sources

- L. Gómez Álvarez and S. Rudolph, “Putting Perspective into OWL [sic]: Complexity-Neutral Standpoint Reasoning for Ontology Languages via Monodic S5 over Counting Two-Variable First-Order Logic”, *Proceedings of the 22nd International Conference on Principles of Knowledge Representation and Reasoning (KR 2025)*, pp. 366–375, [doi:10.24963/kr.2025/36](https://doi.org/10.24963/kr.2025/36), §5.2, p. 374, the explanation of the common endpoint following the three inclusions after Theorem 29.
