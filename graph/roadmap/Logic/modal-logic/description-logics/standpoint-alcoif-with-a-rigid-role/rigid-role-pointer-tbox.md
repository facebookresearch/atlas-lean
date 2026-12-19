# The rigid-role pointer TBox

**Definition (Gómez Álvarez and Rudolph, §5.2, after Theorem 29).** In [monodic standpoint ALCOIF](monodic-standpoint-alcoif.md), take $E$ as the distinguished rigid role name, $\mathtt{Point}$ as a second role name, $o$ as a constant, and $\mathtt{Even}$, $\mathtt{Odd}$, and $\mathtt{Pick}$ as concept names. The pointer TBox consists of the functionality axiom $\mathit{func}(\mathtt{Point})$ and the following three general concept inclusions:

$$
\begin{aligned}
\top &\sqsubseteq (\exists E.\square_*\mathtt{Even})\sqcap(\exists E.\square_*\mathtt{Odd})\sqcap\lozenge_*\mathtt{Pick},\\
\mathtt{Pick} &\sqsubseteq \forall E.\bigl(\neg\mathtt{Even}\sqcup\forall E.(\neg\mathtt{Odd}\sqcup\exists\mathtt{Point}^{-}.\{o\})\bigr),\\
\mathtt{Pick} &\sqsubseteq \forall E.\bigl(\neg\mathtt{Odd}\sqcup\forall E.(\neg\mathtt{Even}\sqcup\exists\mathtt{Point}^{-}.\{o\})\bigr).
\end{aligned}
$$

Here $\square_*$ and $\lozenge_*$ range over all precisifications, $\mathtt{Point}^{-}$ is the inverse role, and $\{o\}$ is the nominal denoting the singleton of the element named by $o$.

## Depends on

- [Concepts, functionality axioms and TBoxes of monodic standpoint ALCOIF](monodic-standpoint-alcoif.md)
- [Satisfiability of monodic standpoint ALCOIF TBoxes with one rigid role](satisfiability-with-a-rigid-role.md)

## Sources

- L. Gómez Álvarez and S. Rudolph, “Putting Perspective into OWL [sic]: Complexity-Neutral Standpoint Reasoning for Ontology Languages via Monodic S5 over Counting Two-Variable First-Order Logic”, *Proceedings of the 22nd International Conference on Principles of Knowledge Representation and Reasoning (KR 2025)*, pp. 366–375, [doi:10.24963/kr.2025/36](https://doi.org/10.24963/kr.2025/36), §5.2, p. 374, the functionality axiom and three displayed inclusions immediately after Theorem 29.
