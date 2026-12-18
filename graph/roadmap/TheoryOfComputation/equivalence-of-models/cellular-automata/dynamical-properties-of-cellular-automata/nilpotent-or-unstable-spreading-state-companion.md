# A cellular automaton with a spreading state has a nilpotent or unstable companion

From a cellular automaton with a spreading state one builds a second one, again with a spreading state, that is nilpotent exactly when the first is and unstable whenever the first is not. The source states it as an existence claim and proves it by the construction below.

**Lemma.** Let $(A^{\mathbb{Z}}, F)$ be a one-dimensional [cellular automaton](limit-sets-and-attractors-of-cellular-automata.md) of radius $r \ge 1$ with local rule $f$ and a spreading state $s \in A$. Let $s' \notin A$, let $B = A \cup \{s'\}$, and let $(B^{\mathbb{Z}}, G)$ be the cellular automaton of radius $r$ whose local rule $g : B^{2r+1} \to B$ is

$$
g(x_1, \dots, x_{2r+1}) = \begin{cases}
f(x_1, \dots, x_{2r+1}) & \text{if } x_i \in A \text{ for every } i \text{ and } x_i \ne s \text{ for some } i, \\
s' & \text{otherwise.}
\end{cases}
$$

Then $s'$ is a spreading state of $(B^{\mathbb{Z}}, G)$; the automaton $(B^{\mathbb{Z}}, G)$ is nilpotent if and only if $(A^{\mathbb{Z}}, F)$ is nilpotent; and $(B^{\mathbb{Z}}, G)$ is unstable when $(A^{\mathbb{Z}}, F)$ is not nilpotent. The source states the lemma for an arbitrary radius, while its proof needs $r \ge 1$, and the last claim fails at radius $0$.

## Depends on

- [Limit sets, attractors and stability of cellular automata](limit-sets-and-attractors-of-cellular-automata.md)

## Proof depends on

None.

## Sources

- P. Di Lena and L. Margara, "Undecidable Properties of Limit Set Dynamics of Cellular Automata", in *26th International Symposium on Theoretical Aspects of Computer Science (STACS 2009)*, Leibniz International Proceedings in Informatics 3, Schloss Dagstuhl–Leibniz-Zentrum für Informatik, 2009, pp. 337–348, doi:[10.4230/LIPIcs.STACS.2009.1819](https://doi.org/10.4230/LIPIcs.STACS.2009.1819); read as arXiv:0902.1441v1, whose numbering is used here: Lemma 3.3 with its proof, which gives the alphabet $B$ and the local rule $g$ above, and Section 1.2 for spreading states and stability.
