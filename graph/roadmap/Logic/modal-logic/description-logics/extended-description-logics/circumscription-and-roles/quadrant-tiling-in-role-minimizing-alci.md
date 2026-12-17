# Quadrant tiling reduces to non-instance checking in role-minimizing ALCI with empty TBox

Let $P$ be a quadrant tiling instance and use the TBox $\mathcal T_P$ and the role and concept names of the ALC tiling construction. Take fresh concept names $A,B',N'$ and a fresh role name $r_0$. For a concept $E$, write $U(E)=E\sqcap\forall r_0.E$. The ALCI ABox $\mathcal A_P$ has an assertion $U(C\to C')(a)$ for every $C\sqsubseteq C'$ in $\mathcal T_P$, and also the assertions

$$
\begin{aligned}
&A(a), \qquad U\!\left(\bigsqcap_{s\in\{x,y\}}\forall s.\exists r_0^-.A\right)(a),\\
&U\!\left(N'\sqcup\left(\big((A\sqcap B')\sqcup\exists r_0^-.(A\sqcap B')\big)
\sqcap\bigsqcup_{s\in\{x,y\}}\exists s.\exists r_0^-.(A\sqcap\neg B')\right)\right)(a),\\
&U(\neg N'\to D)(a),\qquad (\exists r_0.D\to D)(a).
\end{aligned}
$$

Use parallel circumscription, with no fixed names, varying $D,B,B'$ and minimizing the remaining names of the construction. The cKB $\mathrm{Circ}_{CP}(\varnothing,\mathcal A_P)$ has a model with $a^{\mathcal I}\notin D^{\mathcal I}$ if and only if $P$ has a solution (Lemma 29).

## Depends on

- [The quadrant tiling problem](../../../../../TheoryOfComputation/undecidable-problems/wang-tiles/quadrant-tiling/quadrant-tiling-problem.md)
- [Quadrant tiling reduces to non-instance checking in role-minimizing ALC](quadrant-tiling-in-role-minimizing-alc.md)
- [ALCI concepts](alci-concepts.md)
- [Circumscribed knowledge bases over ALCI](circumscribed-knowledge-bases-over-alci.md)
- [ABox](../../../alc-description-logic/abox.md)

## Proof depends on

None.

## Proof sketch

The ABox tests the translated inclusions at the spy point $a$ and at its $r_0$-successors. In the model made from a tiling, $A$ singles out the origin and the origin is linked by $r_0$ to every point. In the reverse direction the proof uses minimization of $N'$ and the varying $B'$ to rule out a step from the region seen by $a$ to a new grid point not seen by $a$: the inverse role would witness a different element satisfying $A$, which $B'$ can distinguish from $a^{\mathcal I}$. The encoded inclusions can then be used on the grid reachable from $a$.

## Expansion

Supply the local grid-extraction prerequisite for the translated inclusions (73) on the region reached from the spy point. The last paragraph of the lemma invokes the grid construction from Lemma 27.

- Prove that if $\mathcal I$ is a model of $\mathrm{Circ}_{CP}(\varnothing,\mathcal A_P)$ with $a^{\mathcal I}\notin D^{\mathcal I}$, then $(a^{\mathcal I},d)\in r_0^{\mathcal I}$ for every element $d\neq a^{\mathcal I}$ reachable from $a^{\mathcal I}$ by a finite path of $x$- and $y$-edges (Bonatti, Lutz and Wolter, 2009, Section 6.3, proof of Lemma 29).
- Prove that in such a model the inclusions $C\sqsubseteq C'$ of $\mathcal T_P$ hold at every element reachable from $a^{\mathcal I}$ by a finite path of $x$- and $y$-edges (stated without proof in Bonatti, Lutz and Wolter, 2009, Section 6.3, proof of Lemma 29).
- Prove that if the inclusions of $\mathcal T_P$ hold at every element reachable from $a^{\mathcal I}$ by a finite path of $x$- and $y$-edges, then the construction in the proof of Lemma 27 gives a solution of $P$ from the grid reachable from $a^{\mathcal I}$ (stated without proof in Bonatti, Lutz and Wolter, 2009, Section 6.3, proof of Lemma 29).

## Sources

- P. A. Bonatti, C. Lutz and F. Wolter, [*The Complexity of Circumscription in Description Logic*](https://jair.org/index.php/jair/article/download/10620/25399), *Journal of Artificial Intelligence Research* 35 (2009), 717–773, doi:10.1613/jair.2763, §6.3, equations (73)–(76) and Lemma 29, pp. 752–754 (the authors credit the spy-point technique to Areces, Blackburn and Marx).
