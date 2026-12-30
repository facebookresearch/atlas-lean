# The ALC tiling TBox for role-minimizing circumscription

Let $P=(T,H,V)$ be a quadrant tiling instance. Use distinct role names $x,y$, distinct concept names $A_t$ for $t\in T$, and three more concept names $N,B,D$. The ALC TBox $\mathcal T_P$ consists of the following inclusions (with $E\sqsupseteq F$ denoting $F\sqsubseteq E$):

$$
\begin{aligned}
\top &\sqsubseteq \exists x.\top\sqcap\exists y.\top,\\
\top &\sqsubseteq \bigsqcup_{t\in T}\left(A_t\sqcap\bigsqcap_{t'\in T,\;t'\ne t}\neg A_{t'}\right),\\
\top &\sqsubseteq \left(\bigsqcap_{t\in T}\left(A_t\to\bigsqcup_{(t,t')\in H}\forall x.A_{t'}\right)\right)
\sqcap\left(\bigsqcap_{t\in T}\left(A_t\to\bigsqcup_{(t,t')\in V}\forall y.A_{t'}\right)\right),\\
\top &\sqsubseteq N\sqcup(\exists x.\exists y.B\sqcap\exists y.\exists x.\neg B),\\
\neg N &\sqsubseteq D,\\
D &\sqsupseteq (\exists x.D\sqcup\exists y.D),\\
D &\sqsubseteq (\forall x.D\sqcap\forall y.D).
\end{aligned}
$$

The circumscription pattern $CP_P=(\varnothing,M,\varnothing,\{B,D\})$ is parallel (its preference relation $\prec$ is empty), fixes no name, lets $B$ and $D$ vary, and minimizes the remaining names of the construction, $M=\{x,y,N\}\cup\{A_t\mid t\in T\}$.

## Depends on

- [The quadrant tiling problem](../../../../../TheoryOfComputation/undecidable-problems/wang-tiles/quadrant-tiling/quadrant-tiling-problem.md)
- [Circumscribed description logic knowledge bases](../circumscribed-description-logic-knowledge-bases.md)
- [Concept](../../../alc-description-logic/concept.md)
- [TBox](../../../alc-description-logic/tbox.md)

## Proof depends on

None.

## Sources

- P. A. Bonatti, C. Lutz and F. Wolter, [*The Complexity of Circumscription in Description Logic*](https://jair.org/index.php/jair/article/download/10620/25399), *Journal of Artificial Intelligence Research* 35 (2009), 717–773, doi:10.1613/jair.2763, §6.2, the TBox (66)–(72) and the circumscription pattern stated before Lemma 27, p. 751.
