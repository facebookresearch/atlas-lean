# Normalized $\forall^{\pi}_{0,2}$-conjunctions with two domain literals

For a [pair-aware interpretation](pair-aware-interpretation.md) $I$ and a map variable $f$, the *domain* of $f$ under $I$ is the set

$$
I(\mathrm{dom}(f)) = \{u \in V : \pi^I(u, v) \in I f \text{ for some } v \in V\},
$$

where $V$ is the von Neumann [cumulative hierarchy](../../../SetTheory/axiomatic-set-theory/rank-and-the-von-neumann-hierarchy/cumulative-hierarchy.md). A *domain literal* is an expression $x \subseteq \mathrm{dom}(f)$ with $x$ a set variable and $f$ a map variable; $I \models x \subseteq \mathrm{dom}(f)$ means $I x \subseteq I(\mathrm{dom}(f))$.

The class $\forall^{\pi+2\mathrm{dom}}_{0,2}$ consists of the formulas

$$
\varphi \wedge x_1 \subseteq \mathrm{dom}(f_1) \wedge x_2 \subseteq \mathrm{dom}(f_2),
$$

where $\varphi$ is a [normalized $\forall^{\pi}_{0,2}$-conjunction](normalized-conjunction.md), $x_1, x_2$ are set variables and $f_1, f_2$ are map variables, not necessarily distinct. A pair-aware interpretation $I$ is a model of such a formula if $I \models \varphi$, $I \models x_1 \subseteq \mathrm{dom}(f_1)$ and $I \models x_2 \subseteq \mathrm{dom}(f_2)$, and the formula is *satisfiable* if it has a model.

## Remarks

The source defines: "All instances of the domino problem can be formalized with normalized $\forall^{\pi}_{0,2}$-conjunctions extended with two positive literals of the form $x \subseteq \mathrm{dom}(f)$, with $x \in \mathit{SVars}$ and $f \in \mathit{MVars}$, where the obvious semantics for the operator $\mathrm{dom}(\cdot)$ is $I(\mathrm{dom}(f)) =_{\mathrm{Def}} \{u \in V : [u, v] \in I f, \text{ for some } v \in V\}$, for any interpretation $I$. [...] the class $\forall^{\pi+2\mathrm{dom}}_{0,2}$ of normalized $\forall^{\pi}_{0,2}$-conjunctions extended with two positive literals of the form $x \subseteq \mathrm{dom}(f)$" (p. 233). The page reads "extended with two positive literals" as the conjunction with exactly two domain literals, and $[u, v]$ for sets $u, v$ as $\pi^I(u, v)$, as in the source's evaluation $I[x, y] = \pi^I(I x, I y)$ of pair terms (p. 227).

## Depends on

- [Normalized $\forall^{\pi}_{0,2}$-conjunctions](normalized-conjunction.md)
- [Pair-aware interpretations of set and map variables](pair-aware-interpretation.md)
- [The cumulative hierarchy in ZF](../../../SetTheory/axiomatic-set-theory/rank-and-the-von-neumann-hierarchy/cumulative-hierarchy.md)

## Proof depends on

None.

## Sources

- D. Cantone and C. Longo, "A decidable quantified fragment of set theory with ordered pairs and some undecidable extensions", in M. Faella and A. Murano (eds.), *Games, Automata, Logics and Formal Verification (GandALF 2012)*, Electronic Proceedings in Theoretical Computer Science 96, 2012, pp. 224–237, <https://doi.org/10.4204/EPTCS.96.17> (CC BY), read in arXiv:1210.2461v1, the copy EPTCS deposited, with its published page numbers: §5, p. 233, and Theorem 2, p. 234.
