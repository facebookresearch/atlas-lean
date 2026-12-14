# Domain literals can be replaced by range literals of inverse maps

For a [pair-aware interpretation](pair-aware-interpretation.md) $I$ and a map variable $f$, the *range* of $f$ under $I$ is $I(\mathrm{range}(f)) = \{v \in V : \pi^I(u, v) \in I f \text{ for some } u \in V\}$, and $I \models x \subseteq \mathrm{range}(f)$ means $I x \subseteq I(\mathrm{range}(f))$, for a set variable $x$. For map variables $g$ and $f$ and distinct set variables $x, y$, let $\mathrm{inv}(g, f)$ be the [normalized $\forall^{\pi}_{0,2}$-conjunction](normalized-conjunction.md)

$$
(\forall [x, y] \in g)([y, x] \in f) \wedge (\forall [x, y] \in f)([y, x] \in g),
$$

so that $I \models \mathrm{inv}(g, f)$ if and only if, for all sets $u, v$, $\pi^I(u, v) \in I g$ exactly when $\pi^I(v, u) \in I f$.

Let $\psi = \varphi \wedge x_1 \subseteq \mathrm{dom}(f_1) \wedge x_2 \subseteq \mathrm{dom}(f_2)$ be a formula of the class [$\forall^{\pi+2\mathrm{dom}}_{0,2}$](two-domain-literal-conjunctions.md), with $\varphi$ a normalized $\forall^{\pi}_{0,2}$-conjunction, and let $g_1, g_2$ be distinct map variables that do not occur in $\psi$. Then $\psi$ is satisfiable if and only if

$$
\varphi \wedge \mathrm{inv}(g_1, f_1) \wedge \mathrm{inv}(g_2, f_2) \wedge x_1 \subseteq \mathrm{range}(g_1) \wedge x_2 \subseteq \mathrm{range}(g_2)
$$

is satisfiable, that is, has a pair-aware interpretation as a model of each of its conjuncts.

## Remarks

The source writes, in the proof of Corollary 2: "In view of Theorem 2, it is enough to show that any literal of the form $x \subseteq \mathrm{dom}(f)$ can be expressed with normalized $\forall^{\pi}_{0,2}$-conjunctions extended with one literal of any of the types (13). Concerning the case of literals of the types $x \subseteq \mathrm{range}(f)$, $h \subseteq f \circ g$ it suffices to observe that $x \subseteq \mathrm{dom}(f)$ is equivalent to each of the two formulae $x \subseteq \mathrm{range}(f^{-1})$ and $\mathrm{id}(x) \subseteq f \circ f^{-1}$, and that map identity $\mathrm{id}(x)$ and map inverse $f^{-1}$ are expressible by $\forall^{\pi}_{0,2}$-formulae, as shown in Table 1." (p. 235), with the row "$f = g^{-1}$: $(\forall [x, y] \in f)([y, x] \in g) \wedge (\forall [x, y] \in g)([y, x] \in f)$" of Table 1 (p. 226), whose instance for $g = f^{-1}$ the page writes as $\mathrm{inv}(g, f)$. The page states this for the two domain literals of a formula of $\forall^{\pi+2\mathrm{dom}}_{0,2}$, with fresh map variables $g_1, g_2$ standing for $f_1^{-1}, f_2^{-1}$. It reads $\mathrm{range}(f)$, which the source uses without a separate definition, by its Table 1 row "$\mathrm{range}(f) \subseteq y$: $(\forall [x', y'] \in f)(y' \in y)$" (p. 226) and by analogy with "the obvious semantics for the operator $\mathrm{dom}(\cdot)$ is $I(\mathrm{dom}(f)) =_{\mathrm{Def}} \{u \in V : [u, v] \in I f, \text{ for some } v \in V\}$" (p. 233).

## Depends on

- [Normalized $\forall^{\pi}_{0,2}$-conjunctions with two domain literals](two-domain-literal-conjunctions.md)
- [Normalized $\forall^{\pi}_{0,2}$-conjunctions](normalized-conjunction.md)
- [Pair-aware interpretations of set and map variables](pair-aware-interpretation.md)

## Proof depends on

None.

## Sources

- D. Cantone and C. Longo, "A decidable quantified fragment of set theory with ordered pairs and some undecidable extensions", in M. Faella and A. Murano (eds.), *Games, Automata, Logics and Formal Verification (GandALF 2012)*, Electronic Proceedings in Theoretical Computer Science 96, 2012, pp. 224–237, <https://doi.org/10.4204/EPTCS.96.17> (CC BY), read in arXiv:1210.2461v1, the copy EPTCS deposited, with its published page numbers: proof of Corollary 2, p. 235; Table 1, p. 226; §5, p. 233.
