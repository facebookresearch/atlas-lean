# Domain literals can be replaced by image literals of inverse maps

For a [pair-aware interpretation](pair-aware-interpretation.md) $I$, a map variable $f$ and a set variable $x$, the *image* of $x$ under $f$ is $I(f[x]) = \{v \in V : \pi^I(u, v) \in I f \text{ for some } u \in I x\}$, and $I \models y \subseteq f[x]$ means $I y \subseteq I(f[x])$, for a set variable $y$. For map variables $g, f$ and distinct set variables $x, y$, let $\mathrm{inv}(g, f)$ be the [normalized $\forall^{\pi}_{0,2}$-conjunction](normalized-conjunction.md)

$$
(\forall [x, y] \in g)([y, x] \in f) \wedge (\forall [x, y] \in f)([y, x] \in g),
$$

so that $I \models \mathrm{inv}(g, f)$ if and only if, for all sets $u, v$, $\pi^I(u, v) \in I g$ exactly when $\pi^I(v, u) \in I f$.

Let $\psi = \varphi \wedge x_1 \subseteq \mathrm{dom}(f_1) \wedge x_2 \subseteq \mathrm{dom}(f_2)$ be a formula of the class [$\forall^{\pi+2\mathrm{dom}}_{0,2}$](two-domain-literal-conjunctions.md), with $\varphi$ a normalized $\forall^{\pi}_{0,2}$-conjunction, let $g_1, g_2$ be distinct map variables and $r_1, r_2$ distinct set variables, none of which occurs in $\psi$. Then $\psi$ is satisfiable if and only if

$$
\varphi \wedge \mathrm{inv}(g_1, f_1) \wedge \mathrm{inv}(g_2, f_2) \wedge x_1 \subseteq g_1[r_1] \wedge x_2 \subseteq g_2[r_2]
$$

is satisfiable, that is, has a pair-aware interpretation as a model of each of its conjuncts.

## Remarks

The source writes, in the proof of Corollary 2: "Finally, concerning literals of the form $y \subseteq f[x]$, it is enough to observe that for every set variable $R_f$ distinct from $x$ we have $I \models x \subseteq f^{-1}[R_f] \to x \subseteq \mathrm{dom}(f)$, for every interpretation $I$; if $I \models x \subseteq \mathrm{dom}(f)$, for some interpretation $I$, then $J \models x \subseteq f^{-1}[R_f]$, where $J$ is the $\{R_f\}$-variant of $I$ such that $J R_f = \mathrm{range}(I f)$. Therefore, a $\forall^{\pi+2\mathrm{dom}}_{0,2}$-formula $\psi =_{\mathrm{Def}} \varphi \wedge x \subseteq \mathrm{dom}(f) \wedge y \subseteq \mathrm{dom}(g)$, where $\varphi$ is a normalized $\forall^{\pi}_{0,2}$-conjunction, is equisatisfiable with $\varphi \wedge x \subseteq f^{-1}[R_f] \wedge y \subseteq g^{-1}[R_g]$, where $R_f$ and $R_g$ are two fresh distinct set variables not occurring in $\psi$." (p. 235), and, for the literals of range and composition type, "that map identity $\mathrm{id}(x)$ and map inverse $f^{-1}$ are expressible by $\forall^{\pi}_{0,2}$-formulae, as shown in Table 1" (p. 235), with the row "$f = g^{-1}$: $(\forall [x, y] \in f)([y, x] \in g) \wedge (\forall [x, y] \in g)([y, x] \in f)$" (p. 226), whose instance for $g = f^{-1}$ the page writes as $\mathrm{inv}(g, f)$. The page writes the source's $f_i^{-1}[R_{f_i}]$ as $g_i[r_i]$, with fresh map variables $g_i$ for $f_i^{-1}$ fixed by $\mathrm{inv}(g_i, f_i)$, so that the literals have the form $y \subseteq f[x]$ of (13) with $f$ a map variable. It reads the image $f[x]$, which the source uses without a separate definition, by its Table 1 row "$f[x] \subseteq y$: $(\forall [x', y'] \in f)(x' \in x \to y' \in y)$" (p. 226).

## Depends on

- [Normalized $\forall^{\pi}_{0,2}$-conjunctions with two domain literals](two-domain-literal-conjunctions.md)
- [Normalized $\forall^{\pi}_{0,2}$-conjunctions](normalized-conjunction.md)
- [Pair-aware interpretations of set and map variables](pair-aware-interpretation.md)

## Proof depends on

None.

## Sources

- D. Cantone and C. Longo, "A decidable quantified fragment of set theory with ordered pairs and some undecidable extensions", in M. Faella and A. Murano (eds.), *Games, Automata, Logics and Formal Verification (GandALF 2012)*, Electronic Proceedings in Theoretical Computer Science 96, 2012, pp. 224–237, <https://doi.org/10.4204/EPTCS.96.17> (CC BY), read in arXiv:1210.2461v1, the copy EPTCS deposited, with its published page numbers: proof of Corollary 2, p. 235; Table 1, p. 226.
