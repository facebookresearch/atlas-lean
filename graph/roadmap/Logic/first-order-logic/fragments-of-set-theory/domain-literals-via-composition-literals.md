# Domain literals can be replaced by composition literals with identity and inverse maps

For a [pair-aware interpretation](pair-aware-interpretation.md) $I$ and map variables $f$ and $g$, the *composition* of $f$ and $g$ under $I$ is

$$
I(f \circ g) = \{\pi^I(u, w) : \pi^I(u, v) \in I f \text{ and } \pi^I(v, w) \in I g \text{ for some } v \in V\},
$$

first $f$ and then $g$, and $I \models h \subseteq f \circ g$ means $I h \subseteq I(f \circ g)$, for a map variable $h$. For map variables $g, f$ and distinct set variables $x', y'$, let $\mathrm{inv}(g, f)$ be the [normalized $\forall^{\pi}_{0,2}$-conjunction](normalized-conjunction.md) $(\forall [x', y'] \in g)([y', x'] \in f) \wedge (\forall [x', y'] \in f)([y', x'] \in g)$, and for a map variable $h$ and a set variable $x$ other than $x', y'$, let $\mathrm{id}(h, x)$ be the normalized $\forall^{\pi}_{0,2}$-conjunction

$$
(\forall x' \in x)([x', x'] \in h) \wedge (\forall [x', y'] \in h)(x' = y' \wedge x' \in x).
$$

Thus $I \models \mathrm{inv}(g, f)$ if and only if $\pi^I(u, v) \in I g$ exactly when $\pi^I(v, u) \in I f$, for all sets $u, v$, and $I \models \mathrm{id}(h, x)$ if and only if $I h = \{\pi^I(u, u) : u \in I x\}$.

Let $\psi = \varphi \wedge x_1 \subseteq \mathrm{dom}(f_1) \wedge x_2 \subseteq \mathrm{dom}(f_2)$ be a formula of the class [$\forall^{\pi+2\mathrm{dom}}_{0,2}$](two-domain-literal-conjunctions.md), with $\varphi$ a normalized $\forall^{\pi}_{0,2}$-conjunction, and let $g_1, g_2, h_1, h_2$ be pairwise distinct map variables that do not occur in $\psi$, and $x', y'$ distinct set variables other than $x_1, x_2$. Then $\psi$ is satisfiable if and only if

$$
\varphi \wedge \mathrm{id}(h_1, x_1) \wedge \mathrm{inv}(g_1, f_1) \wedge \mathrm{id}(h_2, x_2) \wedge \mathrm{inv}(g_2, f_2) \wedge h_1 \subseteq f_1 \circ g_1 \wedge h_2 \subseteq f_2 \circ g_2
$$

is satisfiable, that is, has a pair-aware interpretation as a model of each of its conjuncts.

## Remarks

The source writes, in the proof of Corollary 2: "In view of Theorem 2, it is enough to show that any literal of the form $x \subseteq \mathrm{dom}(f)$ can be expressed with normalized $\forall^{\pi}_{0,2}$-conjunctions extended with one literal of any of the types (13). Concerning the case of literals of the types $x \subseteq \mathrm{range}(f)$, $h \subseteq f \circ g$ it suffices to observe that $x \subseteq \mathrm{dom}(f)$ is equivalent to each of the two formulae $x \subseteq \mathrm{range}(f^{-1})$ and $\mathrm{id}(x) \subseteq f \circ f^{-1}$, and that map identity $\mathrm{id}(x)$ and map inverse $f^{-1}$ are expressible by $\forall^{\pi}_{0,2}$-formulae, as shown in Table 1." (p. 235), with the rows "$f = g^{-1}$: $(\forall [x, y] \in f)([y, x] \in g) \wedge (\forall [x, y] \in g)([y, x] \in f)$" and "$f = \mathrm{id}(x)$: $(\forall x' \in x)([x', x'] \in f) \wedge (\forall [x', y'] \in f)(x' = y' \wedge x' \in x)$" of Table 1 (p. 226), whose instances for $g = f^{-1}$ and $h = \mathrm{id}(x)$ the page writes as $\mathrm{inv}(g, f)$ and $\mathrm{id}(h, x)$. The page states this for the two domain literals of a formula of $\forall^{\pi+2\mathrm{dom}}_{0,2}$, with fresh map variables $h_i$ and $g_i$ standing for $\mathrm{id}(x_i)$ and $f_i^{-1}$. It reads the composition $f \circ g$, which the source uses without a separate definition, by its Table 1 row "$f \circ g \subseteq h$: $(\forall [x, y] \in f)(\forall [x', y'] \in g)(y = x' \to [x, y'] \in h)$" (p. 226).

## Depends on

- [Normalized $\forall^{\pi}_{0,2}$-conjunctions with two domain literals](two-domain-literal-conjunctions.md)
- [Normalized $\forall^{\pi}_{0,2}$-conjunctions](normalized-conjunction.md)
- [Pair-aware interpretations of set and map variables](pair-aware-interpretation.md)

## Proof depends on

None.

## Sources

- D. Cantone and C. Longo, "A decidable quantified fragment of set theory with ordered pairs and some undecidable extensions", in M. Faella and A. Murano (eds.), *Games, Automata, Logics and Formal Verification (GandALF 2012)*, Electronic Proceedings in Theoretical Computer Science 96, 2012, pp. 224–237, <https://doi.org/10.4204/EPTCS.96.17> (CC BY), read in arXiv:1210.2461v1, the copy EPTCS deposited, with its published page numbers: proof of Corollary 2, p. 235; Table 1, p. 226.
