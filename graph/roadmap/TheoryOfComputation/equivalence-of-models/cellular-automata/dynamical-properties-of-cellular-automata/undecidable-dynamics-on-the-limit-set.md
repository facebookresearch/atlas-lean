# Transitivity, closingness, injectivity, identity and expansivity of limit set dynamics are undecidable

Six basic questions about the map a cellular automaton induces on its limit set have no algorithm, because each of the six properties forces stability or a unique subshift attractor.

Let $(A^{\mathbb{Z}}, F)$ be a one-dimensional [cellular automaton](limit-sets-and-attractors-of-cellular-automata.md), with the metric $d(x, y) = 2^{-\min\{|i| \,:\, x_i \ne y_i\}}$ on $A^{\mathbb{Z}}$, and let $\Omega_F$ be its limit set, which $F$ maps onto itself. The restriction $F : \Omega_F \to \Omega_F$ is

- *transitive* if for all nonempty open sets $U, V \subseteq \Omega_F$ there is $n \in \mathbb{N}$ with $F^{-n}(U) \cap V \ne \emptyset$;
- *closing* if $x = y$ holds whenever $x, y \in \Omega_F$ satisfy $x_{(-\infty,\, i]} = y_{(-\infty,\, i]}$ for some $i \in \mathbb{Z}$ and $F(x) = F(y)$;
- *positively expansive* if there is $\varepsilon > 0$ such that all distinct $x, y \in \Omega_F$ satisfy $d(F^{n}(x), F^{n}(y)) > \varepsilon$ for some $n \in \mathbb{N}$;
- *expansive* if it is invertible and there is $\varepsilon > 0$ such that all distinct $x, y \in \Omega_F$ satisfy $d(F^{n}(x), F^{n}(y)) > \varepsilon$ for some $n \in \mathbb{Z}$.

**Corollary.** For each of the following six questions about $F : \Omega_F \to \Omega_F$ there is no algorithm that answers it, given $(A^{\mathbb{Z}}, F)$ by its alphabet, its radius and its local rule: is it transitive, is it closing, is it injective, is it the identity map, is it expansive, is it positively expansive?

## Proof sketch

Each of these properties of a cellular automaton depends only on its limit set and on its action there, and each implies that the automaton is stable or that its limit set is its only subshift attractor, so the undecidability of nonempty stable properties and of nonempty unique subshift attractor properties of limit set dynamics applies to it.

## Depends on

- [Limit sets, attractors and stability of cellular automata](limit-sets-and-attractors-of-cellular-automata.md)
- [Decidability by multi-stack machines](../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Every nonempty stable property of limit set dynamics is undecidable](stable-properties-of-limit-set-dynamics.md)
- [Every nonempty unique subshift attractor property of limit set dynamics is undecidable](unique-subshift-attractor-properties.md)
- [A cellular automaton closing on its limit set has a mixing shift of finite type as limit set](closing-limit-set-dynamics-give-a-mixing-sft.md)

## Expansion

A good expansion links pages for the results the source's proof of Corollary 3.7 uses besides Theorems 3.4, 3.5 and 3.6, which the graph does not state: that no limit set of an unstable cellular automaton is a shift of finite type, which the source attributes to Hurd in Section 1.2 and which carries the closing case from Theorem 3.6 to stability; that a cellular automaton transitive on its limit set has that limit set as its unique attractor, which the source states in Section 1.2; and that expansive and positively expansive endomorphisms of subshifts are closing, which the source states in Section 1.1. An expansion should also record that each of the six properties holds of some cellular automaton, as Theorems 3.4 and 3.5 ask of the properties they treat.

## Sources

- P. Di Lena and L. Margara, "Undecidable Properties of Limit Set Dynamics of Cellular Automata", in *26th International Symposium on Theoretical Aspects of Computer Science (STACS 2009)*, Leibniz International Proceedings in Informatics 3, Schloss Dagstuhl–Leibniz-Zentrum für Informatik, 2009, pp. 337–348, doi:[10.4230/LIPIcs.STACS.2009.1819](https://doi.org/10.4230/LIPIcs.STACS.2009.1819); read as arXiv:0902.1441v1, whose numbering is used here: Corollary 3.7 with its proof, Theorems 3.4, 3.5 and 3.6, and Section 1.1 for transitivity, the closing conditions and expansivity.
- L. P. Hurd, "Recursive cellular automata invariant sets", *Complex Systems* 4, no. 2:119–129, 1990, as the first source's bibliography gives it: the limit sets of unstable cellular automata, named in the expansion above.
