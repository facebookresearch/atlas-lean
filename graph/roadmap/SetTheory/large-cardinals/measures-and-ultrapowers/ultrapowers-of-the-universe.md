# Ultrapowers of the universe by measures

This node is still to be broken down. It covers the ultrapower of the universe $V$ by a $\kappa$-complete nonprincipal ultrafilter and the elementary embedding it induces, in the form used throughout the theory of [measurable cardinals](../measurable-cardinal.md). Let $\kappa$ be a measurable cardinal, $S$ a set with $|S| \ge \kappa$ and $U$ a $\kappa$-complete nonprincipal ultrafilter on $S$. For functions $f, g$ with domain $S$ put $f =^* g$ if $\{s \in S : f(s) = g(s)\} \in U$ and $f \in^* g$ if $\{s \in S : f(s) \in g(s)\} \in U$, and let $[f]$ be the set of functions $g =^* f$ of least rank (Scott's trick), so that the classes $[f]$ form a class $\mathrm{Ult}_S$ with the relation induced by $\in^*$. The targets are:

1. (Łoś's theorem.) For every formula $\varphi(x_1, \dots, x_n)$ of set theory and all $f_1, \dots, f_n$ with domain $S$, $\mathrm{Ult}_S \models \varphi([f_1], \dots, [f_n])$ if and only if $\{s \in S : \varphi(f_1(s), \dots, f_n(s))\} \in U$. This is a theorem scheme of ZFC, one theorem for each formula.
2. (The ultrapower is an inner model.) The relation $\in^*$ is set-like, well-founded (by countable completeness) and extensional, so $\mathrm{Ult}_S$ has a transitive collapse $M_U$; the map $j_U$ sending each set $a$ to the collapse of $[s \mapsto a]$ is an elementary embedding $j_U : V \to M_U$ (again a scheme), and $M_U$ is a transitive class model of ZFC containing all ordinals.
3. (Critical point.) $j_U(\gamma) = \gamma$ for every $\gamma < \kappa$, and if $S = \kappa$ then $\kappa < j_U(\kappa)$.
4. (Scott's theorem.) If there is a measurable cardinal, then $V \ne L$: otherwise the ultrapower by a measure on the least measurable cardinal $\kappa$ is $L$ itself, and by elementarity $j_U(\kappa) > \kappa$ would also be the least measurable cardinal, a contradiction.
5. (Embedding characterization.) There is a measurable cardinal if and only if there is a nontrivial elementary embedding of $V$ into a transitive class model of ZFC containing all ordinals; more precisely, an uncountable $\kappa$ is measurable if and only if it is the least ordinal moved by such an embedding.

Statements 2 and 5 quantify over classes. In ZFC they are schemes about definable classes; in a class theory such as von Neumann–Gödel–Bernays set theory with choice they are single statements, with elementarity of $j : V \to M$ expressed, following Gaifman, as $\Delta_0$-elementarity together with cofinality, as Hamkins, Kirmayer and Perlmutter explain.

## Depends on

- [Measurable cardinal](../measurable-cardinal.md)

## Proof depends on

Its proof uses the inputs listed under Expansion.
- [A nontrivial elementary embedding of the universe has a critical point](elementary-embedding-of-the-universe-critical-point.md)

## Expansion


A good expansion has pages for: ultrafilters and the ultrapower relations $=^*$ and $\in^*$ on functions with domain $S$; Łoś's theorem as a scheme; well-foundedness, set-likeness and extensionality of $\in^*$ and the Mostowski collapse, with a page for the collapse itself if none exists; the elementarity of $j_U$ and the facts about its critical point; Scott's theorem, which needs a page for the constructible universe $L$ and the minimality of $L$ among inner models; and the embedding characterization in a stated class-theoretic framework. Łoś's theorem holds for every ultrafilter and well-foundedness for every countably complete one (Schlicht, Lemmas 1.1.10 and 1.1.11). The characterization of measurability by a [normal measure](normal-ultrafilter.md) connects with the ultrapower through the identity function on $\kappa$, which for a normal $U$ has $<_U$-rank $\kappa$ (Koepke, Lemma 178) and so represents $\kappa$.

For the embedding-to-measure direction, [critical-point existence](elementary-embedding-of-the-universe-critical-point.md) supplies the least ordinal moved by a nontrivial elementary embedding of the universe. The construction of the measure from that critical point, the ultrapower construction and its critical-point calculation, and the proof of Scott's theorem remain separate steps.

## Sources

- J. D. Monk, *Notes on Set Theory*, lecture notes, University of Colorado Boulder, edition of July 22, 2024, <http://euclid.colorado.edu/~monkd/full.pdf>: Chapter 26, the construction of $\mathrm{Ult}_S$, Propositions 26.22, 26.23, 26.25, 26.26 and 26.27, Theorem 26.24 (Łoś's theorem, as a scheme), Theorem 26.28, Corollary 26.29, Theorems 26.30 to 26.32, Theorem 26.33 (Scott) and Theorem 26.34.
- P. Koepke, *Set Theory*, lecture notes, University of Bonn, winter semester 2018/19, <https://www.math.uni-bonn.de/ag/logik/teaching/2018WS/set_theory/current_scriptum.pdf>: Section 22, Lemma 178.
- P. Schlicht, *Lecture notes: Advanced topics in mathematical logic* (forcing and large cardinals), University of Bonn, summer semester 2016, version of May 4, 2016, <https://www.math.uni-bonn.de/ag/logik/teaching/2016SS/Advanced%20topics/2016%20Lecture%20notes%20on%20forcing.pdf>: §1.1, Definition 1.1.9, Lemma 1.1.10 (Łoś), Lemmas 1.1.11, 1.1.12 and 1.1.15, Definition 1.1.14 and Lemma 1.1.27 (an uncountable $\kappa$ is measurable if and only if it is the critical point of an elementary embedding of $V$ into a transitive class).
- J. D. Hamkins, G. Kirmayer and N. L. Perlmutter, *Generalizations of the Kunen inconsistency*, Ann. Pure Appl. Logic 163 (2012), no. 12, 1872–1890, [doi:10.1016/j.apal.2012.06.001](https://doi.org/10.1016/j.apal.2012.06.001); the locators below are those of the arXiv version 1106.1951v2, <https://arxiv.org/abs/1106.1951>: Section 1, the formalization of class embeddings in NGBC, Lemma 2 (Gaifman), Lemma 3 and Lemma 4.
