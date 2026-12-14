# Satisfiability of forward XPath with arbitrary DTDs is decidable

For the fragment of XPath whose axes run downward and rightward and in which every comparison of attribute values has one side at the current node, satisfiability relative to an arbitrary DTD is decidable over finite XML documents, and, for its safety subfragment, over finite or infinite ones.

Let $\Sigma$ be a finite set of *element types* and $\Sigma'$ a disjoint finite set of *attribute names*. An *XML document* is an unranked ordered tree, finite or countably infinite, each of whose nodes $n$ carries a type $\mathrm{type}(n) \in \Sigma$ and a datum for each name of a set $\mathrm{atts}(n) \subseteq \Sigma'$, the data being compared only for equality. It is represented by a data tree with alphabet $\Sigma \cup \Sigma'$, an *XML tree*: each node $n$ of the document becomes a sequence of $1 + |\mathrm{atts}(n)|$ nodes, the first labelled $\mathrm{type}(n)$ and the others labelled by the names of $\mathrm{atts}(n)$ and carrying their values; the two children of the last node of the sequence represent the first child and the next sibling of $n$, and every earlier node of the sequence has the next one as its left-hand child and a leaf as its right-hand child. A *DTD* is given as a forward nondeterministic tree automaton without $\varepsilon$-transitions, which the source obtains by omitting the counters and the $\varepsilon$-transitions from its tree automata with incrementing counters: a tuple $T = \langle \Sigma \cup \Sigma', S, s_I, G, \eta \rangle$ of a finite set $S$ of states, an initial state $s_I \in S$, a set $G \subseteq S$ of final states and a transition relation $\eta \subseteq S \times (\Sigma \cup \Sigma') \times S \times S$. A run of $T$ on a tree $\langle N, \Sigma \cup \Sigma', \Lambda \rangle$ is a map $\pi$ from its nodes to states with $\pi(\varepsilon) = s_I$ and $\langle \pi(n), \Lambda(n), \pi(n \cdot 0), \pi(n \cdot 1) \rangle \in \eta$ for every nonleaf $n$; it is accepting when $\pi(n) \in G$ for every leaf $n$, over finite and infinite trees alike. An XML tree $\tau$ satisfies $T$ when $T$ has an accepting run on the tree underlying $\tau$.

*Queries* $p$ and *qualifiers* $u$ are given by the mutually recursive grammars

$$p ::= \varepsilon \mid \downarrow \mid \uparrow \mid \rightarrow \mid \leftarrow \mid \downarrow^* \mid \uparrow^* \mid \rightarrow^* \mid \leftarrow^* \mid p/p \mid p \cup p \mid p[u],$$

$$u ::= \neg u \mid u \wedge u \mid p? \mid a \mid p/@a' = p/@a' \mid p/@a' \neq p/@a',$$

where $a$ ranges over $\Sigma$ and $a'$ over $\Sigma'$, and where $\downarrow, \uparrow, \rightarrow, \leftarrow$ are the child, parent, next-sibling and previous-sibling axes of the represented document, written here with arrows, and the starred axes are their reflexive-transitive closures.

On an XML tree, a query denotes a binary relation on the type-labelled nodes and a qualifier a set of them: $\varepsilon$ is the identity; each axis is the corresponding relation of the document the tree represents; $p_1/p_2$ is composition; $p_1 \cup p_2$ is union; $p[u]$ keeps the pairs whose second node satisfies $u$; $p?$ holds at $n$ when $(n, n')$ satisfies $p$ for some $n'$; $a$ holds at $n$ when its type is $a$; and $p_1/@a'_1 \bowtie p_2/@a'_2$, for $\bowtie$ one of $=$ and $\neq$, holds at $n$ when there are $n_1$ and $n_2$ with $(n, n_1)$ satisfying $p_1$ and $(n, n_2)$ satisfying $p_2$ such that $n_1$ carries an attribute named $a'_1$, $n_2$ carries one named $a'_2$, and their two values are related by $\bowtie$. An XML tree satisfies a query $p$ when $(n_0, n')$ satisfies $p$ for its root $n_0$ and some node $n'$.

A query or qualifier is *forward* when it contains none of $\uparrow$, $\leftarrow$, $\uparrow^*$ and $\leftarrow^*$, and in each of its subqualifiers $p_1/@a'_1 \bowtie p_2/@a'_2$ the query $p_1$ is $\varepsilon$ and $p_2$ is $\varepsilon$, $\downarrow/p'_2$ or $\rightarrow/p'_2$; it is *safety* when each occurrence of $\downarrow$, $\downarrow^*$ or $\rightarrow^*$ in it is under an odd number of negations. *Forward XPath* consists of the forward queries and qualifiers, and *safety forward XPath* of the safety ones among them. A query $p$ is *satisfiable* relative to a DTD $T$ over the same element types and attribute names when some XML tree satisfies both.

**Theorem (Jurdziński and Lazić, Theorem 5.3).** (a) For forward XPath and arbitrary DTDs, satisfiability over finite XML trees is decidable. (b) For safety forward XPath and arbitrary DTDs, satisfiability over finite or infinite XML trees is decidable.

## Depends on

- [Forward alternating tree automata with one register](forward-alternating-tree-register-automata.md)
- [Decidability by multi-stack machines](../../../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Nonemptiness of alternating tree register automata over finite data trees is decidable but not primitive recursive](nonemptiness-over-finite-data-trees.md)
- [Inclusion of safety alternating tree register automata is decidable](inclusion-of-safety-tree-register-automata.md)

## Sources

- M. Jurdziński and R. Lazić, "Alternating automata on data trees and XPath satisfiability", *ACM Transactions on Computational Logic* 12(3), 2011, article 19, pp. 1–21, doi:[10.1145/1929954.1929956](https://doi.org/10.1145/1929954.1929956); read in arXiv:0805.0330v4 ([arXiv](https://arxiv.org/abs/0805.0330v4)), whose numbering is used here: Section 2.3 (the tree automata with incrementing counters, from which the DTD automata are obtained by omitting the counters and the $\varepsilon$-transitions), Section 5 (XML trees, DTDs, the grammars of queries and qualifiers with their semantics in Figure 4, and the forward and safety fragments), Theorem 5.2 (the translation into the automata) and Theorem 5.3 with its proof.
