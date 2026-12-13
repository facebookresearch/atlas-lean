# Acyclic subword-order constraints with rational transducers

Let $\Sigma$ be a finite alphabet. For words $u,w \in \Sigma^*$, write $u \preceq w$ when $u$ is a *scattered subword* of $w$: some increasing sequence of positions of $w$ spells $u$. The selected positions need not be contiguous, so this is not the substring relation. For a finite multiset $U = \{\{u_1,\ldots,u_n\}\}$, $\operatorname{Shuffle}(U)$ is the set of words whose positions can be partitioned into $n$ sets that, in their inherited orders, spell $u_1,\ldots,u_n$; in particular, $\operatorname{Shuffle}(\varnothing)=\{\varepsilon\}$.

A transducer in this setting is a nondeterministic one-way finite-state transducer over $\Sigma$: each transition consumes one letter or $\varepsilon$ and emits an arbitrary word of $\Sigma^*$. An accepting run relates its consumed input to its concatenated output. Thus arbitrary [rational relations](../../regular-languages/automata-and-expressions/rational-relations-and-transductions/rational-relations-and-transducers.md) presented this way are allowed; the transducer need not be deterministic, functional, length-preserving or non-erasing.

A *subword-order string constraint* is a tuple $C=(\Sigma,V,\operatorname{Mem},\operatorname{Rel})$, where $V$ is a finite set of variables, $\operatorname{Mem}(v)$ is a pushdown automaton or nondeterministic finite automaton over $\Sigma$ for each $v\in V$, and $\operatorname{Rel}$ is a finite set of pairs $(x,Y)$ with $x\in V$ and $Y$ a finite multiset of pairs $(y,T)$, $y\in V$, written

$$
x \preceq \operatorname{Shuffle}(Y).
$$

An assignment $\sigma:V\to\Sigma^*$ satisfies $C$ when $\sigma(v)\in L(\operatorname{Mem}(v))$ for every $v$, and, for every $(x,\{\{(y_1,T_1),\ldots,(y_n,T_n)\}\})\in\operatorname{Rel}$, there are outputs $u_i$ with $(\sigma(y_i),u_i)\in R(T_i)$ and a word $w\in\operatorname{Shuffle}(\{\{u_1,\ldots,u_n\}\})$ such that $\sigma(x)\preceq w$. Each multiset occurrence has its own witness. If the multiset is empty, this condition forces $\sigma(x)=\varepsilon$.

The constraint is *regular* when every membership automaton is finite-state. Its directed dependency graph has an edge $x\to y$ for every occurrence of $(y,T)$ in the right-hand multiset of a constraint $(x,Y)$; it is *acyclic* when this directed graph has no cycle. In particular, a self-occurrence makes the constraint cyclic, while repeated occurrences give parallel dependencies without changing acyclicity. The input writes the automata, transducers and every multiset occurrence explicitly.

## Depends on

- [Rational relations and transducers](../../regular-languages/automata-and-expressions/rational-relations-and-transductions/rational-relations-and-transducers.md)
- [Language accepted by a pushdown automaton](../../context-free-languages/grammars-and-pushdown-automata/pushdown-automata/accepts.md)
- [Shuffle of two words](../../regular-languages/automata-and-expressions/closure-properties-of-regular-languages/is-shuffle.md)

## Proof depends on

None.

## Sources

- C. Aiswarya, S. Mal and P. Saivasan, "Satisfiability of context-free string constraints with subword-ordering and transducers", 41st International Symposium on Theoretical Aspects of Computer Science (STACS 2024), LIPIcs 289, Article 5, 2024, doi:[10.4230/LIPIcs.STACS.2024.5](https://doi.org/10.4230/LIPIcs.STACS.2024.5): Section 2, "Word, Subword, Shuffle, Projection" and "Finite-state automaton, Transducers, Pushdown Automaton"; Section 3, the paragraphs before Definition 1, Definitions 1, 2 and 4, and the acyclicity paragraph immediately after Definition 4.
