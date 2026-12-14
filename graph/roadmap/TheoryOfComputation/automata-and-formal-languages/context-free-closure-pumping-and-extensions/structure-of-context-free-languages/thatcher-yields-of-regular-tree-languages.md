# Thatcher's theorem: yields of regular tree languages are context-free

The derivation trees of a context-free grammar form a regular tree language, and the frontier words of regular tree languages are exactly the context-free languages.

**Theorem (Thatcher, 1967).** Let $\Delta$ be a finite ranked alphabet and let a set $T$ of finite $\Delta$-trees be *recognizable* if it is accepted by a bottom-up finite tree automaton. The *yield* of a tree is the word of labels of its leaves from left to right, where leaves labelled by a designated symbol $\varepsilon$ contribute the empty word, and $\mathrm{yield}(T) = \{\mathrm{yield}(t) : t \in T\}$. Then: (i) for every context-free grammar $G$, the set of derivation trees of $G$ with root $S$ is recognizable (indeed local); and (ii) a language $L \subseteq \Sigma^{\ast}$ is context-free if and only if $L = \mathrm{yield}(T)$ for some recognizable $T$ over a ranked alphabet whose leaf symbols are the letters of $\Sigma$ and $\varepsilon$.

## Expansion

(i) A derivation tree is valid iff each internal node with its children matches a production, a condition on height-one subtrees, so a bottom-up automaton with states the nonterminals and terminals recognizes it. (ii) If $T$ is recognized by a bottom-up automaton with states $Q$, build a grammar with nonterminals $Q$ and a production $q \to q_1 \cdots q_k$ for each transition $f(q_1, \dots, q_k) \to q$ (and $q \to a$ for leaf transitions), with start symbols the final states; its language is $\mathrm{yield}(T)$. The converse follows from (i).

Key unstated prerequisites needed before this node is ready for formalization:

- Bottom-up finite tree automata and recognizable tree languages
- Derivation trees of context-free grammars
- Local tree languages

## Depends on

- [Bottom-up finite tree automata](../../../omega-automata-and-games/logic-and-tree-automata/bottom-up-finite-tree-automata.md)
- [Context-free languages are exactly the languages of finite pushdown automata](../../context-free-grammars-and-parsing/pushdown-automata-and-context-free-grammars/is-context-free-iff-exists-pda-accepts.md)

## Proof depends on

- [Bottom-up finite tree automata](../../../omega-automata-and-games/logic-and-tree-automata/bottom-up-finite-tree-automata.md)
- [Context-free languages are exactly the languages of finite pushdown automata](../../context-free-grammars-and-parsing/pushdown-automata-and-context-free-grammars/is-context-free-iff-exists-pda-accepts.md)

## Sources

- J. W. Thatcher, "Characterizing derivation trees of context-free grammars through a generalization of finite automata theory", *Journal of Computer and System Sciences* 1 (1967), 317–322, [https://doi.org/10.1016/S0022-0000(67)80022-9](https://doi.org/10.1016/S0022-0000(67)80022-9) (main theorems).
