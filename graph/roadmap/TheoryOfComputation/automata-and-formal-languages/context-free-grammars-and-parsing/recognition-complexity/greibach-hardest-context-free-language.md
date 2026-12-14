# Greibach's hardest context-free language

There is a single context-free language from which every context-free language, apart from the question whether it contains the empty word, is obtained as an inverse image under a nonerasing homomorphism.

**Theorem (Greibach, 1973).** There is a context-free language $L_0$ over a finite alphabet $\Delta$ such that for every context-free language $L$ over a finite alphabet $\Sigma$ there is a monoid homomorphism $h : \Sigma^{\ast} \to \Delta^{\ast}$ that is *nonerasing* ($h(a) \ne \varepsilon$ for every $a \in \Sigma$) with

$$
L \setminus \{\varepsilon\} = h^{-1}(L_0) \setminus \{\varepsilon\}.
$$

Empty-word convention: since $h(\varepsilon) = \varepsilon$, the empty word lies in $h^{-1}(L_0)$ exactly when it lies in $L_0$, independently of $L$; so the representation determines $L$ only up to the empty word, and whether $\varepsilon \in L$ is a separate bit of information. Consequently, if $L_0$ can be recognized in time $T(n)$ (respectively space $S(n)$), with $T$ and $S$ nondecreasing, then every context-free language $L$ can be recognized in time $O(n + T(cn))$ (respectively space $O(\log n + S(cn))$), where $c = \max_a |h(a)|$: on input $w \ne \varepsilon$ compute $h(w)$, of length at most $c|w|$, and test $h(w) \in L_0$, answering the fixed bit on input $\varepsilon$.

## Expansion

Take a grammar for $L \setminus \{\varepsilon\}$ in Greibach normal form, so that every production has the form $A \to a B_1 \cdots B_k$ with $a$ a terminal. Encode each letter $a \in \Sigma$ by a nonempty word $h(a)$ listing, in a bracketed format with separators, all productions whose right-hand side begins with $a$, separated by choice markers. $L_0$ consists of words formed by choosing one alternative in each block such that the chosen productions form a leftmost derivation from the start symbol, checked by a Dyck-language condition on the nonterminals pushed and popped; this check is context-free. Then a nonempty word $w$ is in $L$ iff $h(w) \in L_0$. Because $h$ is nonerasing, the preimage of $L_0$ never collapses a nonempty input to the empty word, and the empty word is handled only by the separate bit above.

Key unstated prerequisites needed before this node is ready for formalization:

- Greibach normal form for context-free grammars
- Dyck languages and the Chomsky–Schützenberger theorem
- Closure of context-free languages under inverse homomorphisms

## Depends on

- [The Chomsky–Schützenberger theorem](../../context-free-closure-pumping-and-extensions/chomsky-sch-tzenberger-theorem/chomsky-schutzenberger.md)
- [Context-free languages are exactly the languages of finite pushdown automata](../pushdown-automata-and-context-free-grammars/is-context-free-iff-exists-pda-accepts.md)

## Proof depends on

- [The Chomsky–Schützenberger theorem](../../context-free-closure-pumping-and-extensions/chomsky-sch-tzenberger-theorem/chomsky-schutzenberger.md)
- [Context-free languages are exactly the languages of finite pushdown automata](../pushdown-automata-and-context-free-grammars/is-context-free-iff-exists-pda-accepts.md)
- [Greibach normal form: every context-free grammar has an equivalent one](../greibach-normal-form/exists-greibach-normal-form.md)

## Sources

- S. A. Greibach, "The hardest context-free language", *SIAM Journal on Computing* 2 (1973), 304–310, [https://doi.org/10.1137/0202025](https://doi.org/10.1137/0202025) (main theorem and its complexity corollary).
