# Greibach's undecidability theorem for language properties

For any class of languages with undecidable universality and simple closure properties, every nontrivial property that holds of all regular languages and is preserved by quotients by letters is undecidable; in particular regularity of context-free languages is undecidable.

**Theorem (Greibach, 1968).** Fix a countably infinite set $\mathbb{A}$ of symbols; a language is a subset of $\Delta^{\ast}$ for some finite $\Delta \subseteq \mathbb{A}$, so that a language over $\Delta$ is also a language over every finite $\Delta' \supseteq \Delta$. Let $\mathcal{C}$ be a class of languages given by effective descriptions such that:

- (a) from descriptions of $L, L' \in \mathcal{C}$ and of a regular language $K$ over any finite alphabet one can compute descriptions in $\mathcal{C}$ of $L \cup L'$, $K L$ and $L K$;
- (b) there is a finite alphabet $\Sigma_0 \subseteq \mathbb{A}$ such that for every finite alphabet $\Sigma$ with $\Sigma_0 \subseteq \Sigma \subseteq \mathbb{A}$ it is undecidable, given $L \in \mathcal{C}$ with $L \subseteq \Sigma^{\ast}$, whether $L = \Sigma^{\ast}$.

Let $P$ be a property of languages, that is, of sets of words, such that $P$ holds for every regular language, $P$ fails for some $L_0 \in \mathcal{C}$, and $P$ is preserved under right quotient by a single letter: if $L$ has $P$ then so does $L/a = \{w : wa \in L\}$ for every $a \in \mathbb{A}$. Then it is undecidable, given $L \in \mathcal{C}$, whether $L$ has $P$.

In particular, regularity is undecidable for context-free languages: context-free languages satisfy (a) effectively, they satisfy (b) with $\Sigma_0 = T$, where $T$ is a finite alphabet over which universality of context-free grammars is undecidable (because for every finite $\Sigma \supseteq T$ and every context-free $L \subseteq T^{\ast}$, the context-free language $L \cup (\Sigma^{\ast} \setminus T^{\ast})$ equals $\Sigma^{\ast}$ if and only if $L = T^{\ast}$), regularity holds for regular languages, fails for the context-free language $\{a^k b^k : k \ge 0\}$, and is preserved by right quotients.

## Expansion

Let $L_0 \in \mathcal{C}$ fail $P$, say $L_0 \subseteq \Delta_0^{\ast}$, and put $\Sigma = \Sigma_0 \cup \Delta_0$, a finite alphabet containing $\Sigma_0$, so universality over $\Sigma$ is undecidable by (b). Choose a fresh letter $\# \in \mathbb{A} \setminus \Sigma$. For $L \in \mathcal{C}$ with $L \subseteq \Sigma^{\ast}$ let

$$
L' = L_0\, \# \,\Sigma^{\ast} \;\cup\; \Sigma^{\ast} \,\#\, L,
$$

which lies in $\mathcal{C}$ and is computable from $L$ by (a), since $\# \Sigma^{\ast}$ and $\Sigma^{\ast} \#$ are regular. If $L = \Sigma^{\ast}$ then, as $L_0 \subseteq \Sigma^{\ast}$, $L' = \Sigma^{\ast} \# \Sigma^{\ast}$ is regular and has $P$. If $L \ne \Sigma^{\ast}$, pick $v \in \Sigma^{\ast} \setminus L$. Every word of $L'$ contains exactly one $\#$, so $x \# v \in L'$ holds iff $x \in L_0$ (the second part would need $v \in L$); hence the right quotient of $L'$ by the word $\# v$ is $L_0$. This quotient is obtained by quotienting by the letters of $\# v$ one at a time, starting from the last, so if $L'$ had $P$ then $L_0$ would have $P$; thus $L'$ fails $P$. Therefore $L = \Sigma^{\ast}$ iff $L'$ has $P$, and a decision procedure for $P$ on $\mathcal{C}$ would decide universality over $\Sigma$, contradicting (b). The fixed set $\mathbb{A}$ is what lets the negative instance $L_0$, the universality instances over $\Sigma$ and the fresh delimiter live in one construction.

Key unstated prerequisites needed before this node is ready for formalization:

- Undecidability of universality ($L = T^{\ast}$) for context-free grammars over some finite alphabet $T$ (Bar-Hillel, Perles and Shamir), and its transfer to every finite $\Sigma \supseteq T$ by adding the regular language $\Sigma^{\ast} \setminus T^{\ast}$
- Effective closure of context-free languages under union and concatenation with regular languages
- Right quotients by words as iterated right quotients by letters, and closure of regular languages under right quotient
- Non-regularity of $\{a^k b^k : k \ge 0\}$

## Depends on

- [Context-free languages are exactly the languages of finite pushdown automata](../../context-free-grammars-and-parsing/pushdown-automata-and-context-free-grammars/is-context-free-iff-exists-pda-accepts.md)
- [Whether a context-free grammar generates every word is undecidable](../../../undecidable-problems/undecidable-problems-for-context-free-grammars/exists-not-tm2-decidable-univ.md)

## Proof depends on

- [Context-free languages are exactly the languages of finite pushdown automata](../../context-free-grammars-and-parsing/pushdown-automata-and-context-free-grammars/is-context-free-iff-exists-pda-accepts.md)
- [Whether a context-free grammar generates every word is undecidable](../../../undecidable-problems/undecidable-problems-for-context-free-grammars/exists-not-tm2-decidable-univ.md)

## Sources

- S. A. Greibach, "A note on undecidable properties of formal languages", *Mathematical Systems Theory* 2 (1968), 1–6, [https://doi.org/10.1007/BF01691341](https://doi.org/10.1007/BF01691341) (main theorem and its application to regularity of context-free languages).
