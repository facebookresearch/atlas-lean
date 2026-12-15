# Landweber's characterization of deterministic Büchi languages

An omega-regular language is recognized by a deterministic Büchi automaton exactly when it is the limit of a regular language, exactly when it is a G-delta set, and this property is decidable from a deterministic Muller automaton.

**Theorem (Landweber, 1969).** Let $\Sigma$ be a finite alphabet and give $\Sigma^{\omega}$ the product (Cantor) topology. For $W \subseteq \Sigma^{\ast}$ let $\lim W$ be the set of $\alpha \in \Sigma^{\omega}$ having infinitely many prefixes in $W$. For an $\omega$-regular language $L \subseteq \Sigma^{\omega}$ the following are equivalent: (i) $L$ is accepted by a deterministic Büchi automaton; (ii) $L = \lim W$ for some regular $W \subseteq \Sigma^{\ast}$; (iii) $L$ is a $G_\delta$ subset of $\Sigma^{\omega}$ (a countable intersection of open sets).

Moreover, let $\mathcal{M} = (Q, \Sigma, \delta, q_0, \mathcal{F})$ be a deterministic Muller automaton for $L$ with total transition function $\delta$ and table $\mathcal{F} \subseteq 2^Q$, accepting $\alpha$ iff the set $\mathrm{Inf}(\alpha)$ of states visited infinitely often by its run belongs to $\mathcal{F}$. Call $S \subseteq Q$ a *loop* of $\mathcal{M}$ if $S = \mathrm{Inf}(\alpha)$ for some $\alpha \in \Sigma^{\omega}$; equivalently, $S$ is nonempty, some state of $S$ is reachable from $q_0$, and there is a closed path in the transition graph that visits exactly the states of $S$. Then (i)–(iii) hold if and only if for all loops $S \subseteq S'$ of $\mathcal{M}$, $S \in \mathcal{F}$ implies $S' \in \mathcal{F}$. This condition involves only loops, so entries of $\mathcal{F}$ that are not loops are irrelevant, and it is decidable from $\mathcal{M}$.

## Expansion

(i)$\Leftrightarrow$(ii): for a deterministic Büchi automaton take $W$ the set of finite words whose run ends in an accepting state; conversely, a deterministic finite automaton for $W$, read with the Büchi condition, accepts $\lim W$. (ii)$\Rightarrow$(iii): $\lim W = \bigcap_{k} \bigcup \{ w\Sigma^{\omega} : w \in W,\ |w| \ge k \}$.

*Loop condition implies (i).* Build a deterministic Büchi automaton with states $(q, X)$, where $q$ is the state of $\mathcal{M}$ and $X \subseteq Q$ collects the states visited since the last reset: on reading a letter, move $q$ by $\delta$ and add the new state to $X$; if $X$ then contains some accepting loop $S \in \mathcal{F}$, declare the step accepting and reset $X$ to $\emptyset$. If $\mathrm{Inf}(\alpha) = T \in \mathcal{F}$, then after some point only states of $T$ occur and each occurs infinitely often, so resets happen infinitely often. Conversely, if resets happen infinitely often with the same accepting loop $S$ (some loop recurs, as there are finitely many), every state of $S$ is visited infinitely often, so $S \subseteq \mathrm{Inf}(\alpha)$; $\mathrm{Inf}(\alpha)$ is a loop, hence in $\mathcal{F}$ by the loop condition.

*(iii) implies the loop condition.* Suppose loops $S \subseteq S'$ with $S \in \mathcal{F}$ and $S' \notin \mathcal{F}$. Fix a finite word $u$ whose run ends in a state $s \in S$, and let $C$ be the closed set of words $u \beta$ whose run stays inside $S'$ after $u$. In the complete metric space $C$, the words with $\mathrm{Inf} = S$ and those visiting every state of $S'$ infinitely often are both dense, since any admissible finite continuation can be completed either way using closed paths through $S$ and through $S'$. The second set is a dense $G_\delta$ in $C$ contained in $C \setminus L$; if $L$ were $G_\delta$, then $L \cap C$ would be a dense $G_\delta$ in $C$ as well, and two disjoint dense $G_\delta$ subsets contradict the Baire category theorem. Decidability is immediate: the loops of $\mathcal{M}$ are computable from its transition graph, and there are finitely many pairs to check.

Key unstated prerequisites needed before this node is ready for formalization:

- Deterministic Muller and Büchi automata on infinite words, and the loops (realizable infinity sets) of a deterministic automaton
- Every $\omega$-regular language is accepted by a deterministic Muller automaton (McNaughton), so the decision procedure applies to every $\omega$-regular language given by such an automaton
- Borel classes of the Cantor topology and the Baire category theorem for closed subspaces of $\Sigma^{\omega}$
- The reset construction of a deterministic Büchi automaton from a Muller table whose accepting loops are closed upward among loops

## Depends on

- [Nondeterministic Büchi automata are strictly more expressive than deterministic ones](nondeterministic-buchi-strictly-more-exp.md)
- [Büchi acceptance condition](../emptiness-of-b-chi-automata/mem-language-iff.md)

## Proof depends on

- [Nondeterministic Büchi automata are strictly more expressive than deterministic ones](nondeterministic-buchi-strictly-more-exp.md)
- [Büchi acceptance condition](../emptiness-of-b-chi-automata/mem-language-iff.md)
- [McNaughton's theorem](../rabin-and-streett-automata/mc-naughton-wanted.md)

## Sources

- L. H. Landweber, "Decision problems for ω-automata", *Mathematical Systems Theory* 3 (1969), 376–384, [https://doi.org/10.1007/BF01691063](https://doi.org/10.1007/BF01691063) (characterization of deterministic Büchi languages and of the low Borel classes in terms of the loops of a deterministic Muller automaton).
