# Büchi's theorem on regular canonical systems

Prefix rewriting by finitely many rules preserves regularity: the set of words derivable from a regular set by a pushdown-style rewriting system is regular and effectively computable.

**Theorem (Büchi, 1964).** A *regular canonical system* (prefix-rewriting system) over a finite alphabet $\Gamma$ is a finite set $R$ of rules $u \to v$ with $u, v \in \Gamma^{\ast}$ (either side may be the empty word $\varepsilon$), acting by $u w \Rightarrow v w$ for all $w \in \Gamma^{\ast}$; $\Rightarrow^{\ast}$ is the reflexive–transitive closure of $\Rightarrow$. For every such $R$ and every regular language $L \subseteq \Gamma^{\ast}$, the set

$$
\mathrm{post}^{\ast}_R(L) = \{x \in \Gamma^{\ast} : y \Rightarrow^{\ast} x \text{ for some } y \in L\}
$$

is regular, and a finite automaton for it can be computed from $R$ and a finite automaton for $L$. In particular, for a pushdown automaton with control states $P$ and stack alphabet $Z$ (taken disjoint, $\Gamma = P \sqcup Z$), encoding a configuration with control state $p$ and stack $z_1 \cdots z_k$ (top first) as the word $p z_1 \cdots z_k$ over $\Gamma$ turns its moves into prefix rewriting rules, so the set of configurations reachable from a regular set of configurations is regular and computable.

## Expansion

*Removing empty left sides.* Let $\# \notin \Gamma$ be a fresh letter and $R_\# = \{\# u \to \# v : (u \to v) \in R\}$. Since the rules of $R_\#$ apply only at the front of words beginning with $\#$, we have $\mathrm{post}^{\ast}_{R_\#}(\# L) = \# \, \mathrm{post}^{\ast}_R(L)$, and the left quotient of a regular language by $\#$ is regular. So we may assume every left side $u$ is nonempty.

*Saturation.* Let $\mathcal{A}$ be a nondeterministic automaton for $L$, with $\varepsilon$-transitions allowed, whose initial state $\iota$ has no incoming transitions (add a fresh initial state if necessary; $\iota$ is final iff $\varepsilon \in L$). For each rule $r = (u_r \to v_r)$ with $v_r = b_1 \cdots b_k$ and $k \ge 2$, add once and for all fresh *auxiliary* states $c_{r,1}, \dots, c_{r,k-1}$, never final, with transitions $\iota \xrightarrow{b_1} c_{r,1} \xrightarrow{b_2} \cdots \xrightarrow{b_{k-1}} c_{r,k-1}$; these states are shared by all later applications of $r$. Then repeat until nothing changes: whenever the current automaton has a path labelled $u_r$ from $\iota$ to a state $q$, add the transition $\iota \xrightarrow{\varepsilon} q$ if $k = 0$, the transition $\iota \xrightarrow{b_1} q$ if $k = 1$, and the transition $c_{r,k-1} \xrightarrow{b_k} q$ if $k \ge 2$. Since $u_r \ne \varepsilon$ and $\iota$ has no incoming transitions, $q \ne \iota$, so $\iota$ keeps no incoming transitions. The state set is fixed and every step adds a transition between existing states, so the procedure terminates; let $\mathcal{A}'$ be the result.

*Completeness*, $\mathrm{post}^{\ast}_R(L) \subseteq L(\mathcal{A}')$: by induction on the length of a derivation $y \Rightarrow^{\ast} u_r w \Rightarrow v_r w$; an accepting path for $u_r w$ splits as $\iota \xrightarrow{u_r} q \xrightarrow{w} f$, and saturation provides a path $\iota \xrightarrow{v_r} q$. *Soundness*, $L(\mathcal{A}') \subseteq \mathrm{post}^{\ast}_R(L)$: assign rank $0$ to every original transition of $\mathcal{A}$ and every static auxiliary-chain transition $\iota \xrightarrow{b_1} c_{r,1} \xrightarrow{b_2} \cdots \xrightarrow{b_{k-1}} c_{r,k-1}$, and assign rank $t \ge 1$ to the transition inserted at saturation step $t$. Proceed by well-founded induction on the finite multiset of positive ranks of all generated transitions appearing along an accepting path $\pi$ from $\iota$ to a final state (under the Dershowitz–Manna multiset order). If $\pi$ uses no generated transitions, then since auxiliary states are non-final and have no original outgoing transitions into original states, $\pi$ uses only original transitions of $\mathcal{A}$, so its label lies in $L \subseteq \mathrm{post}^{\ast}_R(L)$. Otherwise, let $e$ be the first generated transition along $\pi$, inserted at rank $t \ge 1$ by rule $r = (u_r \to v_r)$ into some state $q$. Because $\iota$ has no incoming transitions and no generated transition occurs before $e$, the prefix of $\pi$ up to and including $e$ is either $e$ itself leaving $\iota$ (when $|v_r| \le 1$) or the static auxiliary chain $\iota \xrightarrow{b_1} c_{r,1} \xrightarrow{b_2} \cdots \xrightarrow{b_{k-1}} c_{r,k-1} \xrightarrow{b_k} q$ ending with $e$ (when $|v_r| \ge 2$). Thus $\pi$ factors as $\iota \xrightarrow{v_r} q \xrightarrow{w} f$, where the prefix has label $v_r$ and contains only the single generated transition $e$ of rank $t$. By the saturation condition at step $t$, there already existed a path $\iota \xrightarrow{u_r} q$ using only transitions of rank strictly less than $t$. Replacing the initial $v_r$-prefix of $\pi$ by this $u_r$-path yields an accepting path for $u_r w$ whose rank multiset replaces one copy of $t$ by finitely many strictly smaller ranks, strictly decreasing the multiset; by the induction hypothesis $u_r w \in \mathrm{post}^{\ast}_R(L)$, and applying $r$ gives $v_r w \in \mathrm{post}^{\ast}_R(L)$.

Key unstated prerequisites needed before this node is ready for formalization:

- Pushdown automata as prefix-rewriting systems, with control states encoded as the first letter of the configuration word
- The reduction to nonempty left sides by a fresh leading marker, and closure of regular languages under left quotient by a letter
- Termination, completeness and soundness of the saturation procedure with shared auxiliary states, as described above
- Elimination of $\varepsilon$-transitions in finite automata

## Depends on

- [Language accepted by a pushdown automaton](../../context-free-grammars-and-parsing/pushdown-automata/accepts.md)
- [Kleene's theorem](../../regular-languages-and-finite-automata/kleene-s-theorem/is-regular-iff-exists-regex.md)

## Proof depends on

- [Language accepted by a pushdown automaton](../../context-free-grammars-and-parsing/pushdown-automata/accepts.md)
- [Kleene's theorem](../../regular-languages-and-finite-automata/kleene-s-theorem/is-regular-iff-exists-regex.md)

## Sources

- J. R. Büchi, "Regular canonical systems", *Archiv für mathematische Logik und Grundlagenforschung* 6 (1964), 91–111, [https://doi.org/10.1007/BF01969548](https://doi.org/10.1007/BF01969548) (main theorem).
