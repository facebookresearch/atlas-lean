# Satisfaction in the multimodal μ-calculus

For [formulas with named variables and actions](multimodal-mu-formulas.md), take a transition system $M$ with a nonempty state set $S$, a relation $R_a\subseteq S\times S$ for each action $a$, and an interpretation $\rho$ of the propositional letters by subsets of $S$. Read the constants with $\rho(\bot)=\varnothing$ and $\rho(\top)=S$. An assignment $v$ gives each variable a subset of $S$.

Write $D_v(\alpha)$ for the states satisfying $\alpha$ in $M$ under $v$. Define these sets recursively:

- A letter $p$ denotes $\rho(p)$, its negation denotes $S\setminus\rho(p)$, and a variable $X$ denotes $v(X)$.
- Conjunction takes the intersection of the two denotations and disjunction takes their union.
- At a state $s$, the $a$-successors are the states $t$ with $(s,t)\in R_a$. For $\langle a\rangle\alpha$, some such $t$ must belong to $D_v(\alpha)$; for $[a]\alpha$, every such $t$ must belong to it.
- A state $s$ satisfies a cover $a\to A$ exactly when both conditions hold: for each $\alpha\in A$, some $a$-successor of $s$ belongs to $D_v(\alpha)$; and for every $a$-successor $t$ of $s$, there is some $\alpha\in A$ with $t\in D_v(\alpha)$. The same quantifiers apply to $A=\varnothing$ and to states without $a$-successors.

For a binder with body $\alpha$, put $F(T)=D_{v[X\mapsto T]}(\alpha)$ for $T\subseteq S$, where only the value of $X$ changes, to $T$. The two remaining clauses are

$$
\begin{aligned}
D_v(\mu X.\alpha)&=\bigcap\{T\subseteq S:F(T)\subseteq T\},\\
D_v(\nu X.\alpha)&=\bigcup\{T\subseteq S:T\subseteq F(T)\}.
\end{aligned}
$$

Write $M,s,v\models\alpha$ for $s\in D_v(\alpha)$.

## Depends on

- [Multimodal μ-calculus formulas with the cover constructor](multimodal-mu-formulas.md)

## Proof depends on

None.

## Sources

- D. Janin and I. Walukiewicz, [*Automata for the modal μ-calculus and related results*](https://www.brics.dk/RS/95/27/BRICS-RS-95-27.pdf), BRICS RS-95-27 (May 1995), §2, pp. 3–4, transition systems, truth sets and Definition 2.5. The report's final publication list records its acceptance for MFCS 1995 (entry RS-95-27, read 2026-12-19).
