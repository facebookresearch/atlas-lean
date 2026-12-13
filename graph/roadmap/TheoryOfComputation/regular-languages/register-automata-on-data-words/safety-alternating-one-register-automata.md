# Safety alternating automata with one register on data ω-words

A safety one-way alternating automaton with one register reads a data $\omega$-word from left to right with one register, branches existentially and universally through positive Boolean formulae, and accepts as long as no branch gets stuck.

**Data $\omega$-words.** A *data $\omega$-word* $\sigma$ over a finite alphabet $\Sigma$ is an $\omega$-word $\sigma(0)\sigma(1)\cdots$ over $\Sigma$ together with an equivalence relation $\sim$ on $\mathbb N$; the classes of $\sim$ are the *data*, and $[i]_\sim$ is the class of position $i$.

**Automata.** For a finite set $Q$ write ${\downarrow}Q=\{{\downarrow}q: q\in Q\}$, a disjoint copy of $Q$, and $\mathcal B^+_{\downarrow}(Q)$ for the positive Boolean formulae over $Q\cup{\downarrow}Q$:

$$
\varphi ::= q \mid {\downarrow}q \mid \top \mid \bot \mid \varphi\wedge\varphi \mid \varphi\vee\varphi .
$$

A pair $(Q',Q'_{\downarrow})$ of subsets of $Q$ satisfies $q$ iff $q\in Q'$, satisfies ${\downarrow}q$ iff $q\in Q'_{\downarrow}$, always satisfies $\top$, never satisfies $\bot$, and satisfies conjunctions and disjunctions componentwise. A *safety one-way alternating automaton with one register* (safety 1ARA$_1$) is a tuple $\mathcal A=\langle\Sigma,Q,q_I,\delta\rangle$ with a finite alphabet $\Sigma$, a finite set $Q$ of states, an initial state $q_I\in Q$ and a transition function

$$
\delta: Q\times\Sigma\times\{{\uparrow},{\not\uparrow}\}\to\mathcal B^+_{\downarrow}(Q).
$$

**Runs and acceptance.** A configuration is a pair $\langle q,D\rangle$ of a state and a class $D$ of $\sim$, the register value. For a position $i$ and finite sets $F,F'$ of configurations, $F\xrightarrow{\sigma,i}F'$ means that for each $\langle q,D\rangle\in F$ there is a pair $(Q_{\langle q,D\rangle},Q^{\downarrow}_{\langle q,D\rangle})$ of subsets of $Q$ satisfying $\delta(q,\sigma(i),{\uparrow})$ if $D=[i]_\sim$ and $\delta(q,\sigma(i),{\not\uparrow})$ if $D\neq[i]_\sim$, such that

$$
F'=\{\langle q',D\rangle:\langle q,D\rangle\in F,\ q'\in Q_{\langle q,D\rangle}\}\cup\{\langle q',[i]_\sim\rangle:\langle q,D\rangle\in F,\ q'\in Q^{\downarrow}_{\langle q,D\rangle}\}:
$$

states chosen without ${\downarrow}$ keep their register value, and those chosen under ${\downarrow}$ store the class of position $i$. $\mathcal A$ *accepts* $\sigma$ iff it has an infinite run $F_0\xrightarrow{\sigma,0}F_1\xrightarrow{\sigma,1}\cdots$ with $F_0=\{\langle q_I,[0]_\sim\rangle\}$; $L(\mathcal A)$ is the set of data $\omega$-words over $\Sigma$ that $\mathcal A$ accepts. A configuration whose formula no pair satisfies blocks the run, and one that may choose $Q'=Q'_{\downarrow}=\emptyset$ accepts from then on, so every infinite run counts as accepting: this is the safety acceptance condition.

## Depends on

None.

## Proof depends on

This is a definition.

## Remarks

The source's claims beyond the statement above. "Proposition 2.2. The language of each safety 1ARA$_1$ is safety", that is, closed under limits of finite prefixes, and "Proposition 2.3. Safety 1ARA$_1$ are closed under finite intersections and finite unions, in logarithmic space." (Lazić, Section 2.2.) "The definition of safety one-way alternating 1-register automata below is based on the more general one of weak two-way alternating register automata in [Demri and Lazić 2009]." (Lazić, Section 2.2.)

The one-way automata with one register of Demri and Lazić, which accept by a weak (rank parity) condition, are [one-way alternating automata with one register](one-way-alternating-one-register-automata.md).

## Sources

- Ranko Lazić, "Safety alternating automata on data words", *ACM Transactions on Computational Logic* 12(2), article 10, 2011, doi:[10.1145/1877714.1877716](https://doi.org/10.1145/1877714.1877716); read in arXiv:0802.4237v3 ([arXiv](https://arxiv.org/abs/0802.4237v3)), whose numbering is used: Section 2.1 (data words) and Section 2.2 (register automata), with Propositions 2.2 and 2.3.
