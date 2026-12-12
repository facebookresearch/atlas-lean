# One-way alternating automata with one register on data words

A one-way alternating automaton with one register reads a data word from left to right, may store the datum of the current position in its register and test the current datum against it, branches both existentially and universally, and accepts infinite runs by the weak (rank parity) condition.

**Data words.** A *data word* $\sigma$ over a finite alphabet $\Sigma$ is a nonempty finite or infinite word $\sigma(0)\sigma(1)\cdots$ over $\Sigma$ together with an equivalence relation $\sim$ on its set of positions; $|\sigma|\in\{1,2,\dots\}\cup\{\omega\}$ is its length and $[i]_\sim$ the class of position $i$. The classes are the *data*: a data word abstracts a word over $\Sigma\times\mathbb A$, for an infinite set $\mathbb A$ of values compared only for equality, by recording which positions carry equal values. A data word of length $\omega$ is a *data $\omega$-word*.

**Automata.** A *one-way alternating register automaton with one register* (1ARA$_1$) is a tuple $\mathcal A=\langle\Sigma,Q,q_I,\delta,\rho,\gamma\rangle$ where $\Sigma$ is a finite alphabet, $Q$ a finite set of locations, $q_I\in Q$ the initial location, and $\delta$ assigns to each location $q$ a transition formula of one of the following forms, with $q',q''\in Q$:

- a test $q'\lhd\beta\rhd q''$, where $\beta$ is a letter $a\in\Sigma$, the symbol $\mathsf{end}$ or the symbol ${\uparrow}$;
- a store ${\downarrow}q'$;
- a conjunction $q'\wedge q''$ or a disjunction $q'\vee q''$;
- $\top$ or $\bot$;
- a move $\mathsf Xq'$ or a dual move $\overline{\mathsf X}q'$.

The rank map $\rho:Q\to\mathbb N$ satisfies $\rho(q')\le\rho(q)$ whenever $q'$ occurs in $\delta(q)$, and the height map $\gamma:Q\to\mathbb N$ satisfies $\gamma(q'),\gamma(q'')<\gamma(q)$ whenever $\delta(q)$ is a test, a store, a conjunction or a disjunction; so every transition that stays at the same position lowers the height.

**Acceptance.** For a data word $\sigma$ over $\Sigma$, the acceptance game of $\mathcal A$ over $\sigma$ is played between player 1, the automaton, and player 2, the pathfinder. Its positions are the triples $\langle i,q,v\rangle$ with $i<|\sigma|$ a position, $q\in Q$ and $v$ a register value, either empty or a class of $\sim$. The successors of $\langle i,q,v\rangle$ depend on $\delta(q)$:

- for $q'\lhd\beta\rhd q''$: the single successor $\langle i,q',v\rangle$ if $\beta$ holds and $\langle i,q'',v\rangle$ otherwise, where $a$ holds iff $\sigma(i)=a$, $\mathsf{end}$ holds iff $i+1=|\sigma|$, and ${\uparrow}$ holds iff $v$ is nonempty and $i\in v$;
- for ${\downarrow}q'$: the single successor $\langle i,q',[i]_\sim\rangle$;
- for $q'\vee q''$ (a position of player 1) and $q'\wedge q''$ (a position of player 2): the successors $\langle i,q',v\rangle$ and $\langle i,q'',v\rangle$;
- for $\top$, a position of player 2, and for $\bot$, a position of player 1: no successor;
- for $\mathsf Xq'$ and $\overline{\mathsf X}q'$: the single successor $\langle i+1,q',v\rangle$ if $i+1<|\sigma|$; if $i+1=|\sigma|$ there is no successor, and the position belongs to player 1 for $\mathsf Xq'$ and to player 2 for $\overline{\mathsf X}q'$.

A finite play that reaches a position without successors is won by player 1 iff that position belongs to player 2. Along an infinite play the ranks of the locations never increase, so they are eventually constant; player 1 wins it iff that eventual rank is even. $\mathcal A$ *accepts* $\sigma$ iff player 1 has a winning strategy from $\langle 0,q_I,\text{empty}\rangle$. Write $L_{<\omega}(\mathcal A)$ and $L_\omega(\mathcal A)$ for the sets of finite data words and of data $\omega$-words that $\mathcal A$ accepts; over data $\omega$-words $\mathsf{end}$ never holds and every move has a successor.

$\mathcal A$ is *universal* if no $\delta(q)$ is a disjunction, and *nondeterministic* if no $\delta(q)$ is a conjunction.

## Depends on

None.

## Proof depends on

This is a definition.

## Remarks

The rank condition is the weak acceptance mechanism of Muller, Saoudi and Schupp, which the source uses for infinite data words. The source defines register automata with any number of registers that may also move backwards; the automata here are its one-way automata with one register, the class it writes 1ARA$_1$ (and 1URA$_1$, 1NRA$_1$ for the universal and nondeterministic ones). With one register a register valuation, a finite partial map from register names to classes, is an empty or a stored class.

## Sources

- S. Demri and R. Lazić, "LTL with the freeze quantifier and register automata", *ACM Transactions on Computational Logic* 10(3), article 16, 2009, doi:[10.1145/1507244.1507246](https://doi.org/10.1145/1507244.1507246); read in arXiv:cs/0610027v3 ([arXiv](https://arxiv.org/abs/cs/0610027v3)), whose numbering is used: Section 2.1 (data words), Section 2.4 (weak games and their winning conditions) and Section 2.5 (register automata, one-way, universal and nondeterministic automata, and the acceptance games of Figure 2).
