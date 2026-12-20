# Membership in the Culik–Yu classes of cellular automata is undecidable

For one-dimensional cellular automata it is undecidable whether all finite configurations evolve to the quiescent configuration, and undecidable whether an automaton lies in each of the first three classes of the Culik–Yu formalization of Wolfram's classification, even when choosing only between the first two.

**Classes.** Let $A=(S,N,f)$ be a one-dimensional [cellular automaton](../cellular-automata-on-z-d.md) with global map $G$, given as an instance by its finite state set $S$, its finite neighborhood $N\subseteq\mathbb Z$, the table of its local rule $f$ and its distinguished quiescent state $q$. A state $s$ is *stable* if $f(s,\dots,s)=s$; a configuration is *$s$-finite* if all but finitely many cells are in state $s$, and a distinguished stable state $q$ is the *quiescent* state, with *finite* configurations the $q$-finite ones (see [finite, periodic and Garden-of-Eden configurations](../finite-periodic-and-garden-of-eden-configurations.md)). A configuration $c$ *evolves to* $c'$ if $G^i(c)=c'$ for some $i\ge0$. Culik and Yu define:

- $A$ is in *Class One* if there is a stable state $s$ such that every $s$-finite configuration evolves to the homogeneous configuration of $s$;
- $A$ is in *Class Two* if there is a stable state $s$ such that every $s$-finite configuration has an ultimately periodic evolution $c,G(c),G^2(c),\dots$;
- $A$ is in *Class Three* if there is a stable state $s$ such that, for $s$-finite configurations $c_1,c_2$, it is decidable whether $c_1$ evolves to $c_2$;
- Class Four contains all cellular automata.

The classes form a hierarchy, each containing the previous one.

**Theorem (Culik and Yu).** For one-dimensional cellular automata:

1. it is undecidable whether all finite configurations of a given automaton evolve to the quiescent configuration (Theorem 5), and undecidable whether a given automaton is in Class One (Corollary 1);
2. it is undecidable whether a given automaton is in Class Two (Theorem 8), and whether a given automaton of Class Two is in Class One (Theorem 9);
3. it is undecidable whether a given automaton is in Class Three (Theorem 12).

The source notes that its results other than those on limit languages extend easily to cellular automata of higher dimension. A cellular automaton that simulates a universal Turing machine is not in Class Three (Theorem 10), and the product of two cellular automata lies in the higher of their two classes.

## Depends on

- [Cellular automata on $\mathbb{Z}^d$](../cellular-automata-on-z-d.md)
- [Finite, periodic and Garden-of-Eden configurations](../finite-periodic-and-garden-of-eden-configurations.md)
- [Decidability by multi-stack machines](../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Emptiness is undecidable](../../../computability/undecidable-properties-of-programs/emptiness-and-equivalence-problems-for-programs/not-tm2-decidable-empty.md)
- [The halting problem for single-tape Turing machines is undecidable](../../../computability/undecidable-properties-of-programs/halting-problem-for-single-tape-turing-machines/exists-not-tm2-decidable-tm0-halts-on.md)

## Expansion

A good expansion links pages for the three problems that the source reduces: the emptiness problem for Turing machines, in "the Turing machine model with a single one-way infinite tape and a single read-write head" (proof of Theorem 5); the problem whether a Turing machine halts when started from every instantaneous description, which Corollary 2 shows undecidable and the proof of Theorem 8 uses; and the halting problem on a given input, for the construction in the proof of Theorem 12, which simulates the machine beside "a universal Turing machine $U$".

## Sources

- Karel Culik II and Sheng Yu, "Undecidability of CA classification schemes", *Complex Systems* 2(2), pp. 177–190, 1988; read in the open-access copy published by the journal ([PDF](https://wpmedia.wolfram.com/sites/13/2018/02/02-2-2.pdf)): the definitions of Section 2, Definitions 1–3, Theorem 5 and Corollaries 1 and 2, Theorems 8 and 9, Theorems 10 and 12, and the abstract.
