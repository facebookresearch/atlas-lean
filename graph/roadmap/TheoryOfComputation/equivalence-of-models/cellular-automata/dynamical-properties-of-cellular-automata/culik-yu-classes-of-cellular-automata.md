# Culik–Yu classes of cellular automata

Culik and Yu define four classes of one-dimensional [cellular automata](../cellular-automata-on-z-d.md) by their behavior on finite configurations, as a more specific definition of the four classes of Wolfram's classification (Section 1 of the source).

**Conventions.** A cellular automaton $A=(S,N,f)$ has a finite state set $S$, a finite neighborhood $N\subseteq\mathbb Z$ and a local rule $f$, with global map $G$; as an instance it is given by $S$, $N$, the table of $f$ and its distinguished quiescent state $q$. A state $s$ is *stable* if $f(s,\dots,s)=s$. The *homogeneous configuration* of $s$ has every cell in state $s$, and a configuration is *$s$-finite* if all but finitely many of its cells are in state $s$. The distinguished stable state $q$ is the *quiescent state*, its homogeneous configuration is the *quiescent configuration*, and the $q$-finite configurations are the *finite* configurations (see [finite, periodic and Garden-of-Eden configurations](../finite-periodic-and-garden-of-eden-configurations.md)). A configuration $c$ *evolves to* $c'$ if $G^i(c)=c'$ for some $i\ge0$, and $c$ has an *ultimately periodic evolution* if its evolution sequence $c,G(c),G^2(c),\dots$ is ultimately periodic.

**Classes.** The automaton $A$ is in

- *Class One* if there is a stable state $s$ such that every $s$-finite configuration evolves to the homogeneous configuration of $s$ (Definition 1);
- *Class Two* if there is a stable state $s$ such that every $s$-finite configuration has an ultimately periodic evolution (Definition 2);
- *Class Three* if there is a stable state $s$ such that one algorithm decides, for all pairs $c_1,c_2$ of $s$-finite configurations given as input, whether $c_1$ evolves to $c_2$ (Definition 3);
- *Class Four*, which contains all cellular automata (Definition 3).

The classes form a hierarchy: each contains the previous one.

## Depends on

- [Cellular automata on $\mathbb{Z}^d$](../cellular-automata-on-z-d.md)
- [Finite, periodic and Garden-of-Eden configurations](../finite-periodic-and-garden-of-eden-configurations.md)
- [Decidability by multi-stack machines](../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

None.

## Remarks

The source's claims beyond the statement above. For a stable state $s$ and an $s$-finite configuration $c$, its *descendant language* consists of the finite words obtained from $c,G(c),G^2(c),\dots$ by removing their exterior cells in state $s$ (Section 2, pp. 179–180).

Theorem 11 (p. 186) characterizes Class Three by these languages: for some choice of $s$, the descendant languages of all $s$-finite configurations have to be decidable. The source calls this a restatement of Definition 3. For the definition above it is one under two readings: a single algorithm decides, for every $s$-finite $c$ and every finite word, whether the word is in the descendant language of $c$; and Class Three asks whether $c_1$ evolves to some translate of $c_2$, because a descendant language does not record positions.

The *product* of two automata $A_1$ and $A_2$ of the same dimension, with local rules $f_1$ and $f_2$ and quiescent states $q_1$ and $q_2$, has the pairs of their states as states, the quiescent state $(q_1,q_2)$, and two tracks, on which it runs $f_1$ and $f_2$ side by side (Definition 4, pp. 187–188). If $A_1$ is in Class $l_1$ and $A_2$ in Class $l_2$, their product is in Class $\max(l_1,l_2)$ (Theorem 13, p. 188).

The source treats one-dimensional automata. It says that all its results except the one on limit languages extend easily to higher dimensions (Section 2, p. 179).

## Sources

- Karel Culik II and Sheng Yu, "Undecidability of CA classification schemes", *Complex Systems* 2(2), pp. 177–190, 1988; read in the open-access copy published by the journal ([PDF](https://wpmedia.wolfram.com/sites/13/2018/02/02-2-2.pdf)): Section 1 (the four classes and the more specific definition), Section 2 (cellular automata, stable and quiescent states, homogeneous, $s$-finite and finite configurations, evolution and descendant languages), Definition 1 (Section 3), Definition 2 and the sentence after it (Section 4), Definition 3 and the sentence after it (Section 5), Theorem 11 and its proof (p. 186), and Section 6.
