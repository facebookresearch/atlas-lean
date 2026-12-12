# Forward alternating tree automata with one register

A forward alternating tree automaton with one register reads a data tree downward and rightward, holding at each node a finite set of threads, each of which is a state together with one stored datum that the data read later can be compared with for equality.

Let $\Sigma$ be a finite alphabet and $\mathbb{D}$ an infinite set of *data*, whose elements can only be compared for equality (the source writes $D$ for this set). A *data tree* is a countable, unranked, ordered forest each of whose nodes carries a letter of $\Sigma$ and a datum of $\mathbb{D}$; its roots are regarded as siblings with no parent, and it may have infinite branches, infinite siblinghoods, or both. Such a forest is represented by a binary tree with the same nodes, in which the two children of a node are its first child and its next sibling in the forest, so that moving downward and rightward in the forest is moving to the left-hand and to the right-hand child of the representation.

The source works throughout with that binary representation, giving its objects the same two names, in the following normal form. A *tree* is a triple $\langle N, \Sigma, \Lambda \rangle$ in which $N \subseteq \{0,1\}^*$ is prefix-closed and has more than one element, each $n \in N$ has either both of $n \cdot 0$ and $n \cdot 1$ in $N$ (a *nonleaf*) or neither of them (a *leaf*), and $\Lambda$ maps the nonleaf elements of $N$ to $\Sigma$; so leaves carry no letter, and the root $\varepsilon$ is a nonleaf. A *data tree* is such a tree together with a map $\Delta$ from its nonleaf nodes to $\mathbb{D}$, and $\mathrm{tree}(\tau)$ denotes the tree underlying a data tree $\tau$.

For a finite set $Q$ of states, the *positive Boolean formulas* $B^+(Q)$ are given by the grammar

$$\varphi ::= q(0, \downarrow) \mid q(0, \not\downarrow) \mid q(1, \downarrow) \mid q(1, \not\downarrow) \mid \top \mid \bot \mid \varphi \wedge \varphi \mid \varphi \vee \varphi \qquad (q \in Q).$$

A *forward alternating tree $1$-register automaton* (ATRA$_1$) is a tuple $A = \langle \Sigma, Q, q_I, F, \delta \rangle$ of a finite alphabet $\Sigma$, a finite set $Q$ of states, an initial state $q_I \in Q$, a set $F \subseteq Q$ of final states, and a transition function $\delta : Q \times \Sigma \times \{\mathrm{tt}, \mathrm{ff}\} \to B^+(Q)$.

A *thread* is a pair $\langle q, d \rangle$ of a state and a datum, the datum being the value of the register, and a *configuration* is a finite set of threads. A quadruple $R_{0\downarrow}, R_{0\not\downarrow}, R_{1\downarrow}, R_{1\not\downarrow}$ of subsets of $Q$ satisfies the atom $r(c, s)$, for $c \in \{0, 1\}$ and $s$ one of $\downarrow$ and $\not\downarrow$, when $r \in R_{cs}$, and satisfies $\top$, $\bot$, conjunctions and disjunctions as usual. For configurations $G$, $H_0$ and $H_1$, a letter $a \in \Sigma$ and a datum $e \in \mathbb{D}$, write $G \to^{e}_{a} H_0, H_1$ when for every thread $\langle q, d \rangle \in G$ there is such a quadruple satisfying $\delta(q, a, d = e)$, whose third argument is $\mathrm{tt}$ if $d = e$ and $\mathrm{ff}$ otherwise, with

$$\{\langle r, e \rangle : r \in R_{c\downarrow}\} \cup \{\langle r, d \rangle : r \in R_{c\not\downarrow}\} \subseteq H_c \quad \text{for both } c \in \{0, 1\}.$$

An atom $r(c, \downarrow)$ thus sends the state $r$ to the child $c$ with the datum of the current node stored in the register, and $r(c, \not\downarrow)$ sends it there with the register unchanged.

A *run* of $A$ on a data tree $\langle N, \Sigma, \Lambda, \Delta \rangle$ is a map $n \mapsto G_n$ from its nodes to configurations such that $\langle q_I, \Delta(\varepsilon) \rangle \in G_\varepsilon$ and $G_n \to^{\Delta(n)}_{\Lambda(n)} G_{n \cdot 0}, G_{n \cdot 1}$ for every nonleaf $n$. The run is *final* when only final states occur in the configuration at each leaf, and *finite* when there is an $l$ such that $G_n$ is empty for every node $n$ of length at least $l$. The conditions defining a run bound its configurations from below, so a run may carry further threads of its own; being final or finite bounds them from above.

The automaton *accepts* a finite data tree when it has a final run on it, *safety-accepts* a data tree when it has a final run on it, and *co-safety-accepts* a data tree when it has a final finite run on it. Write $L^{\mathrm{fin}}(A)$ for the set of finite data trees with alphabet $\Sigma$ that $A$ accepts, $L^{\mathrm{saf}}(A)$ for the set of data trees with alphabet $\Sigma$ that it safety-accepts, and $L^{\mathrm{cos}}(A)$ for the set of those it co-safety-accepts. On finite data trees the three modes coincide.

## Depends on

- [Register automata on data words](register-automata-on-data-words.md)

## Proof depends on

None.

## Sources

- M. Jurdziński and R. Lazić, "Alternating automata on data trees and XPath satisfiability", *ACM Transactions on Computational Logic* 12(3), 2011, article 19, pp. 1–21, doi:[10.1145/1929954.1929956](https://doi.org/10.1145/1929954.1929956); read in arXiv:0805.0330v4 ([arXiv](https://arxiv.org/abs/0805.0330v4)), whose numbering is used here: the introduction (data trees, and what "forward" means), Section 2.1 (trees and data trees) and Section 2.2 (the automata, their runs, the three acceptance modes and Remark 2.1).
