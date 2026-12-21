# Kripke structure for a two-counter machine

Let $M$ have two counters $C,D$ taking nonnegative integer values and a list of $n\ge 1$ instructions indexed by $1,\ldots,n$. Execution starts at instruction $1$ with both counters zero. For $X\in\{C,D\}$, an increment instruction adds one to $X$ and jumps to $j$; a test instruction jumps to $j$ if $X=0$ and otherwise subtracts one from $X$ and jumps to $k$. All jump targets lie in $\{1,\ldots,n\}$. A halt instruction terminates execution.

Define the finite Kripke structure $S_M$ with initial state $q_1$, a state $q_i$ for each instruction, and three additional states $r_i,s_i,t_i$ for each test instruction. All these states are distinct. Use distinct atomic propositions $\mathit{halt}$ and $X^+,X^-,X^{\bar 0},X^0$ for each $X\in\{C,D\}$. The edges and labels are as follows:

- For an increment of $X$ at $i$ with target $j$, put the edge $q_i\to q_j$ and give $q_i$ the label $X^+$.
- For a test of $X$ at $i$ with zero target $j$ and decrement target $k$, put the two paths $q_i\to r_i\to q_k$ and $q_i\to s_i\to t_i\to q_j$. Give $r_i,s_i,t_i$ the labels $X^-,X^{\bar 0},X^0$, respectively, and leave $q_i$ unlabeled.
- For a halt instruction at $i$, give $q_i$ the label $\mathit{halt}$ and the self-loop $q_i\to q_i$ to make the relation total.

There are no other edges or labels.

## Depends on

- [Counting CTL](counting-ctl.md)

## Proof depends on

None.

## Sources

- F. Laroussinie, A. Meyer and E. Petonnet, "Counting CTL", Logical Methods in Computer Science 9(1), paper 3 (2013), doi:10.2168/LMCS-9(1:3)2013, arXiv:1211.4651v4, Section 4.3, proof of Theorem 4.12, p. 19; Section 2.1, Definition 2.1, p. 3.
