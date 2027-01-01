# Deterministic, nondeterministic and parity branching programs

A *branching program* on the Boolean variables $x_1,\dots,x_n$ is a finite directed acyclic graph with three distinct special vertices: a source $s$ and two sinks $h_0$ and $h_1$, which have no outgoing edges. Each edge is either *labeled* with a test $x_i=b$, for some $i\in\{1,\dots,n\}$ and $b\in\{0,1\}$, or *unlabeled*. On an input $a\in\{0,1\}^n$, an edge is *consistent* with $a$ if it is unlabeled or its test holds, that is, $a_i=b$. The *size* of a program is how many labeled edges it has; unlabeled edges are free.

- **Deterministic programs.** A branching program is *deterministic* if it has no unlabeled edges and every vertex other than $h_0$ and $h_1$ has exactly two outgoing edges, labeled $x_i=0$ and $x_i=1$ for one variable $x_i$. On an input $a$ the computation starts at $s$ and repeatedly follows the outgoing edge consistent with $a$ until it reaches $h_0$ or $h_1$. The program computes $f:\{0,1\}^n\to\{0,1\}$ if, for every input $a$, this computation ends at $h_{f(a)}$. Up to naming, a deterministic program with $k$ vertices besides $h_0$ and $h_1$ is a [deterministic branching program with Boolean exits](../../../complexity-classes/catalytic-space-and-tree-evaluation/space-efficient-circuit-and-tree-evaluation/branching-program.md) with $k$ query entries, started at a query entry, whose two exits play the roles of $h_0$ and $h_1$; its size here is $2k$, twice its number of query entries.
- **Nondeterministic programs.** In a *nondeterministic* branching program a vertex may have any number of outgoing edges, the edges leaving one vertex may test different variables, and unlabeled edges are allowed. A computation on an input $a$ follows edges consistent with $a$ from $s$; one that reaches a vertex with no consistent outgoing edge rejects. The program computes $f$ if, for every input $a$, $f(a)=1$ exactly when some path from $s$ to $h_1$ consists of edges consistent with $a$.
- **Parity programs.** A *parity* branching program has the same form as a nondeterministic one. It computes $f$ if, for every input $a$, $f(a)=1$ exactly when the number of paths from $s$ to $h_1$ that consist of edges consistent with $a$ is odd.

## Depends on

- [Branching Program](../../../complexity-classes/catalytic-space-and-tree-evaluation/space-efficient-circuit-and-tree-evaluation/branching-program.md)

## Proof depends on

None.

## Sources

- Mahdi Cheraghchi, Shuichi Hirahara, Dimitrios Myrisiotis, Yuichi Yoshida, "One-Tape Turing Machine and Branching Program Lower Bounds for MCSP", *38th International Symposium on Theoretical Aspects of Computer Science (STACS 2021)*, LIPIcs 187, paper 23, https://doi.org/10.4230/LIPIcs.STACS.2021.23 (Section 2.4: branching programs, their nondeterministic and parity forms, and size as the number of labeled edges).
