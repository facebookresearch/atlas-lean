# Labeled-edge size of a branching program

A branching program on $n$ bits is a finite directed acyclic graph with a start vertex and two sinks, accepting and rejecting. A label $x_j=b$ makes an edge available on input $x$ exactly when bit $j$ equals $b$. In a deterministic program each query vertex has two outgoing edges, one for each value of the same bit. The unique path from the start determines the output.

In a nondeterministic program a vertex may have any number of outgoing edges; their labels need not test the same bit, and unlabeled edges are always available. A path that gets stuck rejects. The program accepts if at least one available path reaches the accepting sink. In a parity program the graph is of the same kind, but it accepts if the number of available paths from the start to the accepting sink is odd.

In all three models, the **size** is the number of labeled edges in the graph. Unlabeled edges do not contribute.

## Depends on

- [Deterministic acyclic branching programs](../../../complexity-classes/catalytic-space-and-tree-evaluation/space-efficient-circuit-and-tree-evaluation/branching-program.md)

## Proof depends on

None.

## Sources

- Mahdi Cheraghchi, Shuichi Hirahara, Dimitrios Myrisiotis and Yuichi Yoshida, [“One-Tape Turing Machine and Branching Program Lower Bounds for MCSP”](https://doi.org/10.4230/LIPIcs.STACS.2021.23), STACS 2021, §2.4, pp. 23:9–10.
