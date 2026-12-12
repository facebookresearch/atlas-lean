# The temporal logic EF over forests

EF is the temporal logic over forests whose only modality says that the subtree of some node satisfies a given property; because a tree is read through the forest hanging under its root, the same modality is strict over trees and non-strict over forests.

Fix a finite alphabet $A$ and write $H_A$ for the forests and $T_A$ for the trees over $A$ ([forest algebra](forest-algebra.md)). For a node $x$ of a forest, the *subtree* of $x$ is the tree rooted at $x$, and the *subforest* of $x$ is the forest made of the subtrees of the children of $x$; if the subtree of $x$ is $as$ with $a \in A$ and $s \in H_A$, then the subforest of $x$ is $s$, which is empty when $x$ is a leaf.

Formulas come in two sorts, *tree formulas* and *forest formulas*, defined by mutual recursion:

- $\mathsf{T}$ and $\mathsf{F}$ are forest formulas;
- every letter $a \in A$ is a tree formula;
- a finite Boolean combination of tree formulas is a tree formula, and a finite Boolean combination of forest formulas is a forest formula;
- every forest formula is a tree formula;
- if $\psi$ is a tree formula, then $\mathsf{EF}\,\psi$ is a forest formula.

Two satisfaction relations are defined by mutual recursion: *tree satisfaction* $t \models_t \varphi$, between a tree $t$ and a tree formula $\varphi$, and *forest satisfaction* $s \models_f \varphi$, between a forest $s$ and a forest formula $\varphi$.

- $s \models_f \mathsf{T}$ and $s \not\models_f \mathsf{F}$, for every forest $s$;
- for a tree $t$ and a letter $a \in A$, $t \models_t a$ if and only if the root of $t$ is labelled $a$;
- the Boolean connectives have their usual meaning in both relations;
- for a forest formula $\varphi$ and a tree $t$, written $t = as$ with the unique $a \in A$ and $s \in H_A$, $t \models_t \varphi$ if and only if $s \models_f \varphi$;
- for a tree formula $\psi$ and a forest $s$, $s \models_f \mathsf{EF}\,\psi$ if and only if the subtree of some node of $s$ tree satisfies $\psi$.

A forest formula $\psi$ defines the forest language $L_\psi = \{s \in H_A : s \models_f \psi\}$, and a forest language is *definable in EF* when it is $L_\psi$ for some forest formula $\psi$.

The two relations give the modality its two readings. A forest $s$ forest satisfies $\mathsf{EF}\,\psi$ as soon as some subtree of $s$ tree satisfies $\psi$, and when $s$ is a tree that subtree may be $s$ itself; a tree $t = as$ tree satisfies $\mathsf{EF}\,\psi$ if and only if some proper subtree of $t$ tree satisfies $\psi$, since $t$ is read through its subforest $s$. Tree satisfaction is thus the strict semantics of the modality and forest satisfaction the non-strict one.

The source introduces these formulas inside a general framework for temporal logics over forests. Its operator $\mathsf{E}^k L$ takes a finite *unambiguous* set $\Phi$ of tree formulas, an integer $k > 0$ and a regular language $L \subseteq \Phi^*$. An unambiguous set is built from a sequence $\psi_1, \dots, \psi_n$ of tree formulas by the syntactic operation that takes $\Phi$ to be the $n + 1$ formulas $\psi_i \wedge \bigwedge_{j \le i - 1} \neg \psi_j$, for $i = 1, \dots, n$, and $\bigwedge_{j \le n} \neg \psi_j$, so that every tree satisfies exactly one formula of $\Phi$. The operator holds in a forest when at least $k$ of its nodes have this property: reading each node on the path from a root down to it as the formula of $\Phi$ that the subtree of that node tree satisfies spells a word of $L$. EF is the fragment in which that operator occurs only in the special case $\Phi = \{\psi, \neg\psi\}$, $k = 1$ and $L = (\neg\psi)^*\psi$, written $\mathsf{EF}\,\psi$, whose semantics is the one above.

## Depends on

- [Forest algebra](forest-algebra.md)

## Proof depends on

None.

## Sources

- M. Bojańczyk, H. Straubing and I. Walukiewicz, "Wreath products of forest algebras, with applications to tree logics", *Logical Methods in Computer Science* 8(3:19), 2012, [doi:10.2168/LMCS-8(3:19)2012](https://doi.org/10.2168/LMCS-8%283%3A19%292012), published journal edition: Section 2 (forests and trees over $A$, and the subtree and the subforest of a node) and Section 3.2 (the syntax of tree and forest formulas, unambiguous sets, the operator $\mathsf{E}^k L$ and its semantics, the two satisfaction relations, the special case (3.1) written $\mathsf{EF}\,\psi$ and the fragment EF, the language $L_\psi$, and the strict reading over trees against the non-strict one over forests).
