# Language composition and the temporal logic with a language base

Composing forest languages relabels every node by the block of a partition that its subforest falls into; closing a class of forest languages under this operation and under Boolean combinations gives the temporal logic that the class generates.

Fix a finite alphabet $A$ and let $L_1, \dots, L_k$ be a partition of the set $H_A$ of forests over $A$ ([forest algebra](forest-algebra.md)). The *subforest* of a node of a forest is the forest made of the subtrees of its children, empty when the node is a leaf. Let $B = \{b_1, \dots, b_k\}$ be an alphabet with one letter $b_i$ for each block $L_i$. The relabelling

$$t \in H_A \ \longmapsto \ t[L_1, \dots, L_k] \in H_{A \times B}$$

keeps the nodes of the forest $t$ and gives a node that had label $a$ in $t$ the label $(a, b_i)$, where $L_i$ is the unique block containing the subforest of that node in $t$. For a forest language $L \subseteq H_{A \times B}$, the *composition*

$$L[L_1, \dots, L_k] = \{t \in H_A : t[L_1, \dots, L_k] \in L\}$$

is a forest language over $A$.

A forest language is given by its forests together with its alphabet, so that the set of all forests over $\{a\}$ and the set of forests over $\{a, b\}$ in which $b$ does not occur count as different languages. A *language class* $\mathcal{L}$ accordingly assigns to each finite alphabet a class of forest languages over that alphabet. The *temporal logic with language base* $\mathcal{L}$ is the smallest language class $\mathrm{TL}[\mathcal{L}]$ that contains $\mathcal{L}$ and is closed under Boolean combinations and under language composition: whenever $L_1, \dots, L_k$ belong to $\mathrm{TL}[\mathcal{L}]$ and partition $H_A$, and $L \subseteq H_{A \times B}$ belongs to $\mathrm{TL}[\mathcal{L}]$, the language $L[L_1, \dots, L_k]$ over $A$ belongs to $\mathrm{TL}[\mathcal{L}]$. A class $\mathcal{L}$ is a *language base* of the language class $\mathrm{TL}[\mathcal{L}]$, which may have several.

## Depends on

- [Forest algebra](forest-algebra.md)

## Proof depends on

None.

## Sources

- M. Bojańczyk, H. Straubing and I. Walukiewicz, "Wreath products of forest algebras, with applications to tree logics", *Logical Methods in Computer Science* 8(3:19), 2012, [doi:10.2168/LMCS-8(3:19)2012](https://doi.org/10.2168/LMCS-8%283%3A19%292012), published journal edition: Section 2 (the subforest of a node), Section 3.3 (the relabelling $t[L_1, \dots, L_k]$ and the composition $L[L_1, \dots, L_k]$, a forest language as forests together with an alphabet, a language class, the closure $\mathrm{TL}[\mathcal{L}]$ under Boolean combinations and language composition, and the term language base), and Section 5 (a language class may have several bases).
