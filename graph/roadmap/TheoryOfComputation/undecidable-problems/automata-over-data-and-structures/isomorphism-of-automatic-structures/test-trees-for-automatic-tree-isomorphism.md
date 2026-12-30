# Test trees for the isomorphism of automatic trees

The test trees are countable trees of bounded height, built level by level from two polynomials; whether a test tree is isomorphic to one of the comparison trees $U^i_\kappa$ encodes the truth of an arithmetical predicate.

**Definition.** A *tree* is a partial order $(V; \le)$ with a least element, its root, in which the set $\{y : y \le x\}$ of ancestors of every node $x$ is a finite chain; the *height* of a tree is the supremum, over its nodes $x$, of the number of nodes $y$ with $y \lt x$. Trees are taken up to isomorphism. A *forest* is a disjoint union of trees, and for a family of trees, $\biguplus$ of the family is the forest made of one copy of each member. For a forest $H$, $H^\omega$ is the disjoint union of countably infinitely many copies of $H$, and $r \circ H$ is the tree obtained from $H$ by adding a new node $r$ below all its nodes, as the root. Write $\mathbb N_+ = \{1, 2, 3, \dots\}$. For a tree $T$ and $x \in \mathbb N_+$, $T^{+x}$ is the tree obtained from $T$ by adding $x$ new leaves as children of its root. Let $C(y, z) = (y + z)^2 + 3y + z$, and for $y, z \in \mathbb N_+$ let $T[y, z]$ be the tree of height $1$ with exactly $C(y, z)$ leaves.

Fix $n \ge 2$, an integer $\ell > 2n - 3$ and nonzero polynomials $p_1, p_2 \in \mathbb N[x_1, \dots, x_\ell]$, and write $d_i = 2n - 2i + 1$ for $2 \le i \le n$. Order $\mathbb N_+ \cup \{\omega\}$ by $1 \lt 2 \lt 3 \lt \cdots \lt \omega$. By induction on $i$, define for $2 \le i \le n$ the *test trees* $T^i_{\bar c}$, for $\bar c \in \mathbb N_+^{d_i}$, and the trees $U^i_\kappa$, for $\kappa \in \mathbb N_+ \cup \{\omega\}$:

- Level $2$: for $\bar c \in \mathbb N_+^{d_2}$ and $\kappa \in \mathbb N_+ \cup \{\omega\}$ let

    $$
    \begin{aligned}
    H^2 &= \biguplus \{T[y, z] : y, z \in \mathbb N_+,\ y \ne z\},\\
    H^2_{\bar c} &= H^2 \uplus \biguplus \{T[p_1(\bar c, \bar x) + x_{\ell+1},\ p_2(\bar c, \bar x) + x_{\ell+1}] : \bar x \in \mathbb N_+^{\ell - d_2},\ x_{\ell+1} \in \mathbb N_+\},\\
    J^2_\kappa &= H^2 \uplus \biguplus \{T[x, x] : x \in \mathbb N_+,\ x > \kappa\},
    \end{aligned}
    $$

    and $T^2_{\bar c} = r \circ (H^2_{\bar c})^\omega$ and $U^2_\kappa = r \circ (J^2_\kappa)^\omega$.
- Level $i + 1$, for $2 \le i \lt n$: for $\bar c \in \mathbb N_+^{d_{i+1}}$, $x, y \in \mathbb N_+$ and $\kappa \in \mathbb N_+ \cup \{\omega\}$, let $T'_{\bar c x y} = (T^i_{\bar c x y})^{+x}$, where $\bar c x y \in \mathbb N_+^{d_i}$ is the tuple $\bar c$ followed by $x$ and $y$, and let $U'_{\kappa, x} = (U^i_\kappa)^{+x}$. Let

    $$
    \begin{aligned}
    H^{i+1} &= \biguplus \{U'_{m, x} : m, x \in \mathbb N_+\},\\
    H^{i+1}_{\bar c} &= H^{i+1} \uplus \biguplus \{T'_{\bar c x y} : x, y \in \mathbb N_+\},\\
    J^{i+1}_\kappa &= H^{i+1} \uplus \biguplus \{U'_{\omega, x} : x \in \mathbb N_+,\ x \lt \kappa\},
    \end{aligned}
    $$

    and $T^{i+1}_{\bar c} = r \circ (H^{i+1}_{\bar c})^\omega$ and $U^{i+1}_\kappa = r \circ (J^{i+1}_\kappa)^\omega$.

## Depends on

- [Partially ordered set](../../../../Order/ordered-sets/preorders-partial-orders-and-bounds/partial-order.md)

## Proof depends on

None.

## Sources

- D. Kuske, J. Liu and M. Lohrey, "The Isomorphism Problem on Classes of Automatic Structures", in *Proceedings of the 25th Annual IEEE Symposium on Logic in Computer Science (LICS 2010)*, IEEE Computer Society, 2010, pp. 160–169, doi:[10.1109/LICS.2010.10](https://doi.org/10.1109/LICS.2010.10); read as arXiv:1001.2086v1, whose numbering is used here: Section 4, p. 6 (trees, levels and height), Section 4.1, p. 8 (forests, $H^\omega$, $r \circ H$, the trees $T[m, n]$ and the forests $H^2$, $H^2_c$ and $J^2_\kappa$ of Section 4.1.1, with the function $C$ of equation (1) in Section 3, p. 5), p. 9 (the trees $T^2_c$ and $U^2_\kappa$, equation (5)) and p. 10 (Section 4.1.2: the trees $T'_{cxy}$ and $U'_{\kappa,x}$, the forests $H^{i+1}$, $H^{i+1}_c$ and $J^{i+1}_\kappa$, and equation (8)), where the trees for level $i$ are those for the predicate $P_i$ of Lemma 8 and the polynomials are those of Section 4.1.1.
