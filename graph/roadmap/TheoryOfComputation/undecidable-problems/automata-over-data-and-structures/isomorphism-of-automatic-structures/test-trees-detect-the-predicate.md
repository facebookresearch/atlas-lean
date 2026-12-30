# The test trees detect the predicate

For predicates related level by level as in the monotone normal form, with the lowest one given by two polynomials, a test tree is isomorphic to the comparison tree $U^i_\omega$ exactly when its predicate holds, and to some $U^i_m$ with $m$ finite exactly when it fails.

**Theorem.** Let $n \ge 2$, let $\ell > 2n - 3$ be an integer, let $p_1, p_2 \in \mathbb N[x_1, \dots, x_\ell]$ be nonzero, let $T^i_{\bar c}$ and $U^i_\kappa$ be the [test trees](test-trees-for-automatic-tree-isomorphism.md) built from $n$, $\ell$, $p_1$ and $p_2$, and write $\mathbb N_+ = \{1, 2, 3, \dots\}$ and $d_i = 2n - 2i + 1$. Let $P_i \subseteq \mathbb N_+^{d_i}$, for $2 \le i \le n$, be predicates such that:

1. for every $\bar c \in \mathbb N_+^{d_2}$, $P_2(\bar c)$ holds if and only if $p_1(\bar c, \bar x) \ne p_2(\bar c, \bar x)$ for every $\bar x \in \mathbb N_+^{\ell - d_2}$;
2. for every $i$ with $2 \le i \lt n$ and every $\bar c \in \mathbb N_+^{d_{i+1}}$, $P_{i+1}(\bar c)$ holds if and only if for every $x \in \mathbb N_+$ there is $y \in \mathbb N_+$ with $P_i(\bar c, x, y)$;
3. for every $i$ with $2 \le i \lt n$, every $\bar c \in \mathbb N_+^{d_{i+1}}$ and every $x \in \mathbb N_+$, if $P_i(\bar c, x, y)$ fails for every $y \in \mathbb N_+$, then $P_i(\bar c, x', y)$ fails for every $x' \ge x$ and every $y \in \mathbb N_+$.

Then for every $i$ with $2 \le i \le n$:

- for every $\bar c \in \mathbb N_+^{d_i}$, $P_i(\bar c)$ holds if and only if $T^i_{\bar c} \cong U^i_\omega$;
- for every $\bar c \in \mathbb N_+^{d_i}$, $P_i(\bar c)$ fails if and only if $T^i_{\bar c} \cong U^i_m$ for some $m \in \mathbb N_+$;
- no leaf of any tree $T^i_{\bar c}$ or $U^i_\kappa$, $\kappa \in \mathbb N_+ \cup \{\omega\}$, is a child of its root, and each of these trees has height at most $i$.

In particular $P_n(c)$ holds if and only if $T^n_c \cong U^n_\omega$, for every $c \in \mathbb N_+$.

## Depends on

- [Test trees for the isomorphism of automatic trees](test-trees-for-automatic-tree-isomorphism.md)

## Proof depends on

None.

## Sources

- D. Kuske, J. Liu and M. Lohrey, "The Isomorphism Problem on Classes of Automatic Structures", in *Proceedings of the 25th Annual IEEE Symposium on Logic in Computer Science (LICS 2010)*, IEEE Computer Society, 2010, pp. 160–169, doi:[10.1109/LICS.2010.10](https://doi.org/10.1109/LICS.2010.10); read as arXiv:1001.2086v1, whose numbering is used here: Section 4, p. 8 (the properties (P1) to (P3) of the trees, and the relation $\sim$ between forests with the same trees up to isomorphism), Section 4.1.1, pp. 8–9 (the polynomials for the $\Pi^0_1$ predicate $P_2$, Lemmas 9 and 10 with their proofs, and the remark that all maximal paths have length $2$), Section 4.1.2, pp. 9–11 (equations (6) and (7), the heights of the trees, Lemma 11 using property (i) of Lemma 8, Lemma 12 using property (ii), Lemma 13 and Proposition 14), and Section 3, p. 5 (the injectivity of the polynomial $C$ of equation (1)).
