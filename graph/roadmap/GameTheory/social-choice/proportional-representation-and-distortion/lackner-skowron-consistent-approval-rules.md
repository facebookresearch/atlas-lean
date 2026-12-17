# Lackner–Skowron: characterization of consistent approval-based multiwinner rules

An approval-based committee ranking rule is a counting rule, ranking committees by a sum of per-voter scores $f(x, y)$, exactly when it is symmetric, consistent, weakly efficient and continuous; on party-list profiles D'Hondt proportionality, disjoint equality and disjoint diversity then single out PAV, AV and Chamberlin–Courant.

**Theorem (Lackner and Skowron, 2021).** Fix a finite candidate set $C$ with $|C| = m$ and a committee size $k$ with $1 \le k < m$; committees are the $k$-subsets of $C$. An approval profile over a finite set $V$ of voters assigns to each $v \in V$ a ballot $A(v) \subseteq C$. An *ABC ranking rule* $F$ maps every approval profile $A$ to a weak order $\succeq_{F(A)}$ on committees; winning committees are its maximal elements. A *counting function* is $f : \{0, \dots, k\} \times \{0, \dots, m\} \to \mathbb R$ with $f(x, y) \ge f(x', y)$ whenever $x \ge x'$, and $f$ *implements* $F$ if for all $A$ and committees $W_1, W_2$, $\mathrm{sc}_f(W_1, A) > \mathrm{sc}_f(W_2, A)$ holds if and only if $W_1 \succ_{F(A)} W_2$, where $\mathrm{sc}_f(W, A) = \sum_{v \in V} f(|A(v) \cap W|, |A(v)|)$. The axioms are:

- *symmetry*: anonymity (renaming voters does not change $F(A)$) and neutrality ($W_1 \succeq_{F(A)} W_2$ if and only if $\sigma(W_1) \succeq_{F(\sigma A)} \sigma(W_2)$ for every permutation $\sigma$ of $C$);
- *consistency*: for profiles $A, A'$ on disjoint voter sets, if $W_1 \succ_{F(A)} W_2$ and $W_1 \succeq_{F(A')} W_2$ then $W_1 \succ_{F(A + A')} W_2$, and if $W_1 \succeq_{F(A)} W_2$ and $W_1 \succeq_{F(A')} W_2$ then $W_1 \succeq_{F(A + A')} W_2$;
- *weak efficiency*: if no voter approves any candidate of $W_2 \setminus W_1$, then $W_1 \succeq_{F(A)} W_2$;
- *continuity*: if $W_1 \succ_{F(A')} W_2$, then $W_1 \succ_{F(A + nA')} W_2$ for some positive integer $n$, where $nA'$ is $n$ disjoint copies of $A'$.

Then an ABC ranking rule is implemented by some counting function if and only if it is symmetric, consistent, weakly efficient and continuous. Moreover, call $A$ a *party-list profile* if voters and candidates split into parties $N_1, \dots, N_p$ and $C_1, \dots, C_p$ with every voter of $N_i$ approving exactly $C_i$. Among ABC counting rules:

1. Proportional approval voting, $f(x, y) = \sum_{j=1}^{x} 1/j$, is the only one whose winning committees on every party-list profile are exactly the *D'Hondt proportional* committees: for all $i, j$, either $C_j \subseteq W$, or $W \cap C_i = \emptyset$, or $|N_i| / |W \cap C_i| \ge |N_j| / (|W \cap C_j| + 1)$.
2. Multi-winner approval voting, $f(x, y) = x$, is the only one satisfying *disjoint equality*: on every profile in which each candidate is approved at most once and at least $k$ candidates are approved, the winning committees are exactly the committees of approved candidates.
3. Approval Chamberlin–Courant, $f(x, y) = \min(x, 1)$, is the only non-trivial one satisfying *disjoint diversity*: on every party-list profile with $|N_1| \ge \dots \ge |N_p|$, some winning committee meets each of $C_1, \dots, C_{\min(p, k)}$.

Combining with the first characterization, PAV is the only ABC ranking rule satisfying symmetry, consistency, continuity and D'Hondt proportionality (weak efficiency then follows), and AV the only one satisfying symmetry, consistency, weak efficiency, continuity and disjoint equality.

## Expansion

The axioms are stated for rankings of all committees, not for winner sets alone; corresponding results for ABC choice rules need separately formulated axioms and are treated in the source's appendix. The source's proof that the four axioms force a counting function is its main technical part: for each $\ell$ it obtains a counting function implementing the rule on profiles in which every voter approves exactly $\ell$ candidates, and then combines these functions into a single counting function for all profiles. Two counting functions implement the same rule if they agree, up to a positive factor and an additive term depending only on $y$, on the relevant domain $\{(x, y) : x \le y,\ k - x \le m - y\}$. Thiele methods are exactly the counting rules whose counting function does not depend on $y$; the characterization of Thiele methods by an independence of irrelevant alternatives axiom is a separate result of the same authors and is not proved here.

Key unstated prerequisites needed before this node is ready for formalization:

- Approval profiles with disjoint unions and copies of profiles, weak orders on committees, and the four axioms as stated for ABC ranking rules.
- Counting functions, their score, the relevant domain and the affine-equivalence criterion.
- The construction of counting functions on profiles where every ballot has the same size, and the argument combining them.
- Party-list profiles, D'Hondt proportional committees, disjoint equality and disjoint diversity.

## Depends on

- [Thiele methods for approval committee elections](extended-and-proportional-justified-representation/thiele-methods.md)

## Proof depends on

- [Thiele methods for approval committee elections](extended-and-proportional-justified-representation/thiele-methods.md)

## Sources

- Martin Lackner and Piotr Skowron, "Consistent approval-based multi-winner rules", Journal of Economic Theory 192 (2021), Article 105173, [https://doi.org/10.1016/j.jet.2020.105173](https://doi.org/10.1016/j.jet.2020.105173) (main results; numbered locators on the next bullet).
- Martin Lackner and Piotr Skowron, "Consistent approval-based multi-winner rules", arXiv version, [https://arxiv.org/abs/1704.02453v6](https://arxiv.org/abs/1704.02453v6) (ABC ranking rules in Section 2; counting functions and Proposition 1 in Section 3.1; the axioms in Section 3.2; Theorem 1 in Section 3.3 with proof in Appendix A; Definitions 1–2 and Theorems 2–4 in Section 4).
