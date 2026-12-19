# Positive monadic intuitionistic formulas embed into formulas with one monadic letter

A first-order formula is *positive* if it is built from atomic formulas and $\top$ with $\wedge$, $\vee$, $\to$, $\exists$ and $\forall$, so that $\bot$ does not occur in it. Fix a monadic predicate letter $P$ and a variable $x$, and define the following positive formulas, each with at most $x$ free:

$$D_1 = \exists x\, P(x), \qquad D_2(x) = \exists x\, P(x) \to P(x), \qquad D_3(x) = P(x) \to \forall x\, P(x),$$

$$A^0_1 = D_2 \to D_1 \vee D_3, \quad A^0_2 = D_3 \to D_1 \vee D_2, \quad B^0_1 = D_1 \to D_2 \vee D_3, \quad B^0_2 = A^0_1 \wedge A^0_2 \wedge B^0_1 \to D_1 \vee D_2 \vee D_3,$$

$$A^1_1 = A^0_1 \wedge A^0_2 \to B^0_1 \vee B^0_2, \quad A^1_2 = A^0_1 \wedge B^0_1 \to A^0_2 \vee B^0_2, \quad A^1_3 = A^0_1 \wedge B^0_2 \to A^0_2 \vee B^0_1,$$

$$B^1_1 = A^0_2 \wedge B^0_1 \to A^0_1 \vee B^0_2, \quad B^1_2 = A^0_2 \wedge B^0_2 \to A^0_1 \vee B^0_1, \quad B^1_3 = B^0_1 \wedge B^0_2 \to A^0_1 \vee A^0_2,$$

where every $D_2$, $D_3$, $A^k_m$ and $B^k_m$ is applied to $x$. Let $s_1 = 3$ and $s_{k+1} = (s_k - 1)^2$. For $k \ge 1$, if $(i, j)$ is the $m$th pair of $\{2, \ldots, s_k\}^2$ in lexicographic order, let

$$A^{k+1}_m(x) = A^k_1(x) \to B^k_1(x) \vee A^k_i(x) \vee B^k_j(x), \qquad B^{k+1}_m(x) = B^k_1(x) \to A^k_1(x) \vee A^k_i(x) \vee B^k_j(x).$$

Let $\varphi$ be a positive formula whose predicate letters are monadic letters $P_1, \ldots, P_n$ with $n \ge 2$, let $\alpha_i(x) = A^{n+1}_i(x) \vee B^{n+1}_i(x)$ for $i \in \{1, \ldots, n\}$, and let $\varphi^*$ be the result of substituting $\alpha_i(x)$ for each $P_i(x)$ in $\varphi$. Then $\varphi \in$ [$\mathbf{QInt}$](quantified-intuitionistic-logic-qint.md) if and only if $\varphi^* \in \mathbf{QInt}$.

## Depends on

- [Quantified intuitionistic logic $\mathbf{QInt}$](quantified-intuitionistic-logic-qint.md)

## Proof depends on

None.

## Expansion

- Define the frame $F = (W, R)$ whose worlds are $d_1, d_2, d_2', d_3$, $a^0_1, a^0_2, b^0_1, b^0_2$, and $a^k_l, b^k_l$ for $k \ge 1$ and $l \in \{1, \ldots, s_k\}$, and whose relation $R$ is the reflexive transitive closure of the following: $a^0_1$ sees $d_1$ and $d_3$; $a^0_2$ sees $d_1$, $d_2$ and $d_2'$; $b^0_1$ sees $d_2$, $d_2'$ and $d_3$; $b^0_2$ sees $d_1$, $d_2$, $d_2'$ and $d_3$; $a^1_1$ sees $b^0_1, b^0_2$; $a^1_2$ sees $a^0_2, b^0_2$; $a^1_3$ sees $a^0_2, b^0_1$; $b^1_1$ sees $a^0_1, b^0_2$; $b^1_2$ sees $a^0_1, b^0_1$; $b^1_3$ sees $a^0_1, a^0_2$; and for $k \ge 1$, if $(i, j)$ is the $m$th pair of $\{2, \ldots, s_k\}^2$ in lexicographic order, $a^{k+1}_m$ sees $b^k_1, a^k_i, b^k_j$ and $b^{k+1}_m$ sees $a^k_1, a^k_i, b^k_j$ (Rybakov and Shkatov, 2019, Section 3.2 and Figure 1).
- Define a [Kripke model](../kripke-models-for-iqc.md) $N_a = (W, R, D, I)$ over $F$ with constant domain $\mathcal A$, where $a \in \mathcal A$ and $\mathcal A$ has at least three elements, to be $a$-suitable if for some $a' \in \mathcal A \setminus \{a\}$ we have $I(d_2, P) = \mathcal A \setminus \{a\}$, $I(d_2', P) = \{a'\}$, $I(d_3, P) = \{a, a'\}$, $I(b^0_1, P) = \{a'\}$ and $I(w, P) = \emptyset$ for every other world $w$ (Rybakov and Shkatov, 2019, Section 3.2).
- Prove that in an $a$-suitable model, $A^k_m(a)$ fails at a world $w$ exactly when $w$ sees $a^k_m$, and $B^k_m(a)$ fails at $w$ exactly when $w$ sees $b^k_m$ (stated without proof in Rybakov and Shkatov, 2019, Lemma 3.5).
- Define, for a Kripke model $M_\varphi = (W_\varphi, R_\varphi, D_\varphi, I_\varphi)$ whose domains have at least three elements, the model $M^* = (W^*, R^*, D^*, I^*)$: $W^* = W_\varphi \cup \bigcup_{w \in W_\varphi} \{w\} \times D_\varphi(w) \times W$; $R^*$ is the reflexive transitive closure of the least relation containing $R_\varphi$, the pairs $((w, a, u), (w, a, v))$ with $u R v$, and, for $w \in W_\varphi$ and $a \in D_\varphi(w)$, the pairs $(w, (w, a, a^{n+1}_{n+1}))$ and $(w, (w, a, b^{n+1}_{n+1}))$ and, for each $i$ with $M_\varphi, w \not\models P_i[a]$, the pairs $(w, (w, a, a^{n+1}_i))$ and $(w, (w, a, b^{n+1}_i))$; $D^*(u) = D_\varphi(u)$ for $u \in W_\varphi$ and $D^*((w, a, v)) = D_\varphi(w)$; and, for a fixed $a' \in D_\varphi(w) \setminus \{a\}$, $I^*((w, a, d_2), P) = D_\varphi(w) \setminus \{a\}$, $I^*((w, a, d_2'), P) = \{a'\}$, $I^*((w, a, d_3), P) = \{a, a'\}$, $I^*((w, a, b^0_1), P) = \{a'\}$, and $I^*(u, P) = \emptyset$ for every other world $u$ (Rybakov and Shkatov, 2019, proof of Lemma 3.6).
- Prove that in $M^*$, every world $w \in W_\varphi$ refutes both $A^n_1(a)$ and $B^n_1(a)$ for every $a \in D_\varphi(w)$ (stated without proof in Rybakov and Shkatov, 2019, proof of Lemma 3.6, Sublemma 2).
- Prove that in an $a$-suitable model with constant domain, $A^k_m(b)$ and $B^k_m(b)$ hold at every world for every $b \ne a$, $k \ge 2$ and $m$ (stated without proof in Rybakov and Shkatov, 2019, proof of Lemma 3.6, Sublemma 3).
- Prove that $\mathbf{QInt}$ is closed under substitution of formulas for predicate letters (stated without proof in Rybakov and Shkatov, 2019, proof of Lemma 3.6).

## Sources

- M. Rybakov and D. Shkatov, "Undecidability of first-order modal and intuitionistic logics with two variables and one monadic predicate letter", *Studia Logica* 107(4):695–717, 2019, doi:10.1007/s11225-018-9815-7; read as arXiv:1706.05060v5, <https://arxiv.org/abs/1706.05060v5>: Section 3.2, Lemmas 3.5 and 3.6.
