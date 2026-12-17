# Ramification groups of a finite Galois extension of local fields

Let a group $G$ act on a commutative ring $B$ by ring automorphisms, and let $P$ be an ideal of $B$. For an integer
$i$, the **$i$-th (lower) ramification group** of $G$ at $P$ is the subgroup

$$G_i = \{ \sigma \in G : \sigma(b) - b \in P^{\max(i + 1,\, 0)} \text{ for all } b \in B \},$$

Mathlib's inertia subgroup `Ideal.inertia G (P ^ (i + 1).toNat)` of the ideal $P^{\max(i+1, 0)}$; every $i \le -1$ gives
the whole group.

For a finite Galois extension $L/K$ of complete discretely valued fields whose residue fields are perfect of
characteristic $p > 0$, with $G = \operatorname{Gal}(L/K)$ acting on $B = \mathcal{O}_L$ and $P = \mathfrak{m}_L$, and
for $i \ge -1$, this is the group

$$G_i = \{ s \in G : v_L(s(a) - a) \ge i + 1 \text{ for all } a \in \mathcal{O}_L \}$$

of Fontaine–Ouyang, $v_L$ being the normalized valuation of $L$: in a discrete valuation ring, $y \in \mathfrak{m}^n$
if and only if $v(y) \ge n$ (`IsDiscreteValuationRing.mem_maximalIdeal_pow_iff_le_addVal`). Following them, $G_0$ is
called the **inertia subgroup** $I(L/K)$, with fixed field $L_0 = (L/K)^{\mathrm{ur}}$, and $G_1$ the **wild inertia
subgroup** $P(L/K)$, with fixed field $L_1 = (L/K)^{\mathrm{tame}}$. The equality $G_{-1} = G$ and the equality of
$G_0$ with `Ideal.inertia G P` are `Ideal.ramificationGroup_neg_one` and `Ideal.ramificationGroup_zero`;
`Ideal.mem_ramificationGroup` says that $\sigma \in G_i$ exactly when $\sigma(b) - b \in P^{\max(i+1, 0)}$ for every
$b \in B$, and `Ideal.mem_ramificationGroup_iff_mk_eq` that $\sigma \in G_i$ exactly when $\sigma$ acts trivially on
the quotient ring $B/P^{\max(i+1, 0)}$.

## Sources

- J.-M. Fontaine and Y. Ouyang, *Theory of p-adic Galois Representations*, book draft (PDF of 2022-05-26),
  archived at <http://web.archive.org/web/20261014003209/http://staff.ustc.edu.cn/~yiouyang/galoisrep.pdf>:
  §1.3, p. 21 (the setting: $K$ a local field with perfect residue field of characteristic $p$, and the notation
  $v_L$, $\mathcal{O}_L$, $\mathfrak{m}_L$); §1.3.1, p. 22, Lemma 1.58 (conditions (1) and (2)), Proposition 1.59
  and Definition 1.60 with the conventions $I(L/K)$, $L_0$, $P(L/K)$ and $L_1$ that follow it.
