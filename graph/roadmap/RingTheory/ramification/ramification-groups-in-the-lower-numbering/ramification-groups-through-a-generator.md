# Ramification groups through a generator of the ring of integers

Let $B$ be a discrete valuation ring with maximal ideal $\mathfrak{m}_B$ and normalized additive valuation $v_B$, let a
group $G$ act on $B$ by ring automorphisms fixing the image of a commutative ring $A$, and let $x \in B$ generate $B$ as
an $A$-algebra. Then for every integer $i$ and $\sigma \in G$, $\sigma$ lies in the ramification group $G_i$ of $G$ at
$\mathfrak{m}_B$, as on
[Ramification groups of a finite Galois extension of local fields](../ramification-groups-in-the-lower-numbering/ramification-groups-of-a-finite-galois-extension.md),
if and only if

$$v_B(\sigma(x) - x) \ge \max(i + 1, 0),$$

that is, $v_B(\sigma(x) - x) \ge i + 1$ for $i \ge -1$.

For a finite Galois extension $L/K$ of complete discretely valued fields whose residue fields are perfect of
characteristic $p > 0$, with $B = \mathcal{O}_L$, $A = \mathcal{O}_K$ and $x$ a generator of $\mathcal{O}_L$ as an
$\mathcal{O}_K$-algebra, this is Fontaine–Ouyang's Lemma 1.58: for $s \in \operatorname{Gal}(L/K)$ and $i \ge -1$,
$s \in G_i$ if and only if $v_L(s(x) - x) \ge i + 1$. The same test for any ideal $P$ of $B$,
$\sigma \in G_i$ at $P$ if and only if $\sigma(x) - x \in P^{\max(i+1, 0)}$, is
`Ideal.mem_ramificationGroup_iff_of_adjoin_eq_top`, and the equivalence of $\sigma \in G_i$ with $\sigma$ acting
trivially on $B/P^{i+1}$, condition (1) of the lemma, is `Ideal.mem_ramificationGroup_iff_mk_eq`.

## Sources

- J.-M. Fontaine and Y. Ouyang, *Theory of p-adic Galois Representations*, book draft (PDF of 2022-05-26),
  archived at <http://web.archive.org/web/20261014003209/http://staff.ustc.edu.cn/~yiouyang/galoisrep.pdf>:
  §1.3.1, p. 22, Lemma 1.58 ("This is a trivial exercise").
