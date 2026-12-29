# Ramification groups form a decreasing filtration by normal subgroups

Let $B$ be a discrete valuation ring with maximal ideal $\mathfrak{m}_B$, let a finite group $G$ act faithfully on $B$ by
ring automorphisms, and for every integer $i$ let $G_i$ be the
[ramification group](ramification-groups-of-a-finite-galois-extension.md) of $G$ at $\mathfrak{m}_B$. Then $G_j \subseteq G_i$
whenever $i \le j$, every $G_i$ is a normal subgroup of $G$, $G_{-1} = G$, $G_0$ is the inertia subgroup (the elements
$\sigma$ with $\sigma(b) - b \in \mathfrak{m}_B$ for all $b \in B$, that is, those acting trivially on the residue field
$B/\mathfrak{m}_B$), and there is an integer $N$ with $G_i = \{1\}$ for every $i \ge N$.

## Remarks

The source's claims beyond the statement above. Fontaine and Ouyang (§1.3.1, Proposition 1.59, p. 22) state the result
for $G = \operatorname{Gal}(L/K)$ acting on $\mathcal{O}_L$, where $L/K$ is a finite Galois extension of local fields
(Definition 1.16 and §1.3): $K$ and $L$ are complete for a discrete valuation, and their residue fields are perfect
and of positive characteristic $p$. They take the indices $i \ge -1$: there the $G_i$ decrease and are normal in $G$, with
$G_{-1} = G$, $G_0$ equal to the inertia subgroup, and $G_i$ trivial for every large enough $i$.

## Informally uses

- [Ramification groups through a generator of the ring of integers](ramification-groups-through-a-generator.md): the
  source's condition $v_L(s(x) - x) \ge i + 1$ for the generator $x$ (Lemma 1.58(3)), from which its Proposition 1.59
  defines $G_i$.
- [Monogenicity of extensions with separable residue field extension](../monogenic-extensions-of-discrete-valuation-rings/exists-adjoin-eq-top-of-separable-residu.md):
  for the generator $x$ of $\mathcal{O}_L$ as an $\mathcal{O}_K$-algebra, which the source fixes at the start of §1.3.1.

## Sources

- J.-M. Fontaine and Y. Ouyang, *Theory of p-adic Galois Representations*, book draft, the version read being the
  authors' copy with its preface dated 24 May 2022, <http://staff.ustc.edu.cn/~yiouyang/galoisrep.pdf>, also archived at
  <http://web.archive.org/web/20261014003209/http://staff.ustc.edu.cn/~yiouyang/galoisrep.pdf>: Definition 1.16 (local
  fields), §1.3 (the setting), §1.3.1, p. 22, Lemma 1.58, and Proposition 1.59 and its proof.
