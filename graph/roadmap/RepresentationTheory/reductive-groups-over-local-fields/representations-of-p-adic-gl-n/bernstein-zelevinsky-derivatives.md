# Mirabolic restriction and Bernstein–Zelevinsky derivatives

This node is still to be broken down. It covers the analysis of smooth representations of
$G_n = \mathrm{GL}_n(F)$, over a non-archimedean local field $F$, through their restriction to the
mirabolic subgroup $P_n$ of matrices with last row $(0, \dots, 0, 1)$, which the proofs of
[Zelevinsky's classification](zelevinsky-classification.md), of the uniqueness of
[Whittaker models](whittaker-models-for-gl-n.md) and of Bernstein's irreducibility theorem for
[unitary representations](tempered-and-unitary-representations-of-gl-n.md) use.

- The functors $I_{U,\theta}$, $i_{U,\theta}$ and $r_{U,\theta}$ attached to closed subgroups $M$ and
  $U$ of an $\ell$-group such that $M$ normalizes $U$, $M \cap U = \{e\}$ and $MU$ is closed, and to
  a character $\theta$ of $U$ normalized by $M$: the exactness of $I_{U,\theta}$ and $i_{U,\theta}$,
  the exactness of $r_{U,\theta}$ when $U$ is a limit of compact subgroups (every compact subset of
  $U$ lies in a compact subgroup), and Frobenius reciprocity, $r_{U,\theta}$ being left adjoint to
  $I_{U,\theta}$.
- The functors $\Psi^\pm$ and $\Phi^\pm$ between representations of $P_n$, of $G_{n-1}$ and of
  $P_{n-1}$, their exactness and adjunctions, and the resulting filtration of a representation of
  $P_n$.
- The derivatives $\pi^{(k)}$ of a representation $\pi$ of $G_n$ or $P_n$, the level (the largest
  $k$ with $\pi^{(k)} \ne 0$) and the highest derivative; the theorem of Gelfand and Kazhdan on the
  derivatives of quasicuspidal representations; the Leibniz rule for the derivatives of a product;
  the derivatives of the representations $\langle \Delta \rangle$; the irreducibility of the
  highest derivative of an irreducible representation; Kirillov models.
- The Gelfand–Kazhdan method of invariant distributions, behind the uniqueness of Whittaker models
  and the description of contragredients by $g \mapsto {}^t g^{-1}$, and Bernstein's
  $P$-invariant distributions.

## Expansion

- Prove that the [functors](../../../CategoryTheory/categories-and-functors/functor.md) $\Psi^-$, $\Psi^+$, $\Phi^-$ and $\Phi^+$ are exact (Bernstein and Zelevinsky, 1977, §3.2, Proposition 3.2 (a)).
- Prove that $\Psi^-$ is left [adjoint](../../../CategoryTheory/adjunctions-and-kan-extensions/adjunction.md) to $\Psi^+$ (Bernstein and Zelevinsky, 1977, §3.2, Proposition 3.2 (b)).
- Prove that $\Phi^+$ is left adjoint to $\Phi^-$ (Bernstein and Zelevinsky, 1977, §3.2, Proposition 3.2 (b)).
- Prove that every $\tau$ in $\mathrm{Alg}\, P_n$ has a natural filtration $0 \subseteq \tau_n \subseteq \dots \subseteq \tau_1 = \tau$ with $\tau_k = (\Phi^+)^{k-1}(\Phi^-)^{k-1}(\tau)$ and $\tau_k / \tau_{k+1} \cong (\Phi^+)^{k-1} \Psi^+(\tau^{(k)})$ for $1 \le k \le n$, where $\tau_{n+1} = 0$ (Bernstein and Zelevinsky, 1977, §3.5).
- Prove that if $\pi$ in $\mathrm{Alg}\, G_n$ is quasicuspidal, then $\pi^{(k)} = 0$ for $0 < k < n$ (used without proof in Bernstein and Zelevinsky, 1977, §4.4, Theorem 4.4, citing Bernstein and Zelevinsky, 1976, Chapter III).
- Prove that if $\pi$ in $\mathrm{Alg}\, G_n$ is cuspidal and irreducible, then $\pi^{(n)}$ is one-dimensional (used without proof in Bernstein and Zelevinsky, 1977, §4.4, Theorem 4.4, citing Bernstein and Zelevinsky, 1976, Chapter III).
- Define, for $\rho$ in $\mathrm{Alg}\, G_n$ and $\sigma$ in $\mathrm{Alg}\, G_m$, the product $\rho \times \sigma$ in $\mathrm{Alg}\, G_{n+m}$ as the normalized parabolic induction $i_{U,1}(\rho \otimes \sigma)$, where $M = G_n \times G_m$ is the [subgroup](../../../GroupTheory/group-basics/subgroup.md) of block-diagonal matrices and $U$ is the subgroup of matrices that differ from the identity only in the upper right $n \times m$ block (Bernstein and Zelevinsky, 1977, §4.1).
- Define, for $k \ge 0$, $m \ge 1$, $n = k + m$, $\rho$ in $\mathrm{Alg}\, G_k$ and $\tau$ in $\mathrm{Alg}\, P_m$, the product $\rho \times \tau$ in $\mathrm{Alg}\, P_n$ as the [compact induction](bernstein-zelevinsky-psi-functors.md) $i_{U,1}(\rho \otimes \tau)$, where $G_k \times P_m$ is embedded in $P_n$ block-diagonally, with $G_k$ in the upper left $k \times k$ block and $P_m$ in the lower right $m \times m$ block, and $U$ is the subgroup of matrices that differ from the identity only in the upper right $k \times m$ block (Bernstein and Zelevinsky, 1977, §4.12, case (II)).
- Define, for $k \ge 0$, $m \ge 1$, $n = k + m$, $\tau$ in $\mathrm{Alg}\, P_m$ and $\sigma$ in $\mathrm{Alg}\, G_k$, the product $\tau \times \sigma$ in $\mathrm{Alg}\, P_n$ as the [compact induction](bernstein-zelevinsky-psi-functors.md) $i_{U,1}(\varepsilon \cdot (\tau \otimes \sigma))$ with $\varepsilon(p, g) = |\det g|^{-1/2}$, where $P_m$ is embedded in $P_n$ on the coordinates $1, \dots, m-1$ and $n$, $G_k$ is embedded on the coordinates $m, \dots, n-1$, and $U$ is the subgroup of matrices that differ from the identity only in rows $1, \dots, m-1$ and columns $m, \dots, n-1$ (Bernstein and Zelevinsky, 1977, §4.12, case (III)).
- Prove that for $n, m \ge 1$, $\rho$ in $\mathrm{Alg}\, G_n$ and $\sigma$ in $\mathrm{Alg}\, G_m$ there is a functorial exact sequence $0 \to (\rho|_{P_n}) \times \sigma \to (\rho \times \sigma)|_{P_{n+m}} \to \rho \times (\sigma|_{P_m}) \to 0$ (Bernstein and Zelevinsky, 1977, §4.13, Proposition 4.13 (a)).
- Prove that for $\rho$ in $\mathrm{Alg}\, G_n$, $Q$ one of $\Psi^-$, $\Psi^+$, $\Phi^-$, $\Phi^+$, and $\tau$ in the source of $Q$ ($\mathrm{Alg}\, G_m$ for $\Psi^+$ and $\mathrm{Alg}\,P_m$ otherwise, with $m\ge 2$ for $\Phi^-$), there is a functorial isomorphism $\rho \times Q(\tau) \cong Q(\rho \times \tau)$ (Bernstein and Zelevinsky, 1977, §4.13, Proposition 4.13 (b)).
- Prove that for $\rho$ in $\mathrm{Alg}\, G_n$, $\sigma$ in $\mathrm{Alg}\, G_m$ and each $k$, the derivative $(\rho \times \sigma)^{(k)}$ has a finite filtration whose successive [quotients](../../../Algebra/modules/quotient-module.md) are the representations $\rho^{(i)} \times \sigma^{(k-i)}$ for $i = 0, 1, \dots, k$, where $\rho^{(i)} = 0$ for $i > n$ and $\sigma^{(j)} = 0$ for $j > m$ (Bernstein and Zelevinsky, 1977, §4.5, Lemma 4.5).
- Prove that, with $R$ the Grothendieck ring of finite-length representations of the groups $G_n$, $n \ge 0$, under the product $\times$, and $\mathscr{D}$ the additive map with $\mathscr{D}\pi = \pi^{(0)} + \pi^{(1)} + \dots + \pi^{(n)}$ for $\pi$ of finite length in $\mathrm{Alg}\, G_n$, one has $\mathscr{D}(\rho_1 \times \dots \times \rho_r) = \mathscr{D}\rho_1 \times \dots \times \mathscr{D}\rho_r$ in $R$ (Bernstein and Zelevinsky, 1977, §4.6, Corollary 4.6).
- Define, for an irreducible cuspidal representation $\rho$ of some $G_d$ with $d \ge 1$, $\nu = |\det|$ and an integer $k \ge 0$, the segment $[\rho, \nu^k \rho] = \{\rho, \nu\rho, \dots, \nu^k\rho\}$ (Zelevinsky, 1980, Introduction).
- Define, for a segment $\Delta = [\rho, \nu^k \rho]$, its truncation $\Delta^- = [\rho, \nu^{k-1}\rho]$, which is empty when $k = 0$ (Zelevinsky, 1980, §3.5).
- Define, for a segment $\Delta = [\rho, \nu^k \rho]$, the representation $\langle \Delta \rangle$ as the unique irreducible subrepresentation of $\rho \times \nu\rho \times \dots \times \nu^k\rho$ (Zelevinsky, 1980, Introduction and §3.1).
- Define $\langle \emptyset \rangle$, for the empty segment, as the trivial representation of $G_0$ (Zelevinsky, 1980, §3.1).
- Prove that for every nonempty segment $\Delta$ exactly one derivative $\langle \Delta \rangle^{(k)}$ with $k > 0$ is nonzero (Zelevinsky, 1980, §3.5, Theorem 3.5).
- Prove that for every nonempty segment $\Delta$ the nonzero derivative $\langle \Delta \rangle^{(k)}$ with $k > 0$ is isomorphic to $\langle \Delta^- \rangle$ (Zelevinsky, 1980, §3.5, Theorem 3.5).
- Prove that the highest derivative of every irreducible representation of $G_n$ is irreducible (Zelevinsky, 1980, §8.1, Theorem 8.1).
- Prove that for every irreducible representation $\pi$ of $G_n$, the representation $g \mapsto \pi(s_n\, {}^t g^{-1} s_n^{-1})$, where $(s_n)_{ij} = (-1)^i \delta_{i, n+1-j}$, is isomorphic to the contragredient $\tilde\pi$ (used without proof in Zelevinsky, 1980, §1.9, proof of Theorem 1.9, Lemma (b), citing Gelfand and Kazhdan).
- Prove that every distribution on $G_n$ that is invariant under conjugation by the subgroup of $G_n$ fixing a nonzero vector of $F^n$ is invariant under conjugation by $G_n$ (used without proof in Aizenbud, Gourevitch, Rallis and Schiffmann, *Multiplicity one theorems*, arXiv:0709.4215v1, 2007, Introduction, citing Bernstein, 1984, Theorem B).

## Depends on

- [Smooth and admissible representations of p-adic groups](../representations-of-p-adic-reductive-groups/smooth-representations-of-p-adic-groups.md)
- [Parabolic induction and Jacquet functors](../representations-of-p-adic-reductive-groups/parabolic-induction-and-jacquet-functors.md)
- [Cuspidal representations and Jacquet's embedding theorem](../representations-of-p-adic-reductive-groups/cuspidal-representations-and-jacquet-embedding.md), for quasicuspidal representations
- [Mirabolic subgroup of GLₙ](mirabolic-subgroup-of-gl-n.md)
- [The Bernstein–Zelevinsky functors Ψ⁻ and Ψ⁺](bernstein-zelevinsky-psi-functors.md)
- [The Bernstein–Zelevinsky functors Φ⁻ and Φ⁺](bernstein-zelevinsky-phi-functors.md)
- [Bernstein–Zelevinsky derivatives of representations of Gₙ and Pₙ](derivatives-of-representations-of-gn-and-pn.md)
- [Subgroup](../../../GroupTheory/group-basics/subgroup.md)
- [Functor](../../../CategoryTheory/categories-and-functors/functor.md)
- [Adjunction between functors](../../../CategoryTheory/adjunctions-and-kan-extensions/adjunction.md)

## Proof depends on

- [The Bernstein–Zelevinsky filtration of a restriction of an induced representation](../representations-of-p-adic-reductive-groups/bernstein-zelevinsky-filtration-theorem.md), for Bernstein and Zelevinsky's Theorem 5.2 (1977), the filtration of a composition of an induction functor and a restriction functor with characters, of which the parabolic geometric lemma is the case of trivial characters (their §6.4), for the Leibniz rule
- [ℓ-spaces, distributions and smooth representations of ℓ-groups](../representations-of-p-adic-reductive-groups/l-spaces-distributions-and-smooth-representations-of-l-groups.md), for distributions on $\ell$-spaces and $\ell$-sheaves (Bernstein–Zelevinsky 1976, Chapter I, §1) and the theorems on invariant distributions (ibid., Chapter III, §6), for the Gelfand–Kazhdan method

## Sources

- I. N. Bernstein and A. V. Zelevinsky, "Induced representations of reductive p-adic groups. I",
  Ann. Sci. École Norm. Sup. (4) 10 (1977), 441–472,
  <http://www.numdam.org/item?id=ASENS_1977_4_10_4_441_0>: §1.8 and Proposition 1.9 (the functors
  $I_{U,\theta}$, $i_{U,\theta}$, $r_{U,\theta}$), §3.2 with Proposition 3.2, §3.3, §3.5
  (derivatives), Theorem 4.4 (Gelfand–Kazhdan), Lemma 4.5 and Corollary 4.6 (derivatives of
  products), Theorem 4.9 and Remark 4.10.
- I. N. Bernstein and A. V. Zelevinsky, "Representations of the group GL(n, F), where F is a local
  non-Archimedean field", Uspekhi Mat. Nauk 31 (1976), no. 3, 5–70, as cited in the papers above
  and below (chap. II; §7.3 for the theorem of Gelfand and Kazhdan on contragredients).
- A. V. Zelevinsky, "Induced representations of reductive p-adic groups. II. On irreducible
  representations of GL(n)", Ann. Sci. École Norm. Sup. (4) 13 (1980), 165–210,
  <http://www.numdam.org/item?id=ASENS_1980_4_13_2_165_0>: Theorem 3.5 and §§3.7–3.8 (derivatives
  of $\langle \Delta \rangle$), §4.3 (level), Theorem 8.1 and Corollary 8.2 (highest derivatives
  and degenerate Kirillov models).
- I. N. Bernstein, "P-invariant distributions on GL(N) and the classification of unitary
  representations of GL(N) (non-Archimedean case)", in *Lie Group Representations II*, Lecture
  Notes in Math. 1041, Springer, 1984, 50–102, as cited by Tadić (1986), Theorem 2.5.
