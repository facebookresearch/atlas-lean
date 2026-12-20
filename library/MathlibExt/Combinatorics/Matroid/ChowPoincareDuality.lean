/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Matroid.ChowDecomposition

/-!
# Poincaré duality and the semi-small decomposition of the Chow ring of a matroid

Following T. Braden, J. Huh, J. P. Matherne, N. Proudfoot and B. Wang, *A semi-small
decomposition of the Chow ring of a matroid*, Adv. Math. 409 (2022) (arXiv:2002.03341),
cited as BHMPW below, Section 3 (BHMPW write the Chow ring of `M` as `CH(M)` with an underline,
and the cited statements are those about it), this file proves, by induction on the size of
the ground set:

* **Poincaré duality** for the Chow ring of a finite loopless matroid
  (`isPoincareDualityAlgebra_chowRing`; BHMPW, Theorem 1.3 (1); K. Adiprasito, J. Huh and
  E. Katz, *Hodge theory for combinatorial geometries*, Ann. of Math. 188 (2018), Theorem 6.19);
* the injectivity of the deletion pullback `θ_i` (`deletionPullback_injective`; BHMPW,
  Proposition 3.4), of the pushforward `ψ^G` (`starPushforward_injective`; BHMPW,
  Proposition 2.22) and of the maps `Φ_F` (`flatSummandEmbedding_injective`);
* **the semi-small decomposition** (BHMPW, Theorem 1.1): for `i` not a coloop,
  `A^q(M)_ℝ = θ_i(A^q(M ＼ i)_ℝ) ⊕ ⨁_{F ∈ S_i} x_{F ∪ i} θ_i(A^{q - 1}(M ＼ i)_ℝ)`
  (`iSupIndep_deletionDecomposition`, `iSup_deletionDecomposition`), and for `i` a coloop the same
  with the extra summand `x_{E \ i} θ_i(A^{q - 1}(M ＼ i)_ℝ)` (`iSupIndep_coloopDecomposition`,
  `iSup_coloopDecomposition`, `disjoint_deletionSummand_coloopSummand`).

The orthogonality of the summands, the description of the summands through `Φ_F` and the degree
formulas are in `MathlibExt.Combinatorics.Matroid.ChowDecomposition`.
-/

@[expose] public section

open TensorProduct

namespace MathlibExt.Combinatorics.Matroid.Chow

open MathlibExt.RingTheory.PoincareDuality
open scoped _root_.Matroid

variable {α : Type*}

/-! ### The induction -/

/-- Poincaré duality for the Chow ring of `N` in every rank: whenever `N` is finite and loopless and
has rank $r + 1$, $r \in \mathbb{N}$ (`hr : N.eRank = r + 1`), the Chow ring of `N`, graded by the
pieces `gradedPiece N q` and with the degree map `chowDegree N hr`, is a Poincaré duality algebra of
dimension $r$ (`IsPoincareDualityAlgebra (gradedPiece N) r (chowDegree N hr)`). -/
private def ChowPD (N : _root_.Matroid α) : Prop :=
  ∀ [N.Finite] [N.Loopless] (r : ℕ) (hr : N.eRank = r + 1),
    IsPoincareDualityAlgebra (gradedPiece N) r (chowDegree N hr)

private theorem ncard_contract_lt {M : _root_.Matroid α} [M.Finite] (G : ProperFlat M) :
    (M ／ G.1).E.ncard < M.E.ncard := by
  rw [_root_.Matroid.contract_ground]
  refine Set.ncard_lt_ncard (Set.ssubset_iff_subset_ne.mpr ⟨Set.sdiff_subset, fun h => ?_⟩)
    M.ground_finite
  obtain ⟨e, he⟩ := G.2.2.1
  have : e ∈ M.E \ G.1 := by rw [h]; exact G.2.1.subset_ground he
  exact this.2 he

private theorem ncard_restrict_lt {M : _root_.Matroid α} [M.Finite] {i : α} (hi : i ∈ M.E)
    (F : ProperFlat (M ＼ {i})) : (M ↾ F.1).E.ncard < M.E.ncard := by
  rw [_root_.Matroid.restrict_ground_eq]
  refine Set.ncard_lt_ncard (Set.ssubset_iff_subset_ne.mpr
    ⟨F.2.1.subset_ground.trans Set.sdiff_subset, fun h => ?_⟩) M.ground_finite
  exact notMem_of_properFlat_deleteElem i F (h ▸ hi)

private theorem ncard_delete_lt {M : _root_.Matroid α} [M.Finite] {i : α} (hi : i ∈ M.E) :
    (M ＼ {i}).E.ncard < M.E.ncard := by
  rw [_root_.Matroid.delete_ground]
  exact Set.ncard_sdiff_singleton_lt_of_mem hi M.ground_finite

/-- In rank one (the case $r = 0$ of rank $r + 1$), Poincaré duality for the Chow ring of a
finite loopless matroid $M$ in degree $0$:
an element $a$ of $A^0(M)_{\mathbb{R}}$ (`gradedPiece M 0`) with $\deg_M(ab) = 0$ for all
$b \in A^0(M)_{\mathbb{R}}$ is zero, where $\deg_M$ is the degree map `chowDegree M hr`. -/
private theorem eq_zero_of_rank_one {M : _root_.Matroid α} [M.Finite] [M.Loopless]
    (hr : M.eRank = (0 : ℕ) + 1) {a : ChowRing M} (ha : a ∈ gradedPiece M 0)
    (h : ∀ b ∈ gradedPiece M (0 - 0), chowDegree M hr (a * b) = 0) : a = 0 := by
  rw [gradedPiece_zero, Submodule.mem_span_singleton] at ha
  obtain ⟨t, rfl⟩ := ha
  have h1 := h 1 (one_mem_gradedPiece_zero M)
  have hdeg := chowDegree_flag M hr (fun k : Fin 0 => k.elim0) (fun a => a.elim0)
  rw [Fin.prod_univ_zero] at hdeg
  rw [mul_one, map_smul, hdeg, smul_eq_mul, mul_one] at h1
  rw [h1, zero_smul]

private theorem eRank_deleteElem_of_isColoop {M : _root_.Matroid α} [M.Finite] {i : α}
    (hic : M.IsColoop i) {r : ℕ} (hr : M.eRank = ((r + 1 : ℕ) : ℕ∞) + 1) :
    (M ＼ {i}).eRank = r + 1 := by
  have h := eRank_deleteElem_add_one_of_isColoop hic
  have htop : (M ＼ {i}).eRank ≠ ⊤ := by
    rw [← (M ＼ {i}).eRk_ground]
    exact ((M ＼ {i}).isRkFinite_set _).eRk_lt_top.ne
  obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp htop
  rw [← hn, hr] at h
  rw [← hn]
  have : n + 1 = r + 1 + 1 := by exact_mod_cast h
  rw [show n = r + 1 by omega]
  push_cast
  rfl

/-- For a finite matroid $M$, any element $i$ and every $q$, the family of summands of the
decomposition for `i` not a coloop,
indexed by `none` and by `F : deletionFlats M i`: $\theta_i(A^q(M \setminus \{i\})_{\mathbb{R}})$
(`deletionSummand M i q`) for `none` and
$x_{F \cup \{i\}}\,\theta_i(A^{q-1}(M \setminus \{i\})_{\mathbb{R}})$ (`flatSummand F q`) for
`some F` (the terms with $q - 1$ are zero for $q = 0$), where $\theta_i$ is the deletion pullback
`deletionPullback M i`, $A^k(N)_{\mathbb{R}}$ is the degree-$k$ piece `gradedPiece N k` of the Chow
ring of a matroid $N$, and $x_S$ is `xOf M S`. -/
noncomputable def deletionDecomposition {M : _root_.Matroid α} [M.Finite] {i : α} (q : ℕ) :
    Option (deletionFlats M i) → Submodule ℝ (ChowRing M)
  | none => deletionSummand M i q
  | some F => flatSummand F q

/-- For a finite matroid $M$ with ground set $E$, any element $i$ and every $q$, the family of
summands of the decomposition for
`i` a coloop, indexed by `none` and by `F : deletionFlats M i`:
$\theta_i(A^q(M \setminus \{i\})_{\mathbb{R}}) +$
$x_{E \setminus \{i\}}\,\theta_i(A^{q-1}(M \setminus \{i\})_{\mathbb{R}})$
(the supremum of `deletionSummand M i q` and `coloopSummand M i q`) for `none` and
$x_{F \cup \{i\}}\,\theta_i(A^{q-1}(M \setminus \{i\})_{\mathbb{R}})$ (`flatSummand F q`) for
`some F` (the terms with $q - 1$ are zero for $q = 0$), where $\theta_i$ is the deletion pullback
`deletionPullback M i`, $A^k(N)_{\mathbb{R}}$ is the degree-$k$ piece `gradedPiece N k` of the Chow
ring of a matroid $N$, and $x_S$ is `xOf M S`. -/
noncomputable def coloopDecomposition {M : _root_.Matroid α} [M.Finite] {i : α} (q : ℕ) :
    Option (deletionFlats M i) → Submodule ℝ (ChowRing M)
  | none => deletionSummand M i q ⊔ coloopSummand M i q
  | some F => flatSummand F q

section Step

variable {M : _root_.Matroid α} [M.Finite] [M.Loopless] {i : α}

omit [M.Loopless] in
/-- For a finite matroid $M$ and every $q$, each summand of `deletionDecomposition q` lies in
$A^q(M)_{\mathbb{R}}$, the degree-$q$ piece `gradedPiece M q` of the Chow ring of $M$. -/
theorem deletionDecomposition_le_gradedPiece (q : ℕ) (k : Option (deletionFlats M i)) :
    deletionDecomposition q k ≤ gradedPiece M q := by
  rcases k with _ | F
  · exact deletionSummand_le_gradedPiece q
  · exact flatSummand_le_gradedPiece F q

omit [M.Loopless] in
/-- For a finite matroid $M$ and every $q$, each summand of `coloopDecomposition q` lies in
$A^q(M)_{\mathbb{R}}$, the degree-$q$ piece `gradedPiece M q` of the Chow ring of $M$. -/
theorem coloopDecomposition_le_gradedPiece (q : ℕ) (k : Option (deletionFlats M i)) :
    coloopDecomposition q k ≤ gradedPiece M q := by
  rcases k with _ | F
  · exact sup_le (deletionSummand_le_gradedPiece q) (coloopSummand_le_gradedPiece q)
  · exact flatSummand_le_gradedPiece F q

omit [M.Loopless] in
/-- For a finite matroid $M$ with ground set $E$, $i \in E$ and every $q$, the degree-$q$ piece
$A^q(M)_{\mathbb{R}}$ (`gradedPiece M q`) of the Chow ring of $M$ lies in the sum of the summands of
`coloopDecomposition q`. -/
theorem gradedPiece_le_iSup_coloopDecomposition (hi : i ∈ M.E) (q : ℕ) :
    gradedPiece M q ≤ ⨆ k, coloopDecomposition (M := M) (i := i) q k := by
  rw [iSup_option]
  exact gradedPiece_le_sup_summands hi q

omit [M.Loopless] in
/-- For a finite matroid $M$ with ground set $E$, $i \in E$ not a coloop of $M$ and every $q$, the
degree-$q$ piece $A^q(M)_{\mathbb{R}}$ (`gradedPiece M q`) of the Chow ring of $M$ lies in the sum
of the summands of `deletionDecomposition q`. -/
theorem gradedPiece_le_iSup_deletionDecomposition (hi : i ∈ M.E) (hic : ¬ M.IsColoop i)
    (q : ℕ) : gradedPiece M q ≤ ⨆ k, deletionDecomposition (M := M) (i := i) q k := by
  rw [iSup_option]
  have := gradedPiece_le_sup_summands hi q
  rwa [coloopSummand_eq_bot_of_not_isColoop hi hic, sup_bot_eq] at this

/-- Orthogonality of the summands of `deletionDecomposition`: for a finite loopless matroid $M$ of
rank $r + 1$, $p, q \in \mathbb{N}$ and distinct indices `k` and `l`, $\deg_M(uv) = 0$
for every $u$ in
`deletionDecomposition p k` and $v$ in `deletionDecomposition q l`, where $\deg_M$ is the degree map
`chowDegree M hr`. -/
theorem chowDegree_deletionDecomposition_mul {r : ℕ} (hr : M.eRank = r + 1)
    {k l : Option (deletionFlats M i)} (hkl : k ≠ l) {p q : ℕ} {u v : ChowRing M}
    (hu : u ∈ deletionDecomposition p k) (hv : v ∈ deletionDecomposition q l) :
    chowDegree M hr (u * v) = 0 := by
  rcases k with _ | F <;> rcases l with _ | F'
  · exact absurd rfl hkl
  · exact chowDegree_deletionSummand_mul_flatSummand hr F' hu hv
  · rw [mul_comm]
    exact chowDegree_deletionSummand_mul_flatSummand hr F hv hu
  · exact chowDegree_flatSummand_mul_flatSummand hr (fun h => hkl (by rw [h])) hu hv

/-- Orthogonality of the summands of `coloopDecomposition`: for a finite loopless matroid $M$ of
rank $r + 1$, $p, q \in \mathbb{N}$ and distinct indices `k` and `l`, $\deg_M(uv) = 0$
for every $u$ in
`coloopDecomposition p k` and $v$ in `coloopDecomposition q l`, where $\deg_M$ is the degree map
`chowDegree M hr`. -/
theorem chowDegree_coloopDecomposition_mul {r : ℕ} (hr : M.eRank = r + 1)
    {k l : Option (deletionFlats M i)} (hkl : k ≠ l) {p q : ℕ} {u v : ChowRing M}
    (hu : u ∈ coloopDecomposition p k) (hv : v ∈ coloopDecomposition q l) :
    chowDegree M hr (u * v) = 0 := by
  have key : ∀ (F : deletionFlats M i) {p q : ℕ} {u v : ChowRing M},
      u ∈ deletionSummand M i p ⊔ coloopSummand M i p → v ∈ flatSummand F q →
        chowDegree M hr (u * v) = 0 := by
    intro F p q u v hu hv
    obtain ⟨c, hc, e, he, rfl⟩ := Submodule.mem_sup.mp hu
    rw [add_mul, map_add, chowDegree_deletionSummand_mul_flatSummand hr F hc hv,
      coloopSummand_mul_flatSummand F he hv, map_zero, add_zero]
  rcases k with _ | F <;> rcases l with _ | F'
  · exact absurd rfl hkl
  · exact key F' hu hv
  · rw [mul_comm]
    exact key F hv hu
  · exact chowDegree_flatSummand_mul_flatSummand hr (fun h => hkl (by rw [h])) hu hv

/-- **The induction step for Poincaré duality** (BHMPW, proof of Theorems 1.1 and 1.3 (1)): for a
finite loopless matroid $M$ of rank $r + 1$ such that `ChowPD N` holds for every matroid $N$ on `α`
with fewer elements than $M$ ($|E(N)| < |E(M)|$), an element $a$ of
$A^q(M)_{\mathbb{R}}$ with $q \le r$ and $\deg_M(ab) = 0$ for all $b \in A^{r-q}(M)_{\mathbb{R}}$ is
zero, where $\deg_M$ is the degree map `chowDegree M hr` and $A^k(M)_{\mathbb{R}}$ is the degree-$k$
piece `gradedPiece M k` of the Chow ring of $M$. -/
private theorem eq_zero_of_deg_mul_of_minors {r : ℕ} (hr : M.eRank = r + 1)
    (ih : ∀ N : _root_.Matroid α, N.E.ncard < M.E.ncard → ChowPD N) {q : ℕ} (hq : q ≤ r)
    {a : ChowRing M} (ha : a ∈ gradedPiece M q)
    (h : ∀ b ∈ gradedPiece M (r - q), chowDegree M hr (a * b) = 0) : a = 0 := by
  rcases r with _ | r
  · obtain rfl : q = 0 := by omega
    exact eq_zero_of_rank_one hr ha h
  have hE : M.E.Nonempty := by
    rw [Set.nonempty_iff_ne_empty]
    intro hE
    have h0 := M.eRk_ground
    rw [hE, _root_.Matroid.eRk_empty, hr] at h0
    exact absurd h0.symm (by simp)
  obtain ⟨i, hi⟩ := hE
  have hPDF : ∀ F : deletionFlats M i, ∃ (r₁ rF : ℕ) (hr₁ : (M ／ (insertFlat F).1).eRank = r₁ + 1)
      (hrF : (M ↾ F.1.1).eRank = rF + 1),
      IsPoincareDualityAlgebra (gradedPiece (M ／ (insertFlat F).1)) r₁ (chowDegree _ hr₁) ∧
        IsPoincareDualityAlgebra (gradedPiece (M ↾ F.1.1)) rF (chowDegree _ hrF) := by
    intro F
    obtain ⟨r₁, hr₁⟩ := exists_eRank_eq_add_one (M ／ (insertFlat F).1)
      (by rw [_root_.Matroid.contract_ground]; exact (insertFlat F).sdiff_nonempty)
    obtain ⟨rF, hrF⟩ := exists_eRank_eq_add_one (M ↾ F.1.1) F.1.2.2.1
    exact ⟨r₁, rF, hr₁, hrF, ih _ (ncard_contract_lt _) r₁ hr₁,
      ih _ (ncard_restrict_lt hi F.1) rF hrF⟩
  have hflat : ∀ (F : deletionFlats M i) {q : ℕ}, q ≤ r + 1 → ∀ d ∈ flatSummand F q,
      (∀ e ∈ flatSummand F (r + 1 - q), chowDegree M hr (d * e) = 0) → d = 0 := by
    intro F q hq d hd hde
    obtain ⟨r₁, rF, hr₁, hrF, h₁, h₂⟩ := hPDF F
    exact eq_zero_of_mem_flatSummand F hr hr₁ hrF h₁ h₂ hq hd hde
  by_cases hic : M.IsColoop i
  · have hr' := eRank_deleteElem_of_isColoop hic hr
    have hPD' := ih _ (ncard_delete_lt hi) r hr'
    refine eq_zero_of_orthogonal (chowDegree M hr) (fun k => coloopDecomposition q k)
      (fun k => coloopDecomposition (r + 1 - q) k)
      (fun k l hkl x hx y hy => chowDegree_coloopDecomposition_mul hr hkl hx hy) ?_
      (gradedPiece_le_iSup_coloopDecomposition hi q ha)
      (fun k y hy => h y (coloopDecomposition_le_gradedPiece _ k hy))
    rintro (_ | F) x hx hxy
    · exact eq_zero_of_mem_deletionSummand_sup_coloopSummand hic hr hr' hPD' hq hx hxy
    · exact hflat F hq x hx hxy
  · have hr' : (M ＼ {i}).eRank = ((r + 1 : ℕ) : ℕ∞) + 1 :=
      (_root_.Matroid.not_isColoop_iff_eRank_deleteElem_eq.mp hic).trans hr
    have hPD' := ih _ (ncard_delete_lt hi) (r + 1) hr'
    refine eq_zero_of_orthogonal (chowDegree M hr) (fun k => deletionDecomposition q k)
      (fun k => deletionDecomposition (r + 1 - q) k)
      (fun k l hkl x hx y hy => chowDegree_deletionDecomposition_mul hr hkl hx hy) ?_
      (gradedPiece_le_iSup_deletionDecomposition hi hic q ha)
      (fun k y hy => h y (deletionDecomposition_le_gradedPiece _ k hy))
    rintro (_ | F) x hx hxy
    · exact eq_zero_of_mem_deletionSummand hic hr hr' hPD' hq hx hxy
    · exact hflat F hq x hx hxy

private theorem isPoincareDualityAlgebra_of_minors {r : ℕ} (hr : M.eRank = r + 1)
    (ih : ∀ N : _root_.Matroid α, N.E.ncard < M.E.ncard → ChowPD N) :
    IsPoincareDualityAlgebra (gradedPiece M) r (chowDegree M hr) where
  isInternal := DirectSum.Decomposition.isInternal _
  one_mem := one_mem_gradedPiece_zero M
  mul_mem := mul_mem_gradedPiece M
  finiteDimensional := finiteDimensional_gradedPiece M
  eq_bot_of_lt _ hq := gradedPiece_eq_bot M hr hq
  deg_eq_zero _ hq _ ha := chowDegree_eq_zero_of_ne M hr hq ha
  eq_zero_of_deg_mul _ hq _ ha h := eq_zero_of_deg_mul_of_minors hr ih hq ha h

end Step

/-- **Poincaré duality for the Chow ring of a matroid.** For a finite loopless matroid $M$ of rank
$r + 1$, the Chow ring $A^*(M)_{\mathbb{R}}$ (`ChowRing M`) with its grading by the pieces
$A^q(M)_{\mathbb{R}}$ (`gradedPiece M q`) and its degree map $\deg_M$ (`chowDegree M hr`) is a
Poincaré duality algebra of dimension $r$: for every $q \le r$ the pairing
$A^q(M)_{\mathbb{R}} \times A^{r-q}(M)_{\mathbb{R}} \to \mathbb{R}$, $(a, b) \mapsto \deg_M(ab)$,
has trivial left kernel.

Source: BHMPW, Theorem 1.3 (1); Adiprasito, Huh and Katz, *Hodge theory for combinatorial
geometries*, Ann. of Math. 188 (2018), Theorem 6.19. -/
theorem isPoincareDualityAlgebra_chowRing (M : _root_.Matroid α) [M.Finite] [M.Loopless]
    {r : ℕ} (hr : M.eRank = r + 1) :
    IsPoincareDualityAlgebra (gradedPiece M) r (chowDegree M hr) := by
  suffices h : ∀ n, ∀ N : _root_.Matroid α, N.E.ncard = n → ChowPD N from h _ M rfl r hr
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ihn =>
    intro N hN _ _ r hr
    exact isPoincareDualityAlgebra_of_minors hr fun N' hN' => ihn _ (hN ▸ hN') N' rfl

/-! ### Injectivity -/

section Injectivity

variable {M : _root_.Matroid α} [M.Finite] [M.Loopless] {i : α}

/-- **Degree compatibility of the deletion pullback, non-coloop case, product form.** For a finite
loopless matroid $M$, if `i` is not a coloop of $M$ and $M$ and $M \setminus \{i\}$ have rank
$r + 1$, then the deletion pullback $\theta_i$ (`deletionPullback M i`) and the degree maps
$\deg_M$ (`chowDegree M hr`) and $\deg_{M \setminus \{i\}}$ (`chowDegree (M ＼ {i}) hr'`) satisfy
$\deg_M(\theta_i(a)\,\theta_i(b)) = \deg_{M \setminus \{i\}}(ab)$ for all
$a, b \in A^*(M \setminus \{i\})_{\mathbb{R}}$, where $A^*(N)_{\mathbb{R}}$ is the Chow ring
`ChowRing N` of a matroid $N$.

Source: BHMPW, Lemma 3.3 (2), in product form. -/
theorem chowDegree_deletionPullback_mul_of_not_isColoop (hic : ¬ M.IsColoop i) {r : ℕ}
    (hr : M.eRank = r + 1) (hr' : (M ＼ {i}).eRank = r + 1) (a b : ChowRing (M ＼ {i})) :
    chowDegree M hr (deletionPullback M i a * deletionPullback M i b) =
      chowDegree (M ＼ {i}) hr' (a * b) := by
  rw [← map_mul, deg_deletionPullback_of_not_isColoop i hic hr (chowDegree_isDegreeMap M hr)
    (chowDegree_isDegreeMap _ hr')]

/-- **Degree compatibility of the deletion pullback, coloop case, product form.** Let $M$ be a
finite loopless matroid with ground set $E$, let `i` be a coloop of $M$, and suppose $M$ has rank
$r' + 2$ and $M \setminus \{i\}$ has rank $r' + 1$ for a natural number $r'$. Then
$\deg_M(x_{E \setminus \{i\}}\,\theta_i(a)\,\theta_i(b)) = \deg_{M \setminus \{i\}}(ab)$ for all $a$
and $b$ in the Chow ring of $M \setminus \{i\}$, where $\deg_M$ and $\deg_{M \setminus \{i\}}$ are
the degree maps `chowDegree M hr` and `chowDegree (M ＼ {i}) hr'`, $x_{E \setminus \{i\}}$ is
`xOf M (M.E \ {i})` and $\theta_i$ is the deletion pullback `deletionPullback M i`.

Source: BHMPW, Lemma 3.3 (4), in product form. -/
theorem chowDegree_xOf_mul_deletionPullback_mul_of_isColoop (hic : M.IsColoop i) {r' : ℕ}
    (hr : M.eRank = ((r' + 1 : ℕ) : ℕ∞) + 1) (hr' : (M ＼ {i}).eRank = r' + 1)
    (a b : ChowRing (M ＼ {i})) :
    chowDegree M hr (xOf M (M.E \ {i}) * deletionPullback M i a * deletionPullback M i b) =
      chowDegree (M ＼ {i}) hr' (a * b) := by
  rw [mul_assoc, ← map_mul, deg_mul_deletionPullback_of_isColoop i hic hr'
    (chowDegree_isDegreeMap M hr) (chowDegree_isDegreeMap _ hr')]

/-- **The deletion pullback is injective**: for a finite loopless matroid $M$ with ground set $E$
and any `i` with $E \setminus \{i\}$ nonempty, the deletion pullback `deletionPullback M i`,
$\theta_i \colon A^*(M \setminus \{i\})_{\mathbb{R}} \to A^*(M)_{\mathbb{R}}$, is injective, whether
or not `i` is a coloop. Here $A^*(N)_{\mathbb{R}}$ is the Chow ring `ChowRing N` of a matroid $N$.

Source: BHMPW, Proposition 3.4. -/
theorem deletionPullback_injective (hne : (M.E \ {i}).Nonempty) :
    Function.Injective (deletionPullback M i) := by
  have hne' : (M ＼ {i}).E.Nonempty := by rwa [_root_.Matroid.delete_ground]
  obtain ⟨r', hr'⟩ := exists_eRank_eq_add_one (M ＼ {i}) hne'
  have hPD := isPoincareDualityAlgebra_chowRing (M ＼ {i}) hr'
  rw [injective_iff_map_eq_zero]
  intro a ha
  refine hPD.eq_zero_of_forall_deg_mul fun b => ?_
  by_cases hic : M.IsColoop i
  · have hr : M.eRank = ((r' + 1 : ℕ) : ℕ∞) + 1 := by
      rw [← eRank_deleteElem_add_one_of_isColoop hic, hr']
      push_cast
      rfl
    rw [← chowDegree_xOf_mul_deletionPullback_mul_of_isColoop hic hr hr', ha, mul_zero,
      zero_mul, map_zero]
  · have hr : M.eRank = r' + 1 :=
      (_root_.Matroid.not_isColoop_iff_eRank_deleteElem_eq.mp hic).symm.trans hr'
    rw [← chowDegree_deletionPullback_mul_of_not_isColoop hic hr hr', ha, zero_mul, map_zero]

private theorem T_mul_comm {A B : Type*} [CommRing A] [CommRing B] [Algebra ℝ A] [Algebra ℝ B]
    (a b : A ⊗[ℝ] B) : a * b = b * a :=
  mul_comm a b

/-- **The pushforward $\psi^G$ is injective**: for a nonempty proper flat $G$ of a finite loopless
matroid $M$, the pushforward $\psi^G$ (`starPushforward M G`) from
$A^*(M / G)_{\mathbb{R}} \otimes A^*(M \restriction G)_{\mathbb{R}}$ to $A^*(M)_{\mathbb{R}}$ is
injective. Here $A^*(N)_{\mathbb{R}}$ is the Chow ring `ChowRing N` of a matroid $N$.

Source: BHMPW, Proposition 2.22. -/
theorem starPushforward_injective (G : ProperFlat M) :
    Function.Injective (starPushforward M G) := by
  obtain ⟨r, hr⟩ := exists_eRank_eq_add_one M (G.2.2.1.mono G.2.1.subset_ground)
  obtain ⟨r₁, hr₁⟩ := exists_eRank_eq_add_one (M ／ G.1)
    (by rw [_root_.Matroid.contract_ground]; exact G.sdiff_nonempty)
  obtain ⟨r₂, hr₂⟩ := exists_eRank_eq_add_one (M ↾ G.1) G.2.2.1
  have hT := (isPoincareDualityAlgebra_chowRing (M ／ G.1) hr₁).tensorProduct
    (isPoincareDualityAlgebra_chowRing (M ↾ G.1) hr₂)
  rw [injective_iff_map_eq_zero]
  intro u hu
  refine hT.eq_zero_of_forall_deg_mul fun w => ?_
  obtain ⟨c, rfl⟩ := starPullback_surjective (G := G) w
  rw [T_mul_comm, ← chowDegree_starPushforward hr hr₁ hr₂, starPushforward_starPullback_mul, hu,
    mul_zero, map_zero]

/-- **The deletion pullback $\theta_i^{F \cup \{i\}}$ is injective**: for a finite loopless matroid
$M$, any element $i$ and a nonempty proper flat $F$ of $M \setminus \{i\}$ such that $F$ and
$F \cup \{i\}$ are flats of $M$ (`F : deletionFlats M i`), the map $\theta_i^{F \cup \{i\}}$
(`thetaRestrict F`), the deletion pullback of $M \restriction (F \cup \{i\})$ at $i$ composed with
the isomorphism of Chow rings induced by
$M \restriction F = (M \restriction (F \cup \{i\})) \setminus \{i\}$, is injective. -/
theorem thetaRestrict_injective (F : deletionFlats M i) :
    Function.Injective (thetaRestrict F) := by
  obtain ⟨j, hj⟩ := F.1.2.2.1
  have hne : ((M ↾ (insertFlat F).1).E \ {i}).Nonempty :=
    ⟨j, Set.mem_insert_of_mem _ hj, fun h =>
      notMem_of_properFlat_deleteElem i F.1 ((Set.mem_singleton_iff.mp h) ▸ hj)⟩
  have h := deletionPullback_injective hne
  rw [thetaRestrict, AlgHom.coe_comp, AlgEquiv.coe_toAlgHom]
  exact h.comp (AlgEquiv.injective _)

/-- **`liftTheta F` is injective**: for a finite loopless matroid $M$, any element $i$ and a
nonempty proper flat $F$ of $M \setminus \{i\}$ such that $F$ and $F \cup \{i\}$ are flats of $M$
(`F : deletionFlats M i`), the map $\mathrm{id} \otimes \theta_i^{F \cup \{i\}}$ (`liftTheta F`) is
injective, where $\theta_i^{F \cup \{i\}}$ is the deletion pullback `thetaRestrict F`. -/
theorem liftTheta_injective (F : deletionFlats M i) : Function.Injective (liftTheta F) := by
  have h : (liftTheta F).toLinearMap =
      TensorProduct.map LinearMap.id (thetaRestrict F).toLinearMap :=
    TensorProduct.ext' fun a b => by
      rw [AlgHom.toLinearMap_apply, liftTheta_tmul]
      rfl
  intro u v huv
  apply TensorProduct.map_injective_of_flat_flat LinearMap.id (thetaRestrict F).toLinearMap
    Function.injective_id (thetaRestrict_injective F)
  rw [← h]
  exact huv

/-- **The map $\Phi_F$ is injective**: for a finite loopless matroid $M$, any element $i$ and a
nonempty proper flat $F$ of $M \setminus \{i\}$ such that $F$ and $F \cup \{i\}$ are flats of $M$
(`F : deletionFlats M i`), the map $\Phi_F$ (`flatSummandEmbedding F`) is injective.

Source: BHMPW, after Proposition 3.5. -/
theorem flatSummandEmbedding_injective (F : deletionFlats M i) :
    Function.Injective (flatSummandEmbedding F) :=
  (starPushforward_injective (insertFlat F)).comp (liftTheta_injective F)

end Injectivity

/-! ### The decompositions -/

section Decomposition

variable {M : _root_.Matroid α} [M.Finite] [M.Loopless] {i : α}

/-- **Nondegeneracy of the summands, `i` not a coloop**: let $M$ be a finite loopless matroid of
rank $r + 1$ and let `i` not be a coloop of $M$. Then for each index `k` and $q \le r$, an element
$x$ of `deletionDecomposition q k` with $\deg_M(xy) = 0$ for all $y$ in
`deletionDecomposition (r - q) k` is zero, where $\deg_M$ is the degree map `chowDegree M hr` of
$M$.

Source: BHMPW, proof of Theorem 1.1. -/
theorem eq_zero_of_mem_deletionDecomposition (hic : ¬ M.IsColoop i) {r : ℕ}
    (hr : M.eRank = r + 1) {q : ℕ} (hq : q ≤ r) (k : Option (deletionFlats M i))
    {x : ChowRing M} (hx : x ∈ deletionDecomposition q k)
    (h : ∀ y ∈ deletionDecomposition (r - q) k, chowDegree M hr (x * y) = 0) : x = 0 := by
  rcases k with _ | F
  · have hr' : (M ＼ {i}).eRank = r + 1 :=
      (_root_.Matroid.not_isColoop_iff_eRank_deleteElem_eq.mp hic).trans hr
    exact eq_zero_of_mem_deletionSummand hic hr hr'
      (isPoincareDualityAlgebra_chowRing _ hr') hq hx h
  · obtain ⟨r₁, hr₁⟩ := exists_eRank_eq_add_one (M ／ (insertFlat F).1)
      (by rw [_root_.Matroid.contract_ground]; exact (insertFlat F).sdiff_nonempty)
    obtain ⟨rF, hrF⟩ := exists_eRank_eq_add_one (M ↾ F.1.1) F.1.2.2.1
    exact eq_zero_of_mem_flatSummand F hr hr₁ hrF (isPoincareDualityAlgebra_chowRing _ hr₁)
      (isPoincareDualityAlgebra_chowRing _ hrF) hq hx h

/-- **Nondegeneracy of the summands, `i` a coloop**: let $M$ be a finite loopless matroid with
ground set $E$ and rank $r + 1$, let `i` be a coloop of $M$ with $E \setminus \{i\}$ nonempty, and
let $q \le r$. For each index `k`, an element $x$ of `coloopDecomposition q k` with
$\deg_M(xy) = 0$ for all $y$ in `coloopDecomposition (r - q) k` is zero, where $\deg_M$ is the
degree map `chowDegree M hr` of $M$.

Source: BHMPW, proof of Theorem 1.1, coloop case. -/
theorem eq_zero_of_mem_coloopDecomposition (hic : M.IsColoop i) (hne : (M.E \ {i}).Nonempty)
    {r : ℕ} (hr : M.eRank = r + 1) {q : ℕ} (hq : q ≤ r) (k : Option (deletionFlats M i))
    {x : ChowRing M} (hx : x ∈ coloopDecomposition q k)
    (h : ∀ y ∈ coloopDecomposition (r - q) k, chowDegree M hr (x * y) = 0) : x = 0 := by
  rcases k with _ | F
  · obtain ⟨r', hr'⟩ := exists_eRank_eq_add_one (M ＼ {i})
      (by rwa [_root_.Matroid.delete_ground])
    obtain rfl : r = r' + 1 := by
      have h1 := eRank_deleteElem_add_one_of_isColoop hic
      rw [hr', hr] at h1
      have : r' + 1 + 1 = r + 1 := by exact_mod_cast h1
      omega
    exact eq_zero_of_mem_deletionSummand_sup_coloopSummand hic hr hr'
      (isPoincareDualityAlgebra_chowRing _ hr') hq hx h
  · obtain ⟨r₁, hr₁⟩ := exists_eRank_eq_add_one (M ／ (insertFlat F).1)
      (by rw [_root_.Matroid.contract_ground]; exact (insertFlat F).sdiff_nonempty)
    obtain ⟨rF, hrF⟩ := exists_eRank_eq_add_one (M ↾ F.1.1) F.1.2.2.1
    exact eq_zero_of_mem_flatSummand F hr hr₁ hrF (isPoincareDualityAlgebra_chowRing _ hr₁)
      (isPoincareDualityAlgebra_chowRing _ hrF) hq hx h

/-- **The semi-small decomposition, `i` not a coloop: independence**: for a finite loopless matroid
$M$ with ground set $E$ and $i \in E$ not a coloop of $M$, for every $q$ the subspaces
$\theta_i(A^q(M \setminus \{i\})_{\mathbb{R}})$ and
$x_{F \cup \{i\}}\,\theta_i(A^{q-1}(M \setminus \{i\})_{\mathbb{R}})$, for `F : deletionFlats M i`,
of $A^q(M)_{\mathbb{R}}$ are independent (`iSupIndep`), the terms with $A^{q-1}$ read as $0$ for
$q = 0$. Here $\theta_i$ is the deletion pullback `deletionPullback M i`, $A^k(N)_{\mathbb{R}}$ is
the degree-$k$ piece `gradedPiece N k` of the Chow ring of a matroid $N$, and $x_S$ is `xOf M S`.

Source: BHMPW, Theorem 1.1. -/
theorem iSupIndep_deletionDecomposition (hi : i ∈ M.E) (hic : ¬ M.IsColoop i) (q : ℕ) :
    iSupIndep (deletionDecomposition (M := M) (i := i) q) := by
  obtain ⟨r, hr⟩ := exists_eRank_eq_add_one M ⟨i, hi⟩
  rcases le_or_gt q r with hq | hq
  · exact iSupIndep_of_orthogonal (chowDegree M hr) _ (deletionDecomposition (r - q))
      (fun k l hkl x hx y hy => chowDegree_deletionDecomposition_mul hr hkl hx hy)
      (fun k x hx h => eq_zero_of_mem_deletionDecomposition hic hr hq k hx h)
  · refine iSupIndep_of_orthogonal (chowDegree M hr) _ (deletionDecomposition q)
      (fun k l hkl x hx y hy => chowDegree_deletionDecomposition_mul hr hkl hx hy)
      (fun k x hx _ => ?_)
    have := deletionDecomposition_le_gradedPiece q k hx
    rwa [gradedPiece_eq_bot M hr hq, Submodule.mem_bot] at this

omit [M.Loopless] in
/-- **The semi-small decomposition, `i` not a coloop: spanning**: for a finite matroid $M$ with
ground set $E$ and $i \in E$ not a coloop of $M$, for every $q$,
$A^q(M)_{\mathbb{R}} = \theta_i(A^q(M \setminus \{i\})_{\mathbb{R}}) +$
$\sum_{F \in S_i} x_{F \cup \{i\}}\,\theta_i(A^{q-1}(M \setminus \{i\})_{\mathbb{R}})$, where
$\theta_i$ is the deletion pullback `deletionPullback M i`, the sum runs over the set $S_i$ =
`deletionFlats M i`, the terms with $q - 1$ are zero for $q = 0$, $A^k(N)_{\mathbb{R}}$ is the
degree-$k$ piece `gradedPiece N k` of the Chow ring of a matroid $N$, and $x_S$ is `xOf M S`.

Source: BHMPW, Theorem 1.1. -/
theorem iSup_deletionDecomposition (hi : i ∈ M.E) (hic : ¬ M.IsColoop i) (q : ℕ) :
    ⨆ k, deletionDecomposition (M := M) (i := i) q k = gradedPiece M q :=
  le_antisymm (iSup_le (deletionDecomposition_le_gradedPiece q))
    (gradedPiece_le_iSup_deletionDecomposition hi hic q)

/-- **The semi-small decomposition, `i` a coloop: the two copies of the image of $\theta_i$**: for a
finite loopless matroid $M$ with ground set $E$, if `i` is a coloop of $M$ and $E \setminus \{i\}$
is nonempty, then for every $q$, $\theta_i(A^q(M \setminus \{i\})_{\mathbb{R}}) \cap$
$x_{E \setminus \{i\}}\,\theta_i(A^{q-1}(M \setminus \{i\})_{\mathbb{R}}) = 0$, that is,
`deletionSummand M i q` and `coloopSummand M i q` are disjoint (the second subspace is zero for
$q = 0$). Here $\theta_i$ is the deletion pullback `deletionPullback M i`, $A^k(N)_{\mathbb{R}}$ is
the degree-$k$ piece `gradedPiece N k` of the Chow ring of a matroid $N$, and
$x_{E \setminus \{i\}}$ is `xOf M (M.E \ {i})`.

Source: BHMPW, Theorem 1.1, coloop case. -/
theorem disjoint_deletionSummand_coloopSummand (hic : M.IsColoop i)
    (hne : (M.E \ {i}).Nonempty) (q : ℕ) :
    Disjoint (deletionSummand M i q) (coloopSummand M i q) := by
  obtain ⟨r', hr'⟩ := exists_eRank_eq_add_one (M ＼ {i}) (by rwa [_root_.Matroid.delete_ground])
  have hr : M.eRank = ((r' + 1 : ℕ) : ℕ∞) + 1 := by
    rw [← eRank_deleteElem_add_one_of_isColoop hic, hr']
    push_cast
    rfl
  have hPD := isPoincareDualityAlgebra_chowRing (M ＼ {i}) hr'
  rw [Submodule.disjoint_def]
  intro y hy hy'
  rcases q with _ | q
  · rwa [coloopSummand_zero, Submodule.mem_bot] at hy'
  obtain ⟨b, hb, rfl⟩ := mem_coloopSummand_succ.mp hy'
  suffices b = 0 by rw [this, map_zero, mul_zero]
  rcases lt_or_ge r' q with hq | hq
  · rwa [gradedPiece_eq_bot _ hr' hq, Submodule.mem_bot] at hb
  refine hPD.eq_zero_of_deg_mul q hq b hb fun b' hb' => ?_
  rw [← chowDegree_xOf_mul_deletionPullback_mul_of_isColoop hic hr hr']
  exact chowDegree_deletionSummand_mul_deletionSummand_of_isColoop hic hr hr' hy ⟨b', hb', rfl⟩

/-- **The semi-small decomposition, `i` a coloop: independence**: let $M$ be a finite loopless
matroid with ground set $E$, and let `i` be a coloop of $M$ with $E \setminus \{i\}$ nonempty. Then
for every $q$ the subspaces $\theta_i(A^q(M \setminus \{i\})_{\mathbb{R}}) +$
$x_{E \setminus \{i\}}\,\theta_i(A^{q-1}(M \setminus \{i\})_{\mathbb{R}})$ and, for each
`F : deletionFlats M i`, $x_{F \cup \{i\}}\,\theta_i(A^{q-1}(M \setminus \{i\})_{\mathbb{R}})$ of
the Chow ring of $M$ are independent (`iSupIndep`), the terms with $A^{q-1}$ read as $0$ for
$q = 0$. Here $\theta_i$ is the deletion pullback `deletionPullback M i`, $A^k(N)_{\mathbb{R}}$ is
the degree-$k$ piece `gradedPiece N k` of the Chow ring of a matroid $N$, and $x_S$ is `xOf M S`.

Source: BHMPW, Theorem 1.1, coloop case. -/
theorem iSupIndep_coloopDecomposition (hic : M.IsColoop i) (hne : (M.E \ {i}).Nonempty)
    (q : ℕ) : iSupIndep (coloopDecomposition (M := M) (i := i) q) := by
  obtain ⟨r, hr⟩ := exists_eRank_eq_add_one M ⟨i, hic.mem_ground⟩
  rcases le_or_gt q r with hq | hq
  · exact iSupIndep_of_orthogonal (chowDegree M hr) _ (coloopDecomposition (r - q))
      (fun k l hkl x hx y hy => chowDegree_coloopDecomposition_mul hr hkl hx hy)
      (fun k x hx h => eq_zero_of_mem_coloopDecomposition hic hne hr hq k hx h)
  · refine iSupIndep_of_orthogonal (chowDegree M hr) _ (coloopDecomposition q)
      (fun k l hkl x hx y hy => chowDegree_coloopDecomposition_mul hr hkl hx hy)
      (fun k x hx _ => ?_)
    have := coloopDecomposition_le_gradedPiece q k hx
    rwa [gradedPiece_eq_bot M hr hq, Submodule.mem_bot] at this

omit [M.Loopless] in
/-- **The semi-small decomposition, `i` a coloop: spanning**: for a finite matroid $M$ with ground
set $E$, if `i` is a coloop of $M$, then for every $q$,
$A^q(M)_{\mathbb{R}} = \theta_i(A^q(M \setminus \{i\})_{\mathbb{R}}) +$
$x_{E \setminus \{i\}}\,\theta_i(A^{q-1}(M \setminus \{i\})_{\mathbb{R}}) +$
$\sum_{F \in S_i} x_{F \cup \{i\}}\,\theta_i(A^{q-1}(M \setminus \{i\})_{\mathbb{R}})$, where
$\theta_i$ is the deletion pullback `deletionPullback M i`, the sum runs over the set $S_i$ =
`deletionFlats M i`, the terms with $q - 1$ are zero for $q = 0$, $A^k(N)_{\mathbb{R}}$ is the
degree-$k$ piece `gradedPiece N k` of the Chow ring of a matroid $N$, and $x_S$ is `xOf M S`.

Source: BHMPW, Theorem 1.1, coloop case. -/
theorem iSup_coloopDecomposition (hic : M.IsColoop i) (q : ℕ) :
    ⨆ k, coloopDecomposition (M := M) (i := i) q k = gradedPiece M q :=
  le_antisymm (iSup_le (coloopDecomposition_le_gradedPiece q))
    (gradedPiece_le_iSup_coloopDecomposition hic.mem_ground q)

end Decomposition

end MathlibExt.Combinatorics.Matroid.Chow
