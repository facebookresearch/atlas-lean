/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Dynamics.HalmosGenericWeakMixing.Defs
public import MathlibExt.MeasureTheory.Measure.Atomless

/-!
# Approximating an automorphism by a permutation of a partition

Given finitely many measurable sets, every automorphism of an atomless probability space moves
them, up to small error, as a permutation of the cells of a partition into cells of equal
measure.
-/

@[expose] public section

-- The frozen namespace of the wanted statement repeats `Dynamics`.
set_option linter.dupNamespace false

namespace MathlibExt.Dynamics.HalmosGenericWeakMixingWanted
namespace Dynamics
namespace HalmosGenericWeakMixingProblem

open MeasureTheory Filter Topology
open scoped symmDiff ENNReal Finset

variable {X : Type*} [MeasurableSpace X]

/-! ### Matching two labelings by a permutation -/

-- The elements `t` with `t ∈ F (f t)`, regrouped by the value of `f`.
private def fiberSigmaEquiv {α β : Type*} (f : α → β) (F : β → Finset α)
    (hF : ∀ x, ∀ t ∈ F x, f t = x) : {t // t ∈ F (f t)} ≃ Σ x, {t // t ∈ F x} where
  toFun t := ⟨f t.1, ⟨t.1, t.2⟩⟩
  invFun s := ⟨s.2.1, by rw [hF s.1 s.2.1 s.2.2]; exact s.2.2⟩
  left_inv _ := rfl
  right_inv := by
    rintro ⟨x, ⟨t, ht⟩⟩
    obtain rfl := hF x t ht
    rfl

-- Two labelings `a` and `b` of a finite set can be matched by a permutation `σ` so that
-- `b (σ t) = a t` for all but `∑ x, (#a⁻¹{x} - min #a⁻¹{x} #b⁻¹{x})` elements `t`.
private theorem exists_perm_card_mismatch {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq β] (a b : α → β) :
    ∃ σ : Equiv.Perm α, #{t | a t ≠ b (σ t)} +
      ∑ x, min #{t | a t = x} #{t | b t = x} ≤ Fintype.card α := by
  classical
  have hA : ∀ x, ∃ s ⊆ ({t | a t = x} : Finset α),
      #s = min #{t | a t = x} #{t | b t = x} :=
    fun x => Finset.exists_subset_card_eq (min_le_left _ _)
  have hB : ∀ x, ∃ s ⊆ ({t | b t = x} : Finset α),
      #s = min #{t | a t = x} #{t | b t = x} :=
    fun x => Finset.exists_subset_card_eq (min_le_right _ _)
  choose As hAs hAc using hA
  choose Bs hBs hBc using hB
  have hAx : ∀ x, ∀ t ∈ As x, a t = x := fun x t ht => by simpa using hAs x ht
  have hBx : ∀ x, ∀ t ∈ Bs x, b t = x := fun x t ht => by simpa using hBs x ht
  let e : {t // t ∈ As (a t)} ≃ {t // t ∈ Bs (b t)} :=
    (fiberSigmaEquiv a As hAx).trans ((Equiv.sigmaCongrRight fun x =>
      Finset.equivOfCardEq ((hAc x).trans (hBc x).symm)).trans
        (fiberSigmaEquiv b Bs hBx).symm)
  refine ⟨e.extendSubtype, ?_⟩
  have hcard : #({t | t ∈ As (a t)} : Finset α) = ∑ x, min #{t | a t = x} #{t | b t = x} := by
    rw [← Fintype.card_subtype, Fintype.card_congr (fiberSigmaEquiv a As hAx),
      Fintype.card_sigma]
    simp [hAc]
  have hsub : ({t | a t ≠ b (e.extendSubtype t)} : Finset α) ⊆
      ({t | t ∉ As (a t)} : Finset α) := by
    intro t
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    intro h ht
    apply h
    rw [Equiv.extendSubtype_apply_of_mem e t ht]
    exact (hBx (a t) _ (Finset.equivOfCardEq ((hAc (a t)).trans (hBc (a t)).symm)
      ⟨t, ht⟩).2).symm
  have h1 := Finset.card_le_card hsub
  have h2 := Finset.card_filter_add_card_filter_not (s := Finset.univ)
    (fun t : α => t ∈ As (a t))
  rw [Finset.card_univ] at h2
  omega

/-! ### Carving equal pieces -/

-- Carve `n` disjoint measurable pieces of measure `δ` out of a set of measure at least `n δ`.
private theorem exists_pieces {m : Measure X} [IsFiniteMeasure m] (hA : IsAtomless m)
    (δ : ℝ≥0∞) (n : ℕ) {C : Set X} (hC : MeasurableSet C) (hn : (n : ℝ≥0∞) * δ ≤ m C) :
    ∃ D : Fin n → Set X, (∀ s, MeasurableSet (D s)) ∧ (∀ s, D s ⊆ C) ∧
      Pairwise (Function.onFun Disjoint D) ∧ ∀ s, m (D s) = δ := by
  obtain ⟨D, hDC, hDm, hDμ, hDd⟩ := isAtomless_exists_disjoint_subsets hA n hC hn
  exact ⟨D, hDm, hDC, hDd, hDμ⟩

-- Given finitely many measurable cells `χ ⁻¹' {j}` covering `X`, partition `X` into `L` measurable
-- pieces of measure `1 / L`. Each piece of type `some j` lies in the cell of `j`, and the pieces
-- of type `none` lie in a set `R` of measure at most `#J / L`.
private theorem exists_partition_cells {m : Measure X} [IsProbabilityMeasure m]
    (hA : IsAtomless m) {J : Type*} [Fintype J] (χ : X → J)
    (hχ : ∀ j, MeasurableSet (χ ⁻¹' {j})) {L : ℕ} (hL : 0 < L) :
    ∃ G : Fin L → Set X, (∀ t, MeasurableSet (G t)) ∧ Pairwise (Function.onFun Disjoint G) ∧
      (⋃ t, G t) = Set.univ ∧ (∀ t, m (G t) = (L : ℝ≥0∞)⁻¹) ∧
      ∃ τ : Fin L → Option J, ∃ R : Set X, m R ≤ Fintype.card J * (L : ℝ≥0∞)⁻¹ ∧
        ∀ t, ∀ x ∈ G t, (τ t = none → x ∈ R) ∧ ∀ j, τ t = some j → χ x = j := by
  classical
  set δ : ℝ≥0∞ := (L : ℝ≥0∞)⁻¹ with hδ
  have hL0 : (L : ℝ≥0∞) ≠ 0 := by exact_mod_cast hL.ne'
  have hδ0 : δ ≠ 0 := ENNReal.inv_ne_zero.2 (ENNReal.natCast_ne_top L)
  have hδt : δ ≠ ⊤ := ENNReal.inv_ne_top.2 hL0
  have hLδ : (L : ℝ≥0∞) * δ = 1 := ENNReal.mul_inv_cancel hL0 (ENNReal.natCast_ne_top L)
  have hnδ : ∀ n : ℕ, (n : ℝ≥0∞) * δ ≠ ⊤ := fun n =>
    ENNReal.mul_ne_top (ENNReal.natCast_ne_top n) hδt
  -- `k j` is the number of whole pieces carved out of the cell of `j`.
  have hex : ∀ j, ∃ k : ℕ, m (χ ⁻¹' {j}) ≤ ((k + 1 : ℕ) : ℝ≥0∞) * δ := fun j =>
    ⟨L, prob_le_one.trans (hLδ.symm.le.trans (by gcongr; exact_mod_cast Nat.le_succ L))⟩
  obtain ⟨k, hk1, hk2⟩ : ∃ k : J → ℕ, (∀ j, m (χ ⁻¹' {j}) ≤ ((k j + 1 : ℕ) : ℝ≥0∞) * δ) ∧
      ∀ j, 0 < k j → (k j : ℝ≥0∞) * δ < m (χ ⁻¹' {j}) := by
    refine ⟨fun j => Nat.find (hex j), fun j => Nat.find_spec (hex j), fun j hj => ?_⟩
    replace hj : 0 < Nat.find (hex j) := hj
    change (Nat.find (hex j) : ℝ≥0∞) * δ < _
    have h := Nat.find_min (hex j) (Nat.sub_lt hj one_pos)
    have h1 : Nat.find (hex j) - 1 + 1 = Nat.find (hex j) := by omega
    rwa [not_le, h1] at h
  have hk3 : ∀ j, (k j : ℝ≥0∞) * δ ≤ m (χ ⁻¹' {j}) := fun j => by
    rcases Nat.eq_zero_or_pos (k j) with h | h
    · simp [h]
    · exact (hk2 j h).le
  choose D hDm hDC hDd hDμ using fun j => exists_pieces hA δ (k j) (hχ j) (hk3 j)
  have hsum : ∑ j, m (χ ⁻¹' {j}) = 1 := by
    rw [sum_measure_preimage_singleton _ fun j _ => hχ j, Finset.coe_univ, Set.preimage_univ,
      measure_univ]
  have hKL : ∑ j, k j < L := by
    by_cases h0 : ∀ j, k j = 0
    · simp [h0, hL]
    simp only [not_forall] at h0
    obtain ⟨j0, hj0⟩ := h0
    have hlt : ∑ j, ((k j : ℝ≥0∞) * δ).toReal < ∑ j, (m (χ ⁻¹' {j})).toReal :=
      Finset.sum_lt_sum (fun j _ => ENNReal.toReal_mono (measure_ne_top _ _) (hk3 j))
        ⟨j0, Finset.mem_univ _, (ENNReal.toReal_lt_toReal (hnδ _) (measure_ne_top _ _)).2
          (hk2 j0 (Nat.pos_of_ne_zero hj0))⟩
    rw [← ENNReal.toReal_sum fun j _ => hnδ _, ← ENNReal.toReal_sum fun j _ => measure_ne_top _ _,
      hsum, ← Finset.sum_mul, ← Nat.cast_sum, ← hLδ,
      ENNReal.toReal_lt_toReal (hnδ _) (hnδ _), ENNReal.mul_lt_mul_iff_left hδ0 hδt] at hlt
    exact_mod_cast hlt
  set U := ⋃ j, ⋃ s, D j s with hU
  have hUm : MeasurableSet U := MeasurableSet.iUnion fun j => MeasurableSet.iUnion (hDm j)
  have hUμ : m U = ((∑ j, k j : ℕ) : ℝ≥0∞) * δ := by
    rw [hU, measure_iUnion ?_ fun j => MeasurableSet.iUnion (hDm j), tsum_fintype]
    · simp_rw [measure_iUnion (hDd _) (hDm _), tsum_fintype, hDμ]
      simp [Finset.sum_mul]
    · intro i j hij
      refine Set.disjoint_iUnion_left.2 fun s => Set.disjoint_iUnion_right.2 fun s' => ?_
      refine Set.disjoint_left.2 fun x hx hx' => hij ?_
      have h1 : χ x = i := hDC i s hx
      have h2 : χ x = j := hDC j s' hx'
      exact h1.symm.trans h2
  obtain ⟨n, hn⟩ : ∃ n, ∑ j, k j + n + 1 = L := ⟨L - ∑ j, k j - 1, by omega⟩
  have hRμ : m Uᶜ = ((n + 1 : ℕ) : ℝ≥0∞) * δ := by
    rw [prob_compl_eq_one_sub hUm, hUμ, ← hLδ, ← hn]
    apply ENNReal.sub_eq_of_eq_add_rev (hnδ _)
    push_cast; ring
  have hnR : (n : ℝ≥0∞) * δ ≤ m Uᶜ := by
    rw [hRμ]; gcongr; exact_mod_cast Nat.le_succ n
  obtain ⟨E, hEm, hER, hEd, hEμ⟩ := exists_pieces hA δ n hUm.compl hnR
  -- The pieces other than the last one.
  let F : (Σ j, Fin (k j)) ⊕ Fin n → Set X := Sum.elim (fun p => D p.1 p.2) E
  have hFm : ∀ y, MeasurableSet (F y) := by
    rintro (⟨j, s⟩ | r)
    · exact hDm j s
    · exact hEm r
  have hFμ : ∀ y, m (F y) = δ := by
    rintro (⟨j, s⟩ | r)
    · exact hDμ j s
    · exact hEμ r
  have hFd : Pairwise (Function.onFun Disjoint F) := by
    rintro (⟨j, s⟩ | r) (⟨j', s'⟩ | r') h
    · simp only [Function.onFun, F, Sum.elim_inl]
      by_cases hj : j = j'
      · subst hj
        exact hDd j fun hs => h (by rw [hs])
      · refine Set.disjoint_left.2 fun x hx hx' => hj ?_
        have h1 : χ x = j := hDC j s hx
        have h2 : χ x = j' := hDC j' s' hx'
        exact h1.symm.trans h2
    · simp only [Function.onFun, F, Sum.elim_inl, Sum.elim_inr]
      exact Set.disjoint_left.2 fun x hx hx' => hER r' hx' (Set.mem_iUnion₂.2 ⟨j, s, hx⟩)
    · simp only [Function.onFun, F, Sum.elim_inl, Sum.elim_inr]
      exact Set.disjoint_left.2 fun x hx hx' => hER r hx (Set.mem_iUnion₂.2 ⟨j', s', hx'⟩)
    · simp only [Function.onFun, F, Sum.elim_inr]
      exact hEd fun hr => h (by rw [hr])
  have hcardF : Fintype.card ((Σ j, Fin (k j)) ⊕ Fin n) = ∑ j, k j + n := by simp
  have hUFμ : m (⋃ y, F y) = ((∑ j, k j + n : ℕ) : ℝ≥0∞) * δ := by
    rw [measure_iUnion hFd hFm, tsum_fintype]
    simp only [hFμ, Finset.sum_const, Finset.card_univ, hcardF, nsmul_eq_mul]
  have hZμ : m (⋃ y, F y)ᶜ = δ := by
    rw [prob_compl_eq_one_sub (MeasurableSet.iUnion hFm), hUFμ, ← hLδ, ← hn]
    apply ENNReal.sub_eq_of_eq_add_rev (hnδ _)
    push_cast; ring
  -- All pieces; the last one, `none`, is the complement of the others.
  let G' : Option ((Σ j, Fin (k j)) ⊕ Fin n) → Set X := fun o => o.elim (⋃ y, F y)ᶜ F
  let τ' : Option ((Σ j, Fin (k j)) ⊕ Fin n) → Option J :=
    fun o => o.elim none (Sum.elim (fun p => some p.1) fun _ => none)
  have hG'm : ∀ o, MeasurableSet (G' o) := by
    rintro (_ | y)
    · exact (MeasurableSet.iUnion hFm).compl
    · exact hFm y
  have hG'μ : ∀ o, m (G' o) = δ := by
    rintro (_ | y)
    · exact hZμ
    · exact hFμ y
  have hG'd : Pairwise (Function.onFun Disjoint G') := by
    rintro (_ | y) (_ | y') h
    · exact absurd rfl h
    · simp only [Function.onFun, G', Option.elim]
      exact Set.disjoint_left.2 fun x hx hx' => hx (Set.mem_iUnion.2 ⟨y', hx'⟩)
    · simp only [Function.onFun, G', Option.elim]
      exact Set.disjoint_left.2 fun x hx hx' => hx' (Set.mem_iUnion.2 ⟨y, hx⟩)
    · exact hFd fun hy => h (by rw [hy])
  have hG'u : (⋃ o, G' o) = Set.univ := by
    refine Set.eq_univ_of_forall fun x => Set.mem_iUnion.2 ?_
    by_cases hx : x ∈ ⋃ y, F y
    · obtain ⟨y, hy⟩ := Set.mem_iUnion.1 hx
      exact ⟨some y, hy⟩
    · exact ⟨none, hx⟩
  have hG'τ : ∀ o, ∀ x ∈ G' o, (τ' o = none → x ∈ Uᶜ) ∧ ∀ j, τ' o = some j → χ x = j := by
    rintro (_ | (⟨j, s⟩ | r)) x hx
    · refine ⟨fun _ hxU => hx ?_, fun j h => by simp [τ'] at h⟩
      obtain ⟨j, s, hxs⟩ := Set.mem_iUnion₂.1 hxU
      exact Set.mem_iUnion.2 ⟨Sum.inl ⟨j, s⟩, hxs⟩
    · refine ⟨fun h => by simp [τ'] at h, fun j' h => ?_⟩
      simp only [τ', Option.elim, Sum.elim_inl, Option.some.injEq] at h
      subst h
      exact hDC j s hx
    · exact ⟨fun _ => hER r hx, fun j h => by simp [τ'] at h⟩
  have hRle : m Uᶜ ≤ Fintype.card J * δ := by
    rw [prob_compl_eq_one_sub hUm, hUμ, tsub_le_iff_right, ← hsum]
    calc ∑ j, m (χ ⁻¹' {j}) ≤ ∑ j, ((k j + 1 : ℕ) : ℝ≥0∞) * δ :=
          Finset.sum_le_sum fun j _ => hk1 j
      _ = Fintype.card J * δ + ((∑ j, k j : ℕ) : ℝ≥0∞) * δ := by
          simp only [Nat.cast_add, Nat.cast_one, add_mul, one_mul, Finset.sum_add_distrib,
            Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Nat.cast_sum, Finset.sum_mul]
          ring
  have hcard : Fintype.card (Option ((Σ j, Fin (k j)) ⊕ Fin n)) = L := by
    rw [Fintype.card_option, hcardF, hn]
  let e := Fintype.equivFinOfCardEq hcard
  refine ⟨fun t => G' (e.symm t), fun t => hG'm _, fun t t' h => hG'd (e.symm.injective.ne h),
    ?_, fun t => hG'μ _, fun t => τ' (e.symm t), Uᶜ, hRle, fun t => hG'τ _⟩
  rw [e.symm.surjective.iUnion_comp G']
  exact hG'u

/-! ### The approximation theorem -/

/-- **Approximation by permutations of equal cells.** Let $m$ be an atomless probability
measure on $X$, $S$ an automorphism of $(X, m)$, $(A_i)_{i \in \iota}$ finitely many measurable
sets and $\varepsilon > 0$. Then for some $L \ge 1$ there are a partition of $X$ into measurable
cells $G_0, \dots, G_{L-1}$ of measure $1/L$ each, a permutation $\sigma$ of the cells and sets
of indices $J_i$ such that
$m\bigl(A_i \mathbin{\triangle} \bigcup_{t \in J_i} G_t\bigr) < \varepsilon$ and
$m\bigl(S(A_i) \mathbin{\triangle} \bigcup_{t \in J_i} G_{\sigma(t)}\bigr) < \varepsilon$
for every $i$. -/
theorem exists_permutation_approx {m : Measure X} [IsProbabilityMeasure m] (hA : IsAtomless m)
    (S : Automorphism m) {ι : Type*} [Finite ι] (A : ι → Set X)
    (hAm : ∀ i, MeasurableSet (A i)) {ε : ℝ} (hε : 0 < ε) :
    ∃ L : ℕ, 0 < L ∧ ∃ G : Fin L → Set X, (∀ t, MeasurableSet (G t)) ∧
      Pairwise (Function.onFun Disjoint G) ∧ (⋃ t, G t) = Set.univ ∧
      (∀ t, m (G t) = (L : ℝ≥0∞)⁻¹) ∧
      ∃ σ : Equiv.Perm (Fin L), ∃ J : ι → Finset (Fin L), ∀ i,
        m (A i ∆ (⋃ t ∈ J i, G t)) < ENNReal.ofReal ε ∧
        m (((S.toEquiv : X → X) '' A i) ∆ (⋃ t ∈ J i, G (σ t))) < ENNReal.ofReal ε := by
  classical
  have := Fintype.ofFinite ι
  -- `φ x` records which of the sets `A i` contain `x`; `ψ y` does the same for `S⁻¹ y`.
  let φ : X → ι → Bool := fun x i => decide (x ∈ A i)
  let ψ : X → ι → Bool := fun y => φ (S.toEquiv.symm y)
  have hφA : ∀ x i, φ x i = true ↔ x ∈ A i := fun x i => by simp [φ]
  have hSA : ∀ i y, y ∈ (S.toEquiv : X → X) '' A i ↔ ψ y i = true := fun i y => by
    rw [MeasurableEquiv.image_eq_preimage_symm, Set.mem_preimage]
    exact (hφA _ i).symm
  have hφ : Measurable φ := measurable_pi_iff.2 fun i => measurable_to_bool (by
    convert hAm i using 1
    ext x
    simp [φ])
  have hψ : Measurable ψ := hφ.comp S.toEquiv.symm.measurable
  let χ : X → (ι → Bool) × (ι → Bool) := fun x => (φ x, ψ x)
  have hχ : ∀ j, MeasurableSet (χ ⁻¹' {j}) := fun j =>
    (hφ.prodMk hψ) (measurableSet_singleton j)
  obtain ⟨p, hp⟩ : ∃ p, Fintype.card (Option (ι → Bool)) = p := ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : ∃ q, Fintype.card ((ι → Bool) × (ι → Bool)) = q := ⟨_, rfl⟩
  obtain ⟨L, hL⟩ := exists_nat_gt (((q + p * q : ℕ) : ℝ) / ε)
  have hL0 : 0 < L := by
    have : (0 : ℝ) ≤ ((q + p * q : ℕ) : ℝ) / ε := by positivity
    exact_mod_cast this.trans_lt hL
  have hLr : (0 : ℝ) < L := by exact_mod_cast hL0
  have hδ0 : (L : ℝ≥0∞)⁻¹ ≠ 0 := ENNReal.inv_ne_zero.2 (ENNReal.natCast_ne_top L)
  have hδt : (L : ℝ≥0∞)⁻¹ ≠ ⊤ := ENNReal.inv_ne_top.2 (by exact_mod_cast hL0.ne')
  have hsmall : ((q + p * q : ℕ) : ℝ≥0∞) * (L : ℝ≥0∞)⁻¹ < ENNReal.ofReal ε := by
    have : ((q + p * q : ℕ) : ℝ≥0∞) * (L : ℝ≥0∞)⁻¹ =
        ENNReal.ofReal (((q + p * q : ℕ) : ℝ) / L) := by
      rw [ENNReal.ofReal_div_of_pos hLr, ENNReal.ofReal_natCast, ENNReal.ofReal_natCast,
        div_eq_mul_inv]
    rw [this, ENNReal.ofReal_lt_ofReal_iff hε, div_lt_iff₀ hLr]
    rw [div_lt_iff₀ hε] at hL
    linarith
  obtain ⟨G, hGm, hGd, hGu, hGμ, τ, R, hR, hGτ⟩ := exists_partition_cells hA χ hχ hL0
  rw [hq] at hR
  -- The `P`-type `a t` and the `Q`-type `b t` of the piece `G t`.
  let a : Fin L → Option (ι → Bool) := fun t => (τ t).map Prod.fst
  let b : Fin L → Option (ι → Bool) := fun t => (τ t).map Prod.snd
  have hcover : ∀ x, ∃ t, x ∈ G t := fun x => Set.mem_iUnion.1 (hGu.symm ▸ Set.mem_univ x)
  have hG : ∀ t, ∀ x ∈ G t, (a t = none ∧ b t = none ∧ x ∈ R) ∨
      (a t = some (φ x) ∧ b t = some (ψ x)) := by
    intro t x hx
    rcases h : τ t with _ | j
    · exact Or.inl ⟨by simp [a, h], by simp [b, h], (hGτ t x hx).1 h⟩
    · obtain rfl := (hGτ t x hx).2 j h
      exact Or.inr ⟨by simp [a, h, χ], by simp [b, h, χ]⟩
  have hab : ∀ t, a t = none ↔ b t = none := fun t => by simp [a, b]
  have hunion : ∀ s : Finset (Fin L), m (⋃ t ∈ s, G t) = (#s : ℝ≥0∞) * (L : ℝ≥0∞)⁻¹ :=
    fun s => by
      rw [measure_biUnion_finset (hGd.set_pairwise _) fun t _ => hGm t]
      simp [hGμ]
  -- Each type occurs at most `q` more often as a `P`-type than as a `Q`-type.
  have hcount : ∀ x, #{t | a t = x} ≤ #{t | b t = x} + q := by
    rintro (_ | v)
    · have : (Finset.univ.filter fun t => a t = none) =
          Finset.univ.filter fun t => b t = none :=
        Finset.filter_congr fun t _ => hab t
      rw [this]
      omega
    · have h1 : (#{t | a t = some v} : ℝ≥0∞) * (L : ℝ≥0∞)⁻¹ ≤
          ((#{t | b t = some v} + q : ℕ) : ℝ≥0∞) * (L : ℝ≥0∞)⁻¹ := by
        rw [← hunion]
        calc m (⋃ t ∈ ({t | a t = some v} : Finset (Fin L)), G t) ≤ m (φ ⁻¹' {v}) := by
              refine measure_mono fun x hx => ?_
              obtain ⟨t, ht, hxt⟩ := Set.mem_iUnion₂.1 hx
              have ht' : a t = some v := (Finset.mem_filter.1 ht).2
              rcases hG t x hxt with ⟨h, -, -⟩ | ⟨h, -⟩
              · rw [ht'] at h
                exact absurd h (by simp)
              · rw [ht', Option.some.injEq] at h
                exact h.symm
          _ = m (ψ ⁻¹' {v}) := (S.symm.measure_preimage (φ ⁻¹' {v})).symm
          _ ≤ m ((⋃ t ∈ ({t | b t = some v} : Finset (Fin L)), G t) ∪ R) := by
              refine measure_mono fun y hy => ?_
              have hy' : ψ y = v := hy
              obtain ⟨t, ht⟩ := hcover y
              rcases hG t y ht with ⟨-, -, h⟩ | ⟨-, h⟩
              · exact Or.inr h
              · exact Or.inl (Set.mem_iUnion₂.2
                  ⟨t, Finset.mem_filter.2 ⟨Finset.mem_univ _, h.trans (by rw [hy'])⟩, ht⟩)
          _ ≤ m (⋃ t ∈ ({t | b t = some v} : Finset (Fin L)), G t) + m R :=
              measure_union_le _ _
          _ ≤ (#{t | b t = some v} : ℝ≥0∞) * (L : ℝ≥0∞)⁻¹ + q * (L : ℝ≥0∞)⁻¹ := by
              rw [hunion]
              exact add_le_add le_rfl hR
          _ = _ := by push_cast; ring
      rw [ENNReal.mul_le_mul_iff_left hδ0 hδt] at h1
      exact_mod_cast h1
  obtain ⟨σ, hσ⟩ := exists_perm_card_mismatch a b
  have hM : #{t | a t ≠ b (σ t)} ≤ p * q := by
    have hLsum := Finset.card_eq_sum_card_fiberwise (f := a) (s := Finset.univ)
      (t := Finset.univ) fun _ _ => Finset.mem_coe.2 (Finset.mem_univ _)
    rw [Finset.card_univ, Fintype.card_fin] at hLsum
    have h2 : ∑ x, #{t | a t = x} ≤ ∑ x, (min #{t | a t = x} #{t | b t = x} + q) :=
      Finset.sum_le_sum fun x _ => by have := hcount x; omega
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, hp, smul_eq_mul] at h2
    rw [Fintype.card_fin] at hσ
    omega
  let J : ι → Finset (Fin L) := fun i => {t | ∃ v, a t = some v ∧ v i = true}
  refine ⟨L, hL0, G, hGm, hGd, hGu, hGμ, σ, J, fun i => ⟨?_, ?_⟩⟩
  · calc m (A i ∆ ⋃ t ∈ J i, G t) ≤ m R := measure_mono ?_
      _ ≤ q * (L : ℝ≥0∞)⁻¹ := hR
      _ ≤ ((q + p * q : ℕ) : ℝ≥0∞) * (L : ℝ≥0∞)⁻¹ := by
          gcongr; exact_mod_cast Nat.le_add_right q (p * q)
      _ < ENNReal.ofReal ε := hsmall
    intro x hx
    rcases Set.mem_symmDiff.1 hx with ⟨hxA, hxU⟩ | ⟨hxU, hxA⟩
    · obtain ⟨t, ht⟩ := hcover x
      rcases hG t x ht with ⟨-, -, h⟩ | ⟨h, -⟩
      · exact h
      · exact absurd (Set.mem_iUnion₂.2 ⟨t, Finset.mem_filter.2
          ⟨Finset.mem_univ _, φ x, h, (hφA x i).2 hxA⟩, ht⟩) hxU
    · obtain ⟨t, ht, hxt⟩ := Set.mem_iUnion₂.1 hxU
      obtain ⟨v, hv, hvi⟩ := (Finset.mem_filter.1 ht).2
      rcases hG t x hxt with ⟨h, -, -⟩ | ⟨h, -⟩
      · rw [hv] at h
        exact absurd h (by simp)
      · rw [hv, Option.some.injEq] at h
        subst h
        exact absurd ((hφA x i).1 hvi) hxA
  · let M : Finset (Fin L) := {t | a t ≠ b (σ t)}
    calc m (((S.toEquiv : X → X) '' A i) ∆ ⋃ t ∈ J i, G (σ t))
        ≤ m (R ∪ ⋃ t ∈ M, G (σ t)) := measure_mono ?_
      _ ≤ m R + ∑ t ∈ M, m (G (σ t)) :=
          (measure_union_le _ _).trans (add_le_add le_rfl (measure_biUnion_finset_le _ _))
      _ ≤ q * (L : ℝ≥0∞)⁻¹ + ((p * q : ℕ) : ℝ≥0∞) * (L : ℝ≥0∞)⁻¹ := by
          simp only [hGμ, Finset.sum_const, nsmul_eq_mul]
          exact add_le_add hR (by gcongr)
      _ = ((q + p * q : ℕ) : ℝ≥0∞) * (L : ℝ≥0∞)⁻¹ := by push_cast; ring
      _ < ENNReal.ofReal ε := hsmall
    intro y hy
    rcases Set.mem_symmDiff.1 hy with ⟨hyS, hyU⟩ | ⟨hyU, hyS⟩
    · obtain ⟨s, hs⟩ := hcover y
      have hs' : y ∈ G (σ (σ.symm s)) := by rwa [Equiv.apply_symm_apply]
      rcases hG s y hs with ⟨-, -, h⟩ | ⟨-, h⟩
      · exact Or.inl h
      · refine Or.inr (Set.mem_iUnion₂.2 ⟨σ.symm s, Finset.mem_filter.2
          ⟨Finset.mem_univ _, fun hab => hyU ?_⟩, hs'⟩)
        rw [Equiv.apply_symm_apply] at hab
        exact Set.mem_iUnion₂.2 ⟨σ.symm s, Finset.mem_filter.2
          ⟨Finset.mem_univ _, ψ y, hab.trans h, (hSA i y).1 hyS⟩, hs'⟩
    · obtain ⟨t, ht, hyt⟩ := Set.mem_iUnion₂.1 hyU
      obtain ⟨v, hv, hvi⟩ := (Finset.mem_filter.1 ht).2
      by_cases hab : a t = b (σ t)
      · rcases hG (σ t) y hyt with ⟨-, h, -⟩ | ⟨-, h⟩
        · rw [← hab, hv] at h
          exact absurd h (by simp)
        · rw [← hab, hv, Option.some.injEq] at h
          subst h
          exact absurd ((hSA i y).2 hvi) hyS
      · exact Or.inr (Set.mem_iUnion₂.2 ⟨t, Finset.mem_filter.2 ⟨Finset.mem_univ _, hab⟩, hyt⟩)

end HalmosGenericWeakMixingProblem
end Dynamics

end MathlibExt.Dynamics.HalmosGenericWeakMixingWanted
