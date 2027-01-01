/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.GroupTheory.FreeGroup.Basic
public import MathlibExt.GroupTheory.FixedSubgroupEachRankBound.Internal.Gates
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Fintype.Sigma
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Topology.Instances.Real.Lemmas
import MathlibExt.GroupTheory.FixedSubgroupEachRankBound.Internal.OrbitCount

/-!
# The least stretch is attained

Every automorphism of a free group of positive finite rank has a representative with finitely many
orbits of edges, at least one, which stretches every edge at most by the least possible factor, for
suitable positive lengths.
-/

namespace MetaMathlibExt.FreeSplitting.Internal

open Finset

-- If a finite nonnegative matrix stretches a positive vector at most by the factor `c ≥ 0`, then
-- for every `c' > c` its transpose stretches some positive vector at most by the factor `c'`.
private theorem exists_dual {J : Type} [Fintype J] (M : J → J → ℝ) (hM : ∀ j i, 0 ≤ M j i)
    {l : J → ℝ} (hl : ∀ j, 0 < l j) {c c' : ℝ} (hc : 0 ≤ c) (hcc : c < c')
    (h : ∀ j, ∑ i, M j i * l i ≤ c * l j) :
    ∃ w : J → ℝ, (∀ j, 0 < w j) ∧ ∀ i, ∑ j, w j * M j i ≤ c' * w i := by
  classical
  have hc' : 0 < c' := hc.trans_lt hcc
  let v : ℕ → J → ℝ := fun k => k.rec (fun _ => 1) fun _ u i => ∑ j, u j * M j i
  have hv0 : ∀ i, v 0 i = 1 := fun _ => rfl
  have hv1 : ∀ k i, v (k + 1) i = ∑ j, v k j * M j i := fun _ _ => rfl
  have hvn : ∀ k i, 0 ≤ v k i := by
    intro k
    induction k with
    | zero => intro i; rw [hv0]; exact zero_le_one
    | succ k ih => intro i; rw [hv1]; exact sum_nonneg fun j _ => mul_nonneg (ih j) (hM j i)
  have hbd : ∀ k, ∑ i, v k i * l i ≤ c ^ k * ∑ i, l i := by
    intro k
    induction k with
    | zero => simp [hv0]
    | succ k ih =>
      calc ∑ i, v (k + 1) i * l i = ∑ j, v k j * ∑ i, M j i * l i := by
            simp only [hv1, sum_mul, mul_sum]
            rw [sum_comm]
            exact sum_congr rfl fun j _ => sum_congr rfl fun i _ => by ring
        _ ≤ ∑ j, v k j * (c * l j) := sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (h j)
            (hvn k j)
        _ = c * ∑ j, v k j * l j := by rw [mul_sum]; exact sum_congr rfl fun j _ => by ring
        _ ≤ c * (c ^ k * ∑ i, l i) := mul_le_mul_of_nonneg_left ih hc
        _ = c ^ (k + 1) * ∑ i, l i := by ring
  -- for large `k` the vector `v k` is small compared with `c' ^ k`
  obtain ⟨m, hm0, hm⟩ : ∃ m, 0 < m ∧ ∀ i, m * v 0 i ≤ l i := by
    rcases isEmpty_or_nonempty J with hJ | hJ
    · exact ⟨1, one_pos, fun i => (hJ.false i).elim⟩
    · obtain ⟨i, -, hi⟩ := exists_min_image (univ : Finset J) l univ_nonempty
      exact ⟨l i, hl i, fun j => by rw [hv0, mul_one]; exact hi j (mem_univ j)⟩
  have hS : 0 ≤ ∑ i, l i := sum_nonneg fun i _ => (hl i).le
  obtain ⟨K, hK⟩ : ∃ K : ℕ, (c / c') ^ (K + 1) < m / (∑ i, l i + 1) := by
    obtain ⟨K, hK⟩ := exists_pow_lt_of_lt_one (div_pos hm0 (by linarith) :
      0 < m / (∑ i, l i + 1)) ((div_lt_one hc').2 hcc)
    exact ⟨K, lt_of_le_of_lt (pow_le_pow_of_le_one (div_nonneg hc hc'.le)
      ((div_lt_one hc').2 hcc).le (Nat.le_succ K)) hK⟩
  have hvK : ∀ i, v (K + 1) i ≤ c' ^ (K + 1) := by
    intro i
    have h1 : v (K + 1) i * m ≤ c ^ (K + 1) * ∑ i, l i := by
      refine le_trans ?_ (hbd (K + 1))
      refine le_trans (mul_le_mul_of_nonneg_left (by simpa [hv0] using hm i) (hvn (K + 1) i)) ?_
      exact single_le_sum (f := fun i => v (K + 1) i * l i)
        (fun j _ => mul_nonneg (hvn (K + 1) j) (hl j).le) (mem_univ i)
    rw [div_pow, div_lt_div_iff₀ (pow_pos hc' (K + 1)) (by linarith)] at hK
    have h2 : v (K + 1) i * m ≤ c' ^ (K + 1) * m := by
      refine h1.trans ?_
      have : c ^ (K + 1) * ∑ i, l i ≤ c ^ (K + 1) * (∑ i, l i + 1) :=
        mul_le_mul_of_nonneg_left (by linarith) (pow_nonneg hc (K + 1))
      linarith
    exact le_of_mul_le_mul_right h2 hm0
  refine ⟨fun i => ∑ k ∈ range (K + 1), v k i / c' ^ k, fun i => ?_, fun i => ?_⟩
  · refine lt_of_lt_of_le one_pos ?_
    have := single_le_sum (f := fun k => v k i / c' ^ k)
      (fun k _ => div_nonneg (hvn k i) (pow_pos hc' k).le) (mem_range.2 (Nat.succ_pos K))
    simpa [hv0] using this
  · have h1 : ∑ j, (∑ k ∈ range (K + 1), v k j / c' ^ k) * M j i =
        ∑ k ∈ range (K + 1), v (k + 1) i / c' ^ k := by
      simp only [sum_mul, hv1, sum_div]
      rw [sum_comm]
      exact sum_congr rfl fun k _ => sum_congr rfl fun j _ => by ring
    have h2 : ∀ k, v (k + 1) i / c' ^ k = c' * (v (k + 1) i / c' ^ (k + 1)) := by
      intro k; field_simp; ring
    rw [h1]
    simp only [h2]
    rw [← mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ hc'.le
    have h3 := sum_range_succ (fun k => v k i / c' ^ k) (K + 1)
    rw [sum_range_succ' (fun k => v k i / c' ^ k) (K + 1)] at h3
    have h4 : v (K + 1) i / c' ^ (K + 1) ≤ 1 := (div_le_one (pow_pos hc' _)).2 (hvK i)
    have h5 : v 0 i / c' ^ 0 = 1 := by rw [hv0]; simp
    rw [h5] at h3
    linarith

namespace Rep

variable {G : Type} [Group G] {α : G ≃* G} {J : Type}

-- The number of edges of the orbit `i` in the image of an edge of the orbit `j`.
private noncomputable def cr (r : Rep α J) (j i : J) : ℕ :=
  {g : G | (g, i) ∈ r.T.sep (r.f (r.T.o j)) (r.f (r.T.t j))}.ncard

private theorem fibre_finite {V : Type} [MulAction G V] (T : Tree G V J) (x y : V) (i : J) :
    {g : G | (g, i) ∈ T.sep x y}.Finite :=
  Set.Finite.of_finite_image (f := fun g => (g, i)) ((T.sep_finite x y).subset (by
    rintro _ ⟨g, hg, rfl⟩; exact hg)) fun a _ b _ h => congrArg Prod.fst h

-- The number of edges of the orbit `i` in the image of an edge depends only on the orbit of this
-- edge.
private theorem ncard_joins (r : Rep α J) {e : G × J} {x y : r.V} (h : r.T.Joins e x y) (i : J) :
    {g : G | (g, i) ∈ r.T.sep (r.f x) (r.f y)}.ncard = r.cr e.2 i := by
  have h1 : {g : G | (g, i) ∈ r.T.sep (r.f x) (r.f y)} = (α e.1 * ·) ''
      {g : G | (g, i) ∈ r.T.sep (r.f (r.T.o e.2)) (r.f (r.T.t e.2))} := by
    ext g
    rw [Set.mem_ofPred_eq, r.f_joins h, Tree.mem_sep_smul]
    constructor
    · intro hg
      exact ⟨(α e.1)⁻¹ * g, hg, by simp⟩
    · rintro ⟨g', hg', rfl⟩
      simpa using hg'
  rw [h1, Set.ncard_image_of_injective _ (mul_right_injective _)]
  rfl

private theorem cr_ne_zero (r : Rep α J) {j i : J} : r.cr j i ≠ 0 ↔ r.Crosses j i := by
  unfold cr Crosses
  rw [Ne, Set.ncard_eq_zero (fibre_finite r.T _ _ _), ← Ne, ← Set.nonempty_iff_ne_empty]
  rfl

private theorem stretch_eq_sum [Fintype J] (r : Rep α J) (l : J → ℝ) (j : J) :
    r.stretch l j = ∑ i, (r.cr j i : ℝ) * l i := by
  classical
  unfold stretch Tree.len
  rw [← sum_fiberwise_of_maps_to (t := univ) (g := Prod.snd) fun _ _ => mem_univ _]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_congr rfl (g := fun _ => l i) fun e he => by rw [(mem_filter.1 he).2], sum_const,
    nsmul_eq_mul]
  congr 2
  unfold cr
  rw [Set.ncard_eq_toFinset_card _ (fibre_finite r.T _ _ _)]
  refine card_bij (fun e _ => e.1) ?_ ?_ ?_
  · rintro ⟨g, i'⟩ he
    obtain ⟨h1, h2⟩ := mem_filter.1 he
    have h2 : i' = i := h2
    subst h2
    simpa using h1
  · rintro ⟨g, i'⟩ he ⟨g', i''⟩ he' h
    have h1 : i' = i := (mem_filter.1 he).2
    have h2 : i'' = i := (mem_filter.1 he').2
    rw [h1, h2, show g = g' from h]
  · intro g hg
    exact ⟨(g, i), mem_filter.2 ⟨by simpa using hg, rfl⟩, rfl⟩

end Rep

section Smoothing

variable {G : Type} [Group G]

-- The automorphism has a representative with at least one and at most `N` orbits of edges, and
-- positive weights `w` of these orbits with `∑ j, w j * r.cr j i ≤ c * w i` for every `i`, where
-- `r.cr j i` is the number of edges of the orbit `i` in the image of an edge of the orbit `j`.
private def HasW (α : G ≃* G) (N : ℕ) (c : ℝ) : Prop :=
  ∃ (J : Type) (_ : Fintype J) (_ : Nonempty J) (r : Rep α J) (w : J → ℝ),
    Fintype.card J ≤ N ∧ (∀ j, 0 < w j) ∧ ∀ i, ∑ j, w j * (r.cr j i : ℝ) ≤ c * w i

private theorem HasRep.nonneg {α : G ≃* G} {N : ℕ} {c : ℝ} (h : HasRep α N c) : 0 ≤ c := by
  obtain ⟨J, _, ⟨j⟩, r, l, -, hl, h⟩ := h
  have h1 : 0 ≤ c * l j := (Tree.len_nonneg _ (fun j => (hl j).le) _ _).trans (h j)
  by_contra hc
  exact absurd h1 (not_le.2 (mul_neg_of_neg_of_pos (not_le.1 hc) (hl j)))

private theorem HasRep.hasW {α : G ≃* G} {N : ℕ} {c c' : ℝ} (h : HasRep α N c) (hc : c < c') :
    HasW α N c' := by
  have h0 := h.nonneg
  obtain ⟨J, _, _, r, l, hN, hl, h⟩ := h
  obtain ⟨w, hw, h1⟩ := exists_dual (fun j i => (r.cr j i : ℝ)) (fun _ _ => Nat.cast_nonneg _) hl h0
    hc fun j => by rw [← r.stretch_eq_sum]; exact h j
  exact ⟨J, inferInstance, inferInstance, r, w, hN, hw, h1⟩

private theorem HasW.hasRep {α : G ≃* G} {N : ℕ} {c c' : ℝ} (h : HasW α N c) (h0 : 0 ≤ c)
    (hc : c < c') : HasRep α N c' := by
  obtain ⟨J, _, _, r, w, hN, hw, h⟩ := h
  obtain ⟨l, hl, h1⟩ := exists_dual (fun i j => (r.cr j i : ℝ)) (fun _ _ => Nat.cast_nonneg _) hw h0
    hc fun i => by
      refine le_trans (le_of_eq ?_) (h i)
      exact sum_congr rfl fun j _ => mul_comm _ _
  refine ⟨J, inferInstance, inferInstance, r, l, hN, hl, fun j => ?_⟩
  rw [r.stretch_eq_sum]
  refine le_trans (le_of_eq ?_) (h1 j)
  exact sum_congr rfl fun j _ => mul_comm _ _

-- If `3 * n ≤ N` and `1 ≤ N`, then `HasW α (N + 1) c` implies `HasW α N c`.
private theorem HasW.smooth {n N : ℕ} {α : FreeGroup (Fin n) ≃* FreeGroup (Fin n)} {c : ℝ}
    (hN : 3 * n ≤ N) (hN1 : 1 ≤ N) (h : HasW α (N + 1) c) : HasW α N c := by
  classical
  obtain ⟨J, _, _, r, w, hcard, hw, h⟩ := h
  by_cases hJ : Fintype.card J ≤ N
  · exact ⟨J, inferInstance, inferInstance, r, w, hJ, hw, h⟩
  have hJ2 : 1 < Fintype.card J := by omega
  -- a vertex with trivial stabiliser and at most two edges
  obtain ⟨v, hv, hno⟩ : ∃ v : r.V, (∀ g : FreeGroup (Fin n), g • v = v → g = 1) ∧
      ¬ ∃ e : Fin 3 → FreeGroup (Fin n) × J, Function.Injective e ∧ ∀ i, r.T.At (e i) v := by
    by_contra hcon
    push Not at hcon
    refine hJ ((card_le_of_natural r.T fun v hv => ?_).trans hN)
    obtain ⟨e, h1, h2⟩ := hcon v hv
    exact ⟨e, h1, h2⟩
  have h3 : ∀ a b c' : FreeGroup (Fin n) × J, r.T.At a v → r.T.At b v → r.T.At c' v → a ≠ b →
      c' = a ∨ c' = b := by
    intro a b c' ha hb hc' hab
    by_contra hcon
    push Not at hcon
    refine hno ⟨![a, b, c'], ?_, ?_⟩
    · intro i j hij
      fin_cases i <;> fin_cases j <;> simp_all
    · intro i
      fin_cases i <;> simpa
  obtain ⟨b, hb, hbw, hbu⟩ : ∃ b, r.T.At b v ∧ (∀ a, r.T.At a v → a ≠ b → w a.2 ≤ w b.2) ∧
      ∀ a a', r.T.At a v → r.T.At a' v → a ≠ b → a' ≠ b → a = a' := by
    obtain ⟨e₁, he₁⟩ := r.T.exists_at v
    by_cases h4 : ∃ e₂, r.T.At e₂ v ∧ e₂ ≠ e₁
    · obtain ⟨e₂, he₂, hne⟩ := h4
      have key : ∀ x y, r.T.At x v → r.T.At y v → x ≠ y → w y.2 ≤ w x.2 → ∃ b, r.T.At b v ∧
          (∀ a, r.T.At a v → a ≠ b → w a.2 ≤ w b.2) ∧
          ∀ a a', r.T.At a v → r.T.At a' v → a ≠ b → a' ≠ b → a = a' := by
        intro x y hx hy hxy hle
        refine ⟨x, hx, fun a ha hne => ?_, fun a a' ha ha' hne hne' => ?_⟩
        · rw [(h3 x y a hx hy ha hxy).resolve_left hne]; exact hle
        · rw [(h3 x y a hx hy ha hxy).resolve_left hne,
            (h3 x y a' hx hy ha' hxy).resolve_left hne']
      rcases le_total (w e₁.2) (w e₂.2) with h5 | h5
      · exact key e₂ e₁ he₂ he₁ hne h5
      · exact key e₁ e₂ he₁ he₂ hne.symm h5
    · push Not at h4
      exact ⟨e₁, he₁, fun a ha hne => absurd (h4 a ha) hne,
        fun a a' ha ha' hne => absurd (h4 a ha) hne⟩
  obtain ⟨y, hy⟩ := hb.exists_joins
  -- the other end of `b` is in another orbit
  have hyv : ¬ ∃ g : FreeGroup (Fin n), y = g • v := by
    rintro ⟨g₀, rfl⟩
    have hb' := hy.symm.smul g₀⁻¹
    rw [inv_smul_smul] at hb'
    have hbne : ((g₀⁻¹ * b.1, b.2) : FreeGroup (Fin n) × J) ≠ b := by
      intro h4
      have h5 : g₀ = 1 := by simpa using congrArg Prod.fst h4
      exact hy.ne (by rw [h5, one_smul])
    have hall : ∀ x : r.V, ∃ g : FreeGroup (Fin n), x = g • v := by
      intro x
      refine r.T.conn' (fun x => ∃ g : FreeGroup (Fin n), x = g • v) ?_ (x := v)
        ⟨1, (one_smul _ _).symm⟩
      have main : ∀ e x x', r.T.Joins e x x' → (∃ g : FreeGroup (Fin n), x = g • v) →
          ∃ g : FreeGroup (Fin n), x' = g • v := by
        rintro e x x' hj ⟨g, rfl⟩
        have h4 := hj.smul g⁻¹
        rw [inv_smul_smul] at h4
        by_cases h5 : ((g⁻¹ * e.1, e.2) : FreeGroup (Fin n) × J) = b
        · rw [h5] at h4
          exact ⟨g * g₀, by rw [mul_smul, ← h4.right_unique hy, smul_inv_smul]⟩
        · have h6 := hbu _ _ h4.at_left hb'.at_left h5 hbne
          rw [h6] at h4
          exact ⟨g * g₀⁻¹, by rw [mul_smul, ← h4.right_unique hb', smul_inv_smul]⟩
      exact fun e => ⟨main e _ _ (Or.inl ⟨rfl, rfl⟩), main e _ _ (Or.inr ⟨rfl, rfl⟩)⟩
    have h4 : ∀ j, j = b.2 := by
      intro j
      obtain ⟨g, hg⟩ := hall (r.T.o j)
      have h5 : r.T.At (g⁻¹, j) v := Or.inl (by
        change g⁻¹ • r.T.o j = v
        rw [hg, inv_smul_smul])
      by_cases h6 : ((g⁻¹, j) : FreeGroup (Fin n) × J) = b
      · rw [← h6]
      · have h7 := hbu _ _ h5 hb'.at_left h6 hbne
        exact congrArg Prod.snd h7
    have : Fintype.card J ≤ 1 := Fintype.card_le_one_iff.2 fun j j' => (h4 j).trans (h4 j').symm
    omega
  -- move the image of `v`
  let r₁ : Rep α J := Rep.slide r v (r.f y) hv
  have hf₁v : ∀ x, x = v → r₁.f x = r.f y := by
    rintro x rfl
    have := Rep.slide_f_orbit r x (r.f y) hv 1
    rwa [one_smul, map_one, one_smul] at this
  have hf₁ : ∀ x, (¬ ∃ g : FreeGroup (Fin n), x = g • v) → r₁.f x = r.f x := fun x hx =>
    Rep.slide_f_other r v (r.f y) hv hx
  have F1 : ∀ i, r₁.cr b.2 i = 0 := by
    intro i
    rw [← Rep.ncard_joins r₁ (e := b) (x := v) (y := y) hy, hf₁v v rfl, hf₁ y hyv]
    refine (congrArg Set.ncard (Set.eq_empty_of_forall_notMem fun g hg => ?_)).trans
      (Set.ncard_empty _)
    have h4 : (g, i) ∈ r.T.sep (r.f y) (r.f y) := hg
    rw [Tree.sep_self] at h4
    exact h4
  have F2 : ∀ j, (¬ ∃ g, r.T.At (g, j) v) → ∀ i, r₁.cr j i = r.cr j i := by
    intro j hj i
    unfold Rep.cr
    have ho : ¬ ∃ g : FreeGroup (Fin n), r.T.o j = g • v := by
      rintro ⟨g, hg⟩
      exact hj ⟨g⁻¹, Or.inl (by change g⁻¹ • r.T.o j = v; rw [hg, inv_smul_smul])⟩
    have ht : ¬ ∃ g : FreeGroup (Fin n), r.T.t j = g • v := by
      rintro ⟨g, hg⟩
      exact hj ⟨g⁻¹, Or.inr (by change g⁻¹ • r.T.t j = v; rw [hg, inv_smul_smul])⟩
    change {g : FreeGroup (Fin n) | (g, i) ∈ r.T.sep (r₁.f (r.T.o j)) (r₁.f (r.T.t j))}.ncard = _
    rw [hf₁ _ ho, hf₁ _ ht]
  have F3 : ∀ j, j ≠ b.2 → (∃ g, r.T.At (g, j) v) → ∀ i, r₁.cr j i ≤ r.cr j i + r.cr b.2 i := by
    rintro j hj ⟨g, hg⟩ i
    obtain ⟨y₁, hy₁⟩ := hg.exists_joins
    have hy₁v : ¬ ∃ g : FreeGroup (Fin n), y₁ = g • v := by
      rintro ⟨k, rfl⟩
      have h4 := hy₁.symm.smul k⁻¹
      rw [inv_smul_smul] at h4
      have h5 := hbu _ _ hg h4.at_left (fun h => hj (congrArg Prod.snd h))
        (fun h => hj (congrArg Prod.snd h))
      have h6 : k = 1 := by simpa using (congrArg Prod.fst h5).symm
      exact hy₁.ne (by rw [h6, one_smul])
    have e1 := Rep.ncard_joins r₁ (e := (g, j)) (x := v) (y := y₁) hy₁ i
    have e2 := Rep.ncard_joins r (e := (g, j)) (x := v) (y := y₁) hy₁ i
    have e3 := Rep.ncard_joins r (e := b) (x := v) (y := y) hy i
    rw [hf₁v v rfl, hf₁ y₁ hy₁v, show r₁.T = r.T from rfl] at e1
    rw [← e1, ← e2, ← e3, add_comm]
    refine le_trans (Set.ncard_le_ncard ?_ ((Rep.fibre_finite r.T _ _ _).union
      (Rep.fibre_finite r.T _ _ _))) (Set.ncard_union_le _ _)
    intro k hk
    rcases r.T.sep_subset _ (r.f v) _ hk with h4 | h4
    · left
      change (k, i) ∈ r.T.sep _ _
      rw [r.T.sep_comm]; exact h4
    · exact Or.inr h4
  -- collapse the orbit of `b`
  have hS : ∀ j i, j = b.2 → r₁.Crosses j i → i = b.2 := by
    rintro j i rfl hji
    exact absurd (F1 i) ((r₁.cr_ne_zero).2 hji)
  obtain ⟨j₀, hj₀⟩ := Fintype.exists_ne_of_one_lt_card hJ2 b.2
  refine ⟨{j : J // ¬ j = b.2}, inferInstance, ⟨⟨j₀, hj₀⟩⟩, r₁.col (fun j => j = b.2) hS,
    fun j => w j.1, ?_, fun j => hw j.1, fun i => ?_⟩
  · have : Fintype.card {j : J // ¬ j = b.2} < Fintype.card J :=
      Fintype.card_subtype_lt (x := b.2) (by simp)
    omega
  · have hcr : ∀ j : {j : J // ¬ j = b.2}, (r₁.col (fun j => j = b.2) hS).cr j i = r₁.cr j.1 i.1 :=
      fun j => rfl
    simp only [hcr]
    rw [← sum_subtype (univ.filter fun j => ¬ j = b.2) (by simp)
      (fun j => w j * (r₁.cr j i.1 : ℝ))]
    let A : J → Prop := fun j => ∃ g, r.T.At (g, j) v
    have hA : ∑ j ∈ (univ.filter fun j => ¬ j = b.2).filter A, w j ≤ w b.2 := by
      rcases ((univ.filter fun j => ¬ j = b.2).filter A).eq_empty_or_nonempty with h4 | ⟨j₁, hj₁⟩
      · rw [h4, sum_empty]; exact (hw _).le
      · have h5 : (univ.filter fun j => ¬ j = b.2).filter A = {j₁} := by
          refine eq_singleton_iff_unique_mem.2 ⟨hj₁, fun j₂ hj₂ => ?_⟩
          simp only [mem_filter, mem_univ, true_and] at hj₁ hj₂
          obtain ⟨h6, g₁, h7⟩ := hj₁
          obtain ⟨h8, g₂, h9⟩ := hj₂
          exact congrArg Prod.snd (hbu _ _ h9 h7 (fun h => h8 (congrArg Prod.snd h))
            (fun h => h6 (congrArg Prod.snd h)))
        rw [h5, sum_singleton]
        simp only [mem_filter, mem_univ, true_and] at hj₁
        obtain ⟨h6, g₁, h7⟩ := hj₁
        exact hbw _ h7 fun h => h6 (congrArg Prod.snd h)
    calc ∑ j ∈ univ.filter (fun j => ¬ j = b.2), w j * (r₁.cr j i.1 : ℝ)
        ≤ ∑ j ∈ univ.filter (fun j => ¬ j = b.2),
            (w j * (r.cr j i.1 : ℝ) + if A j then w j * (r.cr b.2 i.1 : ℝ) else 0) := by
          refine sum_le_sum fun j hj => ?_
          have hj : ¬ j = b.2 := (mem_filter.1 hj).2
          by_cases hAj : A j
          · rw [ite_eq_left hAj, ← mul_add]
            exact mul_le_mul_of_nonneg_left (by exact_mod_cast F3 j hj hAj i.1) (hw j).le
          · rw [ite_eq_right hAj, add_zero, F2 j hAj]
      _ = ∑ j ∈ univ.filter (fun j => ¬ j = b.2), w j * (r.cr j i.1 : ℝ) +
            (∑ j ∈ (univ.filter fun j => ¬ j = b.2).filter A, w j) * (r.cr b.2 i.1 : ℝ) := by
          rw [sum_add_distrib, sum_mul, sum_filter (s := univ.filter fun j => ¬ j = b.2)]
      _ ≤ ∑ j ∈ univ.filter (fun j => ¬ j = b.2), w j * (r.cr j i.1 : ℝ) +
            w b.2 * (r.cr b.2 i.1 : ℝ) := by
          have := mul_le_mul_of_nonneg_right hA (Nat.cast_nonneg (α := ℝ) (r.cr b.2 i.1))
          linarith
      _ = ∑ j, w j * (r.cr j i.1 : ℝ) := by
          rw [← sum_filter_add_sum_filter_not univ (fun j => ¬ j = b.2)
            (fun j => w j * (r.cr j i.1 : ℝ))]
          congr 1
          have h4 : (univ.filter fun j => ¬ ¬ j = b.2) = {b.2} := by ext j; simp
          rw [h4, sum_singleton]
      _ ≤ c * w i.1 := h i.1

end Smoothing

section Attained

-- No proper nonempty set of indices is invariant.
private def Irr {N : ℕ} (M : Fin N → Fin N → ℕ) : Prop :=
  ∀ Z : Set (Fin N), Z.Nonempty → (∀ j ∈ Z, ∀ i, M j i ≠ 0 → i ∈ Z) → Z = Set.univ

-- If an irreducible `N`-by-`N` matrix of natural numbers stretches some positive vector at most by
-- the factor `C ≥ 1`, then its entries are at most `C ^ (N + 1)`.
private theorem Irr.entry_le {N : ℕ} {M : Fin N → Fin N → ℕ} (hM : Irr M) {l : Fin N → ℝ}
    (hl : ∀ j, 0 < l j) {C : ℝ} (hC : 1 ≤ C) (h : ∀ j, ∑ i, (M j i : ℝ) * l i ≤ C * l j)
    (j i : Fin N) : (M j i : ℝ) ≤ C ^ (N + 1) := by
  classical
  have hC0 : 0 < C := one_pos.trans_le hC
  have hterm : ∀ x y, (M x y : ℝ) * l y ≤ C * l x := fun x y =>
    (single_le_sum (f := fun y => (M x y : ℝ) * l y)
      (fun y _ => mul_nonneg (Nat.cast_nonneg _) (hl y).le) (mem_univ y)).trans (h x)
  let Z : ℕ → Finset (Fin N) := fun m => univ.filter fun x => l x ≤ C ^ m * l i
  have hZ : ∀ m, Z m = univ ∨ m + 1 ≤ (Z m).card := by
    intro m
    induction m with
    | zero =>
      right
      exact card_pos.2 ⟨i, mem_filter.2 ⟨mem_univ i, by simp⟩⟩
    | succ m ih =>
      have hsub : Z m ⊆ Z (m + 1) := by
        intro x hx
        refine mem_filter.2 ⟨mem_univ x, (mem_filter.1 hx).2.trans ?_⟩
        exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hC (Nat.le_succ m)) (hl i).le
      by_cases h1 : Z m = univ
      · left
        exact univ_subset_iff.1 (h1 ▸ hsub)
      · right
        have hi : i ∈ Z m := mem_filter.2 ⟨mem_univ i, by
          have := one_le_pow₀ hC (n := m)
          nlinarith [hl i]⟩
        have h2 : ¬ ∀ x ∈ (Z m : Set (Fin N)), ∀ y, M x y ≠ 0 → y ∈ (Z m : Set (Fin N)) := by
          intro h3
          have := hM _ ⟨i, hi⟩ h3
          exact h1 (by simpa using this)
        push Not at h2
        obtain ⟨x, hx, y, hxy, hy⟩ := h2
        have hx := (mem_filter.1 (mem_coe.1 hx)).2
        have h4 : (1 : ℝ) ≤ M x y := by exact_mod_cast Nat.one_le_iff_ne_zero.2 hxy
        have h5 : y ∈ Z (m + 1) := by
          refine mem_filter.2 ⟨mem_univ y, ?_⟩
          have h6 := hterm x y
          have h7 : l y ≤ (M x y : ℝ) * l y := le_mul_of_one_le_left (hl y).le h4
          calc l y ≤ C * l x := h7.trans h6
            _ ≤ C * (C ^ m * l i) := mul_le_mul_of_nonneg_left hx hC0.le
            _ = C ^ (m + 1) * l i := by ring
        have h8 : (Z m).card < (Z (m + 1)).card :=
          card_lt_card ⟨hsub, fun h9 => hy (mem_coe.2 (h9 h5))⟩
        have h9 := ih.resolve_left h1
        omega
  have hN : Z N = univ := by
    refine (hZ N).resolve_right fun h1 => ?_
    have := card_le_univ (Z N)
    rw [Fintype.card_fin] at this
    omega
  have hj : l j ≤ C ^ N * l i := by
    have : j ∈ Z N := hN ▸ mem_univ j
    exact (mem_filter.1 this).2
  have h1 : (M j i : ℝ) * l i ≤ C ^ (N + 1) * l i := by
    calc (M j i : ℝ) * l i ≤ C * l j := hterm j i
      _ ≤ C * (C ^ N * l i) := mul_le_mul_of_nonneg_left hj hC0.le
      _ = C ^ (N + 1) * l i := by ring
  exact le_of_mul_le_mul_right h1 (hl i)

variable {G : Type} [Group G]

-- The matrix is the matrix of crossing numbers of a representative.
private def IsMatrix (α : G ≃* G) {N : ℕ} (M : Fin N → Fin N → ℕ) : Prop :=
  ∃ (J : Type) (_ : Fintype J) (_ : Nonempty J) (r : Rep α J) (e : J ≃ Fin N),
    ∀ j i, r.cr j i = M (e j) (e i)

-- If `HasRep α N c` holds, then some representative with at most `N` orbits of edges and an
-- irreducible matrix stretches every edge at most by the factor `c`, for suitable positive lengths.
private theorem exists_irr {α : G ≃* G} {N : ℕ} {c : ℝ} (h : HasRep α N c) :
    ∃ (N' : ℕ) (M : Fin N' → Fin N' → ℕ), N' ≤ N ∧ IsMatrix α M ∧ Irr M ∧
      ∃ l : Fin N' → ℝ, (∀ j, 0 < l j) ∧ ∀ j, ∑ i, (M j i : ℝ) * l i ≤ c * l j := by
  classical
  have hex : ∃ N, HasRep α N c := ⟨N, h⟩
  obtain ⟨J, _, _, r, l, hcard, hl, hlip⟩ := Nat.find_spec hex
  have hN : Nat.find hex ≤ N := Nat.find_min' hex h
  have hJ : Fintype.card J = Nat.find hex :=
    le_antisymm hcard (Nat.find_min' hex ⟨J, inferInstance, inferInstance, r, l, le_rfl, hl, hlip⟩)
  let e : J ≃ Fin (Fintype.card J) := Fintype.equivFin J
  refine ⟨Fintype.card J, fun j i => r.cr (e.symm j) (e.symm i), hcard.trans hN,
    ⟨J, inferInstance, inferInstance, r, e, fun j i => by simp⟩, ?_, l ∘ e.symm, fun j => hl _,
    fun j => ?_⟩
  · intro Z hZne hZ
    by_contra hne
    -- collapse the invariant set
    let S : J → Prop := fun j => e j ∈ Z
    have hS : ∀ j i, S j → r.Crosses j i → S i := by
      intro j i hj hji
      refine hZ _ hj _ ?_
      simpa using (r.cr_ne_zero).2 hji
    obtain ⟨j₀, hj₀⟩ : ∃ j, ¬ S j := by
      by_contra hcon
      push Not at hcon
      refine hne (Set.eq_univ_of_forall fun j => ?_)
      simpa [S] using hcon (e.symm j)
    obtain ⟨j₁, hj₁⟩ := hZne
    have hlt : Fintype.card {j : J // ¬ S j} < Nat.find hex := by
      rw [← hJ]
      exact Fintype.card_subtype_lt (x := e.symm j₁) (by simpa [S] using hj₁)
    refine Nat.find_min hex hlt ⟨{j : J // ¬ S j}, inferInstance, ⟨⟨j₀, hj₀⟩⟩, r.col S hS,
      fun j => l j.1, le_rfl, fun j => hl j.1, fun j => ?_⟩
    exact (r.stretch_col_le S hS (fun j => (hl j).le) j).trans (hlip j.1)
  · refine le_trans (le_of_eq ?_) (hlip (e.symm j))
    rw [r.stretch_eq_sum]
    exact e.symm.sum_comp fun i => (r.cr (e.symm j) i : ℝ) * l i

-- An automorphism of the free group of rank `n ≥ 1` has a representative with at least one and at
-- most `n` orbits of edges which stretches every edge at most by some factor, for suitable positive
-- lengths. The proof uses its action on the tree of the group.
private theorem exists_hasRep {n : ℕ} (hn : 1 ≤ n) (α : FreeGroup (Fin n) ≃* FreeGroup (Fin n)) :
    ∃ c, HasRep α n c := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  let r : Rep α (Fin n) :=
    { V := FreeGroup (Fin n)
      T := cayley (Fin n)
      f := α
      f_smul := fun g x => map_mul α g x
      thick := by
        rintro v ⟨g, j⟩ s
        cases s with
        | false => exact ⟨g * v⁻¹, by simp [Tree.sd, cayley]⟩
        | true => exact ⟨g * FreeGroup.of j * v⁻¹, by simp [Tree.sd, cayley, mul_assoc]⟩ }
  refine ⟨∑ j, r.stretch (fun _ => 1) j, Fin n, inferInstance, inferInstance, r, fun _ => 1,
    by simp, fun _ => one_pos, fun j => ?_⟩
  rw [mul_one]
  exact single_le_sum (f := fun j => r.stretch (fun _ => 1) j)
    (fun j _ => Tree.len_nonneg _ (fun _ => zero_le_one) _ _) (mem_univ j)

-- Every automorphism of a free group of positive finite rank has a representative with finitely
-- many orbits of edges, at least one, which stretches every edge at most by the least possible
-- factor `c`, for suitable positive lengths.
public theorem exists_minimal {n : ℕ} (hn : 1 ≤ n) (α : FreeGroup (Fin n) ≃* FreeGroup (Fin n)) :
    ∃ (c : ℝ) (J : Type) (_ : Fintype J) (_ : Nonempty J) (r : Rep α J) (l : J → ℝ),
      (∀ j, 0 < l j) ∧ r.Lip l c ∧ Minimal α c := by
  classical
  let S : Set ℝ := {c | ∃ N, HasRep α N c}
  have hSne : S.Nonempty := by
    obtain ⟨c, hc⟩ := exists_hasRep hn α
    exact ⟨c, n, hc⟩
  have hSbd : BddBelow S := ⟨0, fun c ⟨N, hc⟩ => hc.nonneg⟩
  set c₀ := sInf S with hc₀
  have hc₀0 : 0 ≤ c₀ := le_csInf hSne fun c ⟨N, hc⟩ => hc.nonneg
  -- a bounded number of orbits is enough
  have hbd : ∀ c, c₀ < c → HasRep α (3 * n) c := by
    intro c hc
    obtain ⟨c₁, ⟨N, h1⟩, h2⟩ := exists_lt_of_csInf_lt hSne hc
    obtain ⟨c₂, h3, h4⟩ := exists_between h2
    have h5 : HasW α N c₂ := h1.hasW h3
    have h6 : ∀ N, HasW α N c₂ → HasW α (3 * n) c₂ := by
      intro N
      induction N with
      | zero =>
        rintro ⟨J, _, _, r, w, h7, -⟩
        exact absurd h7 (by have := Fintype.card_pos (α := J); omega)
      | succ N ih =>
        intro h7
        by_cases h8 : N + 1 ≤ 3 * n
        · obtain ⟨J, i1, i2, r, w, h9, h10⟩ := h7
          exact ⟨J, i1, i2, r, w, h9.trans h8, h10⟩
        · exact ih (h7.smooth (by omega) (by omega))
    exact (h6 N h5).hasRep (h1.nonneg.trans h3.le) h4
  -- matrices of least size for stretches close to the infimum
  set C : ℝ := c₀ + 1 with hC
  have hC1 : 1 ≤ C := by linarith
  let B : ℕ := ⌈C ^ (3 * n + 1)⌉₊
  have hk : ∀ k : ℕ, ∃ (p : Σ N : Fin (3 * n + 1), Fin N → Fin N → Fin (B + 1)),
      IsMatrix α (fun j i => (p.2 j i : ℕ)) ∧ Irr (fun j i => (p.2 j i : ℕ)) ∧
      ∃ l : Fin p.1 → ℝ, (∀ j, 0 < l j) ∧
        ∀ j, ∑ i, ((p.2 j i : ℕ) : ℝ) * l i ≤ (c₀ + 1 / ((k : ℝ) + 1)) * l j := by
    intro k
    have hk0 : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
    have hk1 : 1 / ((k : ℝ) + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]
      linarith [Nat.cast_nonneg (α := ℝ) k]
    obtain ⟨N, M, hN, hMat, hIrr, l, hl, hle⟩ := exists_irr (hbd _ (by linarith :
      c₀ < c₀ + 1 / ((k : ℝ) + 1)))
    have hMB : ∀ j i, M j i < B + 1 := by
      intro j i
      have h1 := hIrr.entry_le hl hC1 (fun j => (hle j).trans
        (mul_le_mul_of_nonneg_right (by linarith) (hl j).le)) j i
      have h2 : C ^ (N + 1) ≤ C ^ (3 * n + 1) := pow_le_pow_right₀ hC1 (by omega)
      have h3 : (M j i : ℝ) ≤ B := (h1.trans h2).trans (Nat.le_ceil _)
      exact Nat.lt_succ_of_le (by exact_mod_cast h3)
    exact ⟨⟨⟨N, by omega⟩, fun j i => ⟨M j i, hMB j i⟩⟩, hMat, hIrr, l, hl, hle⟩
  choose p hp1 hp2 hp3 using hk
  -- one matrix occurs infinitely often
  obtain ⟨q, hq⟩ := Finite.exists_infinite_fiber p
  obtain ⟨⟨k₀, hk₀⟩⟩ := hq.nonempty
  have hk₀ : p k₀ = q := hk₀
  have hfreq : ∀ m : ℕ, ∃ k, m ≤ k ∧ p k = q := by
    intro m
    have hinf : (p ⁻¹' {q}).Infinite := Set.infinite_coe_iff.1 hq
    obtain ⟨k, hk, hmk⟩ := hinf.exists_gt m
    exact ⟨k, hmk.le, hk⟩
  obtain ⟨N, M⟩ := q
  -- a limit of the vectors
  let Δ : Set (Fin N → ℝ) := {v | (∀ i, 0 ≤ v i) ∧ ∑ i, v i = 1}
  have hΔ : IsCompact Δ := by
    refine (isCompact_univ_pi fun _ : Fin N => isCompact_Icc (a := (0 : ℝ))
      (b := 1)).of_isClosed_subset ?_ ?_
    · have h1 : Δ = (⋂ i, {v | 0 ≤ v i}) ∩ {v | ∑ i, v i = 1} := by ext v; simp [Δ]
      rw [h1]
      exact (isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)).inter
        (isClosed_eq (by fun_prop) continuous_const)
    · rintro v ⟨h0, h1⟩ i _
      exact ⟨h0 i, h1 ▸ Finset.single_le_sum (fun j _ => h0 j) (Finset.mem_univ i)⟩
  let Q : Set ((Fin N → ℝ) × ℝ) := {x | x.1 ∈ Δ ∧ x.2 ∈ Set.Icc c₀ (c₀ + 1) ∧
    ∀ j, ∑ i, ((M j i : ℕ) : ℝ) * x.1 i ≤ x.2 * x.1 j}
  have hQ : IsCompact Q := by
    have h1 : IsCompact (Δ ×ˢ (Set.Icc c₀ (c₀ + 1))) := hΔ.prod isCompact_Icc
    have h2 : IsClosed {x : (Fin N → ℝ) × ℝ |
        ∀ j, ∑ i, ((M j i : ℕ) : ℝ) * x.1 i ≤ x.2 * x.1 j} := by
      rw [Set.ofPred_forall]
      refine isClosed_iInter fun j => isClosed_le ?_ ?_
      · fun_prop
      · fun_prop
    refine (h1.inter_right h2).of_isClosed_subset ?_ ?_
    · have h3 : Q = (Δ ×ˢ (Set.Icc c₀ (c₀ + 1))) ∩ {x |
          ∀ j, ∑ i, ((M j i : ℕ) : ℝ) * x.1 i ≤ x.2 * x.1 j} := by
        ext x; simp [Q, and_assoc]
      rw [h3]
      exact h1.isClosed.inter h2
    · rintro x ⟨h3, h4, h5⟩
      exact ⟨⟨h3, h4⟩, h5⟩
  have hlim : c₀ ∈ Prod.snd '' Q := by
    have h1 : IsClosed (Prod.snd '' Q) := (hQ.image continuous_snd).isClosed
    rw [← h1.closure_eq, Metric.mem_closure_iff]
    intro ε hε
    obtain ⟨m, hm⟩ := exists_nat_one_div_lt hε
    obtain ⟨k, hmk, hk⟩ := hfreq m
    have h3 := hp3 k
    rw [hk] at h3
    obtain ⟨l, hl, hle⟩ := h3
    have hk0 : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
    have hk1 : 1 / ((k : ℝ) + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]
      linarith [Nat.cast_nonneg (α := ℝ) k]
    have hkm : 1 / ((k : ℝ) + 1) ≤ 1 / ((m : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity) (by
        have : (m : ℝ) ≤ k := by exact_mod_cast hmk
        linarith)
    have hNe : Nonempty (Fin N) := by
      have h4 := hp1 k
      rw [hk] at h4
      obtain ⟨J, _, ⟨j⟩, r, e, -⟩ := h4
      exact ⟨e j⟩
    have hS : 0 < ∑ i, l i := sum_pos (fun i _ => hl i) univ_nonempty
    refine ⟨c₀ + 1 / ((k : ℝ) + 1), ⟨(fun i => l i / ∑ i, l i, c₀ + 1 / ((k : ℝ) + 1)),
      ⟨⟨fun i => (div_pos (hl i) hS).le, ?_⟩, ⟨by linarith, by linarith⟩, fun j => ?_⟩, rfl⟩, ?_⟩
    · rw [← sum_div, div_self hS.ne']
    · have h5 := div_le_div_of_nonneg_right (hle j) hS.le
      rw [sum_div, mul_div_assoc] at h5
      simpa only [mul_div_assoc] using h5
    · rw [Real.dist_eq, abs_sub_comm, add_sub_cancel_left, abs_of_pos hk0]
      exact lt_of_le_of_lt hkm hm
  obtain ⟨⟨l, c₁⟩, ⟨⟨hl0, hl1⟩, -, hle⟩, hc₁⟩ := hlim
  have hc₁ : c₁ = c₀ := hc₁
  subst hc₁
  -- the limit vector is positive
  have h1 := hp1 k₀
  have h2 := hp2 k₀
  rw [hk₀] at h1 h2
  have hlpos : ∀ j, 0 < l j := by
    by_contra hcon
    push Not at hcon
    obtain ⟨j₀, hj₀⟩ := hcon
    have h3 : {j | l j = 0} = Set.univ := by
      refine h2 _ ⟨j₀, le_antisymm hj₀ (hl0 j₀)⟩ fun j hj i hji => ?_
      have hj : l j = 0 := hj
      have h4 := hle j
      rw [show (l, c₀).1 j = l j from rfl, hj, mul_zero] at h4
      have h5 : ((M j i : ℕ) : ℝ) * l i ≤ 0 :=
        (single_le_sum (f := fun i => ((M j i : ℕ) : ℝ) * l i)
          (fun i _ => mul_nonneg (Nat.cast_nonneg _) (hl0 i)) (mem_univ i)).trans h4
      have h6 : (0 : ℝ) < ((M j i : ℕ) : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hji
      exact le_antisymm (by nlinarith) (hl0 i)
    have h7 : ∑ i, l i = 0 := sum_eq_zero fun i _ => by
      have : i ∈ {j | l j = 0} := h3 ▸ Set.mem_univ i
      exact this
    have hl1 : ∑ i, l i = 1 := hl1
    rw [h7] at hl1
    exact zero_ne_one hl1
  obtain ⟨J, _, _, r, e, hr⟩ := h1
  refine ⟨c₀, J, inferInstance, inferInstance, r, l ∘ e, fun j => hlpos _, fun j => ?_, ?_⟩
  · rw [r.stretch_eq_sum]
    refine le_trans (le_of_eq ?_) (hle (e j))
    simp only [hr]
    exact e.sum_comp fun i => ((M (e j) i : ℕ) : ℝ) * l i
  · intro c' hc' N' hN'
    exact absurd (csInf_le hSbd ⟨N', hN'⟩) (not_le.2 hc')

end Attained

end MetaMathlibExt.FreeSplitting.Internal
