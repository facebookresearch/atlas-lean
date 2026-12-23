/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.F3UnitChainsLateJobsDefs
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Computability.CookLevin
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.DensestKSubgraph.Internal.Hardness.Reduction
import CSLibExt.Computability.Complexity.PairEncodingConverter
import CSLibExt.Computability.Complexity.PolyTime.Arithmetic
import CSLibExt.Computability.Complexity.PolyTime.Combinators
import CSLibExt.Computability.Complexity.PolynomialEncoding.BinaryNatArith
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameMap
import CSLibExt.Computability.Complexity.PolynomialEncoding.Range
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Nat.Count
import Mathlib.Logic.Equiv.Basic
import Mathlib.Order.Interval.Finset.Nat

/-!
# SAT reduces to FLOW SHOP `F3|p_ij=1;chains|ΣU_i`

This module proves `satDec_polyManyOneRed_f3UnitChainsLateJobs`: SAT has a polynomial-time
many-one reduction to the decision problem `F3|p_ij=1;chains|ΣU_i` of
`CSLibExt.Complexity.NPComplete.F3UnitChainsLateJobsDefs`, which also cites the source of the
underlying NP-hardness result. The reduction, through INDEPENDENT SET, is derived here.
Membership in NP is proved in `CSLibExt.Complexity.NPComplete.F3UnitChainsLateJobsMemNP`.
-/

namespace MetaMathlibExt.Complexity.NPComplete.F3UnitChainsLateJobs

open Finset

/-! ### Jobs on a grid -/

-- Job `W * r + v` is the one in row `r < R` and column `v < W`. A chain runs down each column.
private def dues (R W : ℕ) (d : ℕ → ℕ → ℕ) : List ℕ :=
  (List.range R).flatMap fun r => (List.range W).map (d r)

private def arcs (R W : ℕ) : List (ℕ × ℕ) :=
  (List.range (W * (R - 1))).map fun x => (x, x + W)

private theorem div_mod_job {W r v : ℕ} (hv : v < W) :
    (W * r + v) / W = r ∧ (W * r + v) % W = v :=
  (Nat.div_mod_unique (by omega)).2 ⟨Nat.add_comm _ _, hv⟩

private theorem job_inj {W r r' v v' : ℕ} (hv : v < W) (hv' : v' < W)
    (h : W * r + v = W * r' + v') : r = r' ∧ v = v' := by
  have h₁ := div_mod_job (r := r) hv
  rw [h, (div_mod_job hv').1, (div_mod_job hv').2] at h₁
  exact ⟨h₁.1.symm, h₁.2.symm⟩

private theorem job_lt {R W r v : ℕ} (hr : r < R) (hv : v < W) : W * r + v < W * R :=
  calc W * r + v < W * (r + 1) := by rw [Nat.mul_succ]; omega
    _ ≤ W * R := Nat.mul_le_mul_left _ hr

private theorem dues_eq (R W : ℕ) (d : ℕ → ℕ → ℕ) :
    dues R W d = (List.range (W * R)).map fun x => d (x / W) (x % W) := by
  induction R with
  | zero => simp [dues]
  | succ R ih =>
    rw [dues, List.range_succ, List.flatMap_append, ← dues, ih, Nat.mul_succ, List.range_add,
      List.map_append, List.map_map]
    congr 1
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.map_inj_left,
      List.mem_range, Function.comp_apply]
    intro v hv
    rw [(div_mod_job hv).1, (div_mod_job hv).2]

private theorem length_dues (R W : ℕ) (d : ℕ → ℕ → ℕ) : (dues R W d).length = W * R := by
  simp [dues_eq]

private theorem mem_arcs {R W i j : ℕ} : (i, j) ∈ arcs R W ↔ i < W * (R - 1) ∧ j = i + W := by
  simp [arcs, eq_comm]

private theorem wellFormed_grid (R K : ℕ) {W : ℕ} (d : ℕ → ℕ → ℕ) (hW : 0 < W) :
    WellFormed (dues R W d, arcs R W, K) := by
  change ChainsWellFormed (dues R W d).length (arcs R W)
  rw [length_dues]
  refine ⟨List.nodup_range.map fun i j h => (Prod.mk.inj h).1, ?_, ?_, ?_, ?_⟩
  · rintro ⟨i, j⟩ h
    obtain ⟨hi, rfl⟩ := mem_arcs.mp h
    cases R with
    | zero => simp at hi
    | succ R =>
      rw [Nat.add_sub_cancel] at hi
      simp only [Nat.mul_succ]
      omega
  · rintro ⟨i, j⟩ h ⟨i', j'⟩ h' (rfl : i = i')
    rw [(mem_arcs.mp h).2, (mem_arcs.mp h').2]
  · rintro ⟨i, j⟩ h ⟨i', j'⟩ h' (rfl : j = j')
    have h₁ := (mem_arcs.mp h).2
    have h₂ := (mem_arcs.mp h').2
    rw [show i = i' by omega]
  · have increasing {i j : ℕ} (h : Relation.TransGen (fun i j => (i, j) ∈ arcs R W) i j) :
        i < j := by
      induction h with
      | single h => have := (mem_arcs.mp h).2; omega
      | tail _ h ih => have := (mem_arcs.mp h).2; omega
    exact fun i h => (increasing h).false

-- Running each job without waiting delays no job, so only the start times on the first machine
-- matter: they are distinct, and at least `3` apart along a chain.
private def GridFeasible (R W K : ℕ) (d : ℕ → ℕ → ℕ) : Prop :=
  ∃ t : ℕ × ℕ → ℕ, Set.InjOn t ↑(range R ×ˢ range W) ∧
    (∀ r v, r + 1 < R → v < W → t (r, v) + 3 ≤ t (r + 1, v)) ∧
    #{p ∈ range R ×ˢ range W | d p.1 p.2 < t p + 3} ≤ K

private theorem feasible_iff_grid (R K : ℕ) {W : ℕ} (d : ℕ → ℕ → ℕ) (hW : 0 < W) :
    F3UnitChainsLateJobsFeasible (dues R W d, arcs R W, K) ↔ GridFeasible R W K d := by
  have due_eq (j : Fin (dues R W d).length) : (dues R W d).get j = d (j / W) (j % W) := by
    rw [List.get_eq_getElem, List.getElem_of_eq (dues_eq R W d)]
    simp
  let cell (j : Fin (dues R W d).length) : ℕ × ℕ := (j / W, j % W)
  have cell_mem (j) : cell j ∈ range R ×ˢ range W := by
    rw [mem_product, mem_range, mem_range]
    exact ⟨Nat.div_lt_of_lt_mul (length_dues R W d ▸ j.2), Nat.mod_lt _ hW⟩
  have cell_inj : Function.Injective cell := fun i j h => by
    ext
    rw [← Nat.div_add_mod (i : ℕ) W, ← Nat.div_add_mod (j : ℕ) W, (Prod.mk.inj h).1,
      (Prod.mk.inj h).2]
  constructor
  · rintro ⟨S, ⟨hm, hs, hc⟩, hK⟩
    change Fin (dues R W d).length → Fin 3 → ℕ at S
    replace hK : #{j | (dues R W d).get j < S j 2 + 1} ≤ K := hK
    let t : ℕ × ℕ → ℕ := fun p =>
      if h : W * p.1 + p.2 < (dues R W d).length then S ⟨_, h⟩ 0 else 0
    have job {r v : ℕ} (hr : r < R) (hv : v < W) :
        ∃ j : Fin (dues R W d).length, (j : ℕ) = W * r + v ∧ t (r, v) = S j 0 :=
      have h : W * r + v < (dues R W d).length := length_dues R W d ▸ job_lt hr hv
      ⟨⟨_, h⟩, rfl, by simp [t, h]⟩
    refine ⟨t, ?_, ?_, ?_⟩
    · rintro ⟨r, v⟩ hp ⟨r', v'⟩ hp' h
      simp only [coe_product, coe_range, Set.mem_prod, Set.mem_Iio] at hp hp'
      obtain ⟨i, hi, hti⟩ := job hp.1 hp.2
      obtain ⟨j, hj, htj⟩ := job hp'.1 hp'.2
      have hij : i = j := by
        by_contra hne
        have := hs 0 i j hne
        omega
      obtain ⟨rfl, rfl⟩ := job_inj hp.2 hp'.2 (hi.symm.trans ((congrArg Fin.val hij).trans hj))
      rfl
    · intro r v hr hv
      obtain ⟨i, hi, hti⟩ := job (r.lt_succ_self.trans hr) hv
      obtain ⟨j, hj, htj⟩ := job hr hv
      have := hc i j (by
        rw [mem_arcs, hi, hj]
        exact ⟨job_lt (by omega) hv, by rw [Nat.mul_succ]; omega⟩)
      have := hm i
      omega
    · refine le_trans (card_le_card_of_surjOn cell ?_) hK
      rintro ⟨r, v⟩ hp
      rw [mem_coe, mem_filter, mem_product, mem_range, mem_range] at hp
      dsimp only at hp
      obtain ⟨⟨hr, hv⟩, hlate⟩ := hp
      obtain ⟨j, hj, ht⟩ := job hr hv
      obtain ⟨hdiv, hmod⟩ : (j : ℕ) / W = r ∧ (j : ℕ) % W = v := hj ▸ div_mod_job hv
      refine ⟨j, mem_coe.mpr (mem_filter.mpr ⟨mem_univ _, ?_⟩), by simp only [cell, hdiv, hmod]⟩
      rw [due_eq, hdiv, hmod]
      have := hm j
      omega
  · rintro ⟨t, hinj, hstep, hK⟩
    refine ⟨fun j m => t (cell j) + m, ⟨fun i => ?_, fun m i j hij => ?_, fun i j harc => ?_⟩, ?_⟩
    · simp only [Fin.val_zero, Fin.val_one, Fin.val_two]
      omega
    · have : t (cell i) ≠ t (cell j) := fun h =>
        hij (cell_inj (hinj (mem_coe.mpr (cell_mem i)) (mem_coe.mpr (cell_mem j)) h))
      dsimp only
      omega
    · have hj : cell j = ((cell i).1 + 1, (cell i).2) := by
        simp only [cell, (mem_arcs.mp harc).2, Nat.add_div_right _ hW, Nat.add_mod_right]
      have h := mem_product.mp (cell_mem j)
      rw [mem_range, hj] at h
      have := hstep _ _ h.1 (Nat.mod_lt (i : ℕ) hW)
      simp only [hj, Fin.val_two, Fin.val_zero]
      omega
    · refine le_trans (card_le_card_of_injOn cell (fun j hj => ?_) cell_inj.injOn) hK
      have h := (mem_filter.mp (mem_coe.mp hj)).2
      change (dues R W d).get j < t _ + 2 + 1 at h
      rw [due_eq] at h
      exact mem_coe.mpr (mem_filter.mpr ⟨cell_mem j, h⟩)

/-! ### Independent sets as schedules -/

-- Rows are rounds, one per edge. Column `v + 1` is the chain of vertex `v < n`; the other `f`
-- columns, `0` and those after `n`, stand for isolated vertices. Round `r` consists of the start
-- times `L * r, …, L * r + L - 1`. The jobs of the ends `a r` and `b r` of its edge are on time
-- from the first of these only, every other job of the round from all of them.
private def due (L : ℕ) (a b : ℕ → ℕ) (r v : ℕ) : ℕ :=
  L * r + if v = a r + 1 ∨ v = b r + 1 then 3 else L + 2

-- With so few late jobs, on-time jobs occupy all rounds completely. So a chain stays on time
-- once its first job is, exactly `k + f` chains do so, and no edge joins two of them.
private theorem independent_of_grid {n f k R : ℕ} {a b : ℕ → ℕ} (hf : 0 < f) (hk : k ≤ n)
    (hne : ∀ r < R, a r < b r ∧ b r < n)
    (h : GridFeasible R (n + f) (R * (n - k)) (due (k + f) a b)) :
    ∃ s : Finset ℕ, (∀ v ∈ s, v < n) ∧ #s = k ∧ ∀ r < R, ¬(a r ∈ s ∧ b r ∈ s) := by
  rcases Nat.eq_zero_or_pos R with rfl | hR
  · exact ⟨range k, fun v hv => (mem_range.mp hv).trans_le hk, card_range k,
      fun r hr => absurd hr r.not_lt_zero⟩
  obtain ⟨t, hinj, hstep, hK⟩ := h
  set L := k + f with hL
  let onTime := {p ∈ range R ×ˢ range (n + f) | ¬due L a b p.1 p.2 < t p + 3}
  have sub {p : ℕ × ℕ} (hp : p ∈ onTime) : p ∈ range R ×ˢ range (n + f) := (mem_filter.mp hp).1
  have inj : Set.InjOn t ↑onTime := hinj.mono fun p hp => sub hp
  have start {r v : ℕ} (hp : (r, v) ∈ onTime) :
      t (r, v) < L * (r + 1) ∧ (v = a r + 1 ∨ v = b r + 1 → t (r, v) < L * r + 1) := by
    have h := (mem_filter.mp hp).2
    simp only [due] at h
    rw [Nat.mul_succ]
    split_ifs at h with hv
    · exact ⟨by omega, fun _ => by omega⟩
    · exact ⟨by omega, fun hv' => absurd hv' hv⟩
  have maps {p : ℕ × ℕ} (hp : p ∈ onTime) : t p < L * R :=
    (start hp).1.trans_le (Nat.mul_le_mul_left _ (mem_range.mp (mem_product.mp (sub hp)).1))
  have many : R * L ≤ #onTime := by
    have h := card_filter_add_card_filter_not (s := range R ×ˢ range (n + f))
      (fun p => due L a b p.1 p.2 < t p + 3)
    rw [card_product, card_range, card_range] at h
    have h' : R * (n + f) = R * L + R * (n - k) := by rw [← Nat.mul_add]; congr 1; omega
    change _ + #onTime = _ at h
    omega
  have full : Set.SurjOn t ↑onTime ↑(range (L * R)) :=
    surjOn_of_injOn_of_card_le t (fun p hp => mem_coe.mpr (mem_range.mpr (maps hp))) inj
      (by rwa [card_range, Nat.mul_comm])
  have down {r v : ℕ} (hp : (r + 1, v) ∈ onTime) : (r, v) ∈ onTime := by
    obtain ⟨hr, hv⟩ := mem_product.mp (sub hp)
    rw [mem_range] at hr
    have := hstep r v hr (mem_range.mp hv)
    have := maps hp
    obtain ⟨q, hq, he⟩ := full (mem_coe.mpr (mem_range.mpr (show t (r, v) < L * R by omega)))
    have hrv : (r, v) ∈ range R ×ˢ range (n + f) := mem_product.mpr ⟨mem_range.mpr (by omega), hv⟩
    exact hinj (sub hq) hrv he ▸ hq
  let A := {v ∈ range (n + f) | (0, v) ∈ onTime}
  have first {r v : ℕ} (hp : (r, v) ∈ onTime) : v ∈ A := by
    induction r with
    | zero => exact mem_filter.mpr ⟨(mem_product.mp (sub hp)).2, hp⟩
    | succ r ih => exact ih (down hp)
  have few : #A ≤ L := by
    rw [← card_range L]
    refine card_le_card_of_injOn (fun v => t (0, v)) (fun v hv => ?_) fun v hv w hw h => ?_
    · simpa using (start (mem_filter.mp hv).2).1
    · exact (Prod.mk.inj (inj (mem_filter.mp hv).2 (mem_filter.mp hw).2 h)).2
  have all : onTime = range R ×ˢ A := by
    refine eq_of_subset_of_card_le (fun p hp => mem_product.mpr
      ⟨(mem_product.mp (sub hp)).1, first hp⟩) ?_
    rw [card_product, card_range]
    exact (Nat.mul_le_mul_left _ few).trans many
  have size : #A = L := by
    rw [all, card_product, card_range] at many
    exact le_antisymm few (Nat.le_of_mul_le_mul_left many hR)
  have indep (r : ℕ) (hr : r < R) : ¬(a r + 1 ∈ A ∧ b r + 1 ∈ A) := by
    rintro ⟨ha, hb⟩
    -- The earlier rounds and the two ends make `L * r + 2` jobs, but only `L * r + 1` slots.
    let Q := insert (r, a r + 1) (insert (r, b r + 1) (range r ×ˢ A))
    have hQ : Q ⊆ onTime := by
      rw [all]
      intro p hp
      simp only [Q, mem_insert, mem_product, mem_range] at hp ⊢
      rcases hp with rfl | rfl | hp
      · exact ⟨hr, ha⟩
      · exact ⟨hr, hb⟩
      · exact ⟨hp.1.trans hr, hp.2⟩
    have hcard : #Q = L * r + 2 := by
      rw [card_insert_of_notMem, card_insert_of_notMem, card_product, card_range, size,
        Nat.mul_comm]
      · simp
      · simp [(hne r hr).1.ne]
    have hle : #Q ≤ L * r + 1 := by
      rw [← card_range (L * r + 1)]
      refine card_le_card_of_injOn t (fun ⟨r', v⟩ hp => ?_) (inj.mono fun p hp => hQ hp)
      have hp' := start (hQ hp)
      rw [mem_coe, mem_range]
      simp only [Q, mem_coe, mem_insert, Prod.mk.injEq, mem_product, mem_range] at hp
      rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | hp
      · exact hp'.2 (.inl rfl)
      · exact hp'.2 (.inr rfl)
      · have := Nat.mul_le_mul_left L (show r' + 1 ≤ r from hp.1)
        omega
    omega
  let s := {v ∈ range n | v + 1 ∈ A}
  have large : k ≤ #s := by
    have h : A ⊆ insert 0 (s.image (· + 1) ∪ Ico (n + 1) (n + f)) := by
      rintro (_ | v) hv
      · exact mem_insert_self _ _
      · have := mem_range.mp (mem_filter.mp hv).1
        refine mem_insert_of_mem (mem_union.mpr ((lt_or_ge v n).imp (fun h => ?_) fun h => ?_))
        · exact mem_image_of_mem _ (mem_filter.mpr ⟨mem_range.mpr h, hv⟩)
        · exact mem_Ico.mpr (by omega)
    have h₁ := (card_le_card h).trans (card_insert_le _ _)
    have h₂ := card_union_le (s.image (· + 1)) (Ico (n + 1) (n + f))
    have h₃ : #(s.image (· + 1)) ≤ #s := card_image_le
    rw [Nat.card_Ico] at h₂
    omega
  obtain ⟨s', hs, hcard⟩ := exists_subset_card_eq large
  exact ⟨s', fun v hv => mem_range.mp (mem_filter.mp (hs hv)).1, hcard, fun r hr h =>
    indep r hr ⟨(mem_filter.mp (hs h.1)).2, (mem_filter.mp (hs h.2)).2⟩⟩

-- The chains of the independent set and of the isolated vertices run on time. In every round they
-- keep their order, except that chain `0`, the first, trades places with the chosen end of the
-- round's edge, if there is one. The other chains wait until all rounds are over.
private theorem grid_of_independent {n f R : ℕ} {a b : ℕ → ℕ} (hf : 3 ≤ f)
    (hne : ∀ r < R, a r < b r ∧ b r < n) {s : Finset ℕ} (hs : ∀ v ∈ s, v < n)
    (hind : ∀ r < R, ¬(a r ∈ s ∧ b r ∈ s)) :
    GridFeasible R (n + f) (R * (n - #s)) (due (#s + f) a b) := by
  set L := #s + f with hL
  let C := insert 0 (s.image (· + 1) ∪ Ico (n + 1) (n + f))
  have mem_C {v : ℕ} : v ∈ C ↔ v = 0 ∨ (∃ u ∈ s, u + 1 = v) ∨ n < v ∧ v < n + f := by
    simp [C]
  have C_lt {v : ℕ} (hv : v ∈ C) : v < n + f := by
    rcases mem_C.mp hv with rfl | ⟨u, hu, rfl⟩ | h
    · omega
    · have := hs u hu
      omega
    · exact h.2
  have card_C : #C = L := by
    rw [card_insert_of_notMem (by simp), card_union_of_disjoint,
      card_image_of_injective _ (add_left_injective 1), Nat.card_Ico]
    · omega
    · refine disjoint_left.mpr fun v hv hv' => ?_
      obtain ⟨u, hu, rfl⟩ := mem_image.mp hv
      have := hs u hu
      have := (mem_Ico.mp hv').1
      omega
  let pos := Nat.count (· ∈ C)
  have pos_lt {v : ℕ} (hv : v ∈ C) : pos v < L :=
    calc pos v < pos (n + f) := Nat.count_strict_mono hv (C_lt hv)
      _ = #{u ∈ range (n + f) | u ∈ C} := Nat.count_eq_card_filter_range _ _
      _ ≤ L := card_C ▸ card_le_card fun u hu => (mem_filter.mp hu).2
  have pos_le {v : ℕ} (hv : v ∈ C) (h : v ≤ n) : pos v + 3 ≤ L := by
    have h₁ : pos v < pos (n + 1) := Nat.count_strict_mono hv (by omega)
    have h₂ : pos (n + 1) < pos (n + 2) :=
      Nat.count_strict_mono (mem_C.mpr (by omega)) (by omega)
    have h₃ : pos (n + 2) < L := pos_lt (mem_C.mpr (by omega))
    omega
  have end_mem {u : ℕ} (hu : u < n) (h : u + 1 ∈ C) : u ∈ s := by
    rcases mem_C.mp h with h | ⟨w, hw, h⟩ | h
    · omega
    · rwa [← Nat.succ_injective h]
    · omega
  let front : ℕ → ℕ := fun r => if a r ∈ s then a r + 1 else if b r ∈ s then b r + 1 else 0
  have front_mem (r : ℕ) : front r ∈ C ∧ front r ≤ n := by
    simp only [front]
    split_ifs with h h'
    · exact ⟨mem_C.mpr (.inr (.inl ⟨_, h, rfl⟩)), hs _ h⟩
    · exact ⟨mem_C.mpr (.inr (.inl ⟨_, h', rfl⟩)), hs _ h'⟩
    · exact ⟨mem_C.mpr (.inl rfl), n.zero_le⟩
  have front_eq {r v : ℕ} (hr : r < R) (hv : v ∈ C) (h : v = a r + 1 ∨ v = b r + 1) :
      front r = v := by
    have := hne r hr
    rcases h with rfl | rfl
    · exact ite_eq_left (end_mem (by omega) hv)
    · have hb := end_mem this.2 hv
      simp only [front]
      rw [ite_eq_right fun ha => hind r hr ⟨ha, hb⟩, ite_eq_left hb]
  let place : ℕ → ℕ → ℕ := fun r => Equiv.swap 0 (front r)
  have place_mem {r v : ℕ} (hv : v ∈ C) : place r v ∈ C ∧ (v ≤ n → place r v ≤ n) := by
    simp only [place, Equiv.swap_apply_def]
    split_ifs
    · exact ⟨(front_mem r).1, fun _ => (front_mem r).2⟩
    · exact ⟨mem_C.mpr (.inl rfl), fun _ => n.zero_le⟩
    · exact ⟨hv, id⟩
  have place_gt {r v : ℕ} (h : n < v) : place r v = v :=
    Equiv.swap_apply_of_ne_of_ne (by omega) ((front_mem r).2.trans_lt h).ne'
  let t : ℕ × ℕ → ℕ := fun p =>
    if p.2 ∈ C then L * p.1 + pos (place p.1 p.2) else L * R + ((n + f) * p.1 + p.2)
  have t_in {r v : ℕ} (hv : v ∈ C) : t (r, v) = L * r + pos (place r v) := ite_eq_left hv
  have t_out {r v : ℕ} (hv : v ∉ C) : t (r, v) = L * R + ((n + f) * r + v) := ite_eq_right hv
  have early {r v : ℕ} (hr : r < R) (hv : v ∈ C) : t (r, v) < L * R :=
    t_in hv ▸ job_lt hr (pos_lt (place_mem hv).1)
  refine ⟨t, ?_, ?_, ?_⟩
  · rintro ⟨r, v⟩ hp ⟨r', v'⟩ hp' h
    simp only [coe_product, coe_range, Set.mem_prod, Set.mem_Iio] at hp hp'
    by_cases hv : v ∈ C <;> by_cases hv' : v' ∈ C
    · have hm := (place_mem (r := r) hv).1
      have hm' := (place_mem (r := r') hv').1
      rw [t_in hv, t_in hv'] at h
      obtain ⟨rfl, h⟩ := job_inj (pos_lt hm) (pos_lt hm') h
      rw [(Equiv.swap 0 (front r)).injective (Nat.count_injective hm hm' h)]
    · have := early hp.1 hv
      have := t_out (r := r') hv'
      omega
    · have := early hp'.1 hv'
      have := t_out (r := r) hv
      omega
    · rw [t_out hv, t_out hv'] at h
      obtain ⟨rfl, rfl⟩ := job_inj hp.2 hp'.2 (Nat.add_left_cancel h)
      rfl
  · intro r v _ _
    by_cases hv : v ∈ C
    · rw [t_in hv, t_in hv, Nat.mul_succ]
      rcases le_or_gt v n with h | h
      · have hm := place_mem (r := r) hv
        have := pos_le hm.1 (hm.2 h)
        omega
      · rw [place_gt h, place_gt h]
        omega
    · rw [t_out hv, t_out hv, Nat.mul_succ]
      omega
  · have late : {p ∈ range R ×ˢ range (n + f) | due L a b p.1 p.2 < t p + 3} ⊆
        range R ×ˢ (range (n + f) \ C) := by
      rintro ⟨r, v⟩ hp
      obtain ⟨hp, h⟩ := mem_filter.mp hp
      obtain ⟨hr, hv⟩ := mem_product.mp hp
      refine mem_product.mpr ⟨hr, mem_sdiff.mpr ⟨hv, fun hvC => ?_⟩⟩
      dsimp only at hvC
      rw [t_in hvC] at h
      dsimp only [due] at h
      split_ifs at h with he
      · have h0 : pos (place r v) = 0 := by
          simp only [place]
          rw [front_eq (mem_range.mp hr) hvC he, Equiv.swap_apply_right]
          exact Nat.count_zero _
        omega
      · have := pos_lt (place_mem (r := r) hvC).1
        omega
    refine (card_le_card late).trans (le_of_eq ?_)
    rw [card_product, card_range, card_sdiff_of_subset fun v hv => mem_range.mpr (C_lt hv),
      card_C, card_range]
    congr 1
    omega

private theorem feasible_iff {n f k R : ℕ} {a b : ℕ → ℕ} (hf : 3 ≤ f) (hk : k ≤ n)
    (hne : ∀ r < R, a r < b r ∧ b r < n) :
    F3UnitChainsLateJobsFeasible
        (dues R (n + f) (due (k + f) a b), arcs R (n + f), R * (n - k)) ↔
      ∃ s : Finset ℕ, (∀ v ∈ s, v < n) ∧ #s = k ∧ ∀ r < R, ¬(a r ∈ s ∧ b r ∈ s) :=
  (feasible_iff_grid R _ _ (by omega)).trans ⟨independent_of_grid (by omega) hk hne,
    fun ⟨_, hs, hcard, hind⟩ => hcard ▸ grid_of_independent hf hne hs hind⟩

/-! ### Writing the instance in polynomial time -/

open BitstringEncoding ComplexityTheory ComplexityTheory.PolyTime
open Computability (encodeNat decodeNat decode_encodeNat)
open Cslib.Complexity.DenseSAT.Converter (bitEncode_eq_flatMap)
open Cslib.Complexity.PolynomialEncoding StreamScan FrameLoop BinaryNatArith
open Cslib.Complexity.PolynomialEncoding.FrameMap (frameMarks frameMarks_frames)
open KeyTheorems.PHCollapse (polyConst polyDecode polyEncode)

private theorem polyTime_of_count {m : List Bool → ℕ} (hm : PolyCount m) : IsPolyTime m :=
  polyDecode hm.binary

private theorem polyTime_instance {R W L K : List Bool → ℕ} {a b : List Bool → ℕ → ℕ}
    (hR : PolyCount R) (hW : PolyCount W) (hL : IsPolyTime L) (hK : IsPolyTime K)
    (ha : IsPolyTime fun s => a (afterFrame s) (firstFrame s).length)
    (hb : IsPolyTime fun s => b (afterFrame s) (firstFrame s).length) :
    IsPolyTime fun x => bitEncode (α := F3UnitChainsLateJobsInstance)
      (dues (R x) (W x) (due (L x) (a x) (b x)), arcs (R x) (W x), K x) := by
  have index := PolyCount.length polyFirstFrame
  have hd : IsPolyTime fun x => dues (R x) (W x) (due (L x) (a x) (b x)) := by
    refine polyDecode ?_
    simp only [dues, bitEncode_eq_flatMap, List.flatMap_assoc, List.flatMap_map]
    -- Inside both loops the string is the framed column, then the framed row, then the input.
    refine polyFlatMapRange hR (polyFlatMapRange (n := fun s => W (afterFrame s))
      (f := fun s v => delimit (bitEncode (due (L (afterFrame s)) (a (afterFrame s))
        (b (afterFrame s)) (firstFrame s).length v))) (polyAfterFrame.comp hW) ?_)
    have hv := polyTime_of_count index
    have hr := polyAfterFrame.comp hv
    have hl := (polyAfterFrame.comp polyAfterFrame).comp hL
    have test {c : List Bool → ℕ → ℕ}
        (hc : IsPolyTime fun s => c (afterFrame s) (firstFrame s).length) :
        IsPolyTime fun s => decide ((firstFrame s).length =
          c (afterFrame (afterFrame s)) (firstFrame (afterFrame s)).length + 1) := by
      simpa only [Function.comp_def, BinaryNatEncoding.bitEncode_nat, decode_encodeNat] using
        polyNatEq (hv.comp polyEncode)
          ((comp2 (polyAfterFrame.comp hc) (const 1) isPolyTime_natAdd).comp polyEncode)
    have h := comp2 (comp2 hl hr isPolyTime_natMul)
      (ite (comp2 (test ha) (test hb) bor) (const 3) (comp2 hl (const 2) isPolyTime_natAdd))
      isPolyTime_natAdd
    refine IsPolyTime.comp (IsPolyTime.comp (of_eq h fun s => ?_) polyEncode) polyDelimit
    simp [due]
  have hc : IsPolyTime fun x => arcs (R x) (W x) := by
    refine polyDecode ?_
    simp only [arcs, bitEncode_eq_flatMap, List.flatMap_map]
    have hR' : PolyCount fun x => R x - 1 := by
      simpa [PolyCount, Function.comp_def] using
        IsPolyTime.comp (show IsPolyTime fun x => List.replicate (R x) false from hR) polyTail
    refine polyFlatMapRange (f := fun x i => delimit (bitEncode (i, i + W x))) (hW.mul hR') ?_
    exact IsPolyTime.comp (IsPolyTime.comp (pair (polyTime_of_count index) (polyTime_of_count
      (index.add (show PolyCount fun s => W (afterFrame s) from polyAfterFrame.comp hW))))
      polyEncode) polyDelimit
  exact IsPolyTime.comp (pair hd (pair hc hK)) polyEncode

/-! ### The reduction from INDEPENDENT SET -/

open Cslib.Complexity.Karp
open Cslib.Complexity.DensestKSubgraph.Internal CliqueCorrect CliqueReduction

-- `cliqueToDensest` rejects malformed strings and lists the edges of the graph. The number of
-- chains, `x.length + 3`, exceeds the number `n` of vertices by at least `3`.
private def reduce (x : List Bool) : List Bool :=
  let y := cliqueToDensest x
  let n := decodeNat (firstFrame y)
  let es := firstFrame (afterFrame y)
  let k := decodeNat (firstFrame (afterFrame (afterFrame y)))
  let R := (frameMarks es).length
  let W := x.length + 3
  let e := fun r => frameAt (encodeNat r) es
  if y.isEmpty then [] else if decide (k ≤ n) then
    bitEncode (α := F3UnitChainsLateJobsInstance)
      (dues R W (due (k + (W - n)) (fun r => decodeNat (firstFrame (e r)))
        fun r => decodeNat (afterFrame (e r))), arcs R W, R * (n - k))
  else []

private theorem polyTime_reduce : IsPolyTime reduce := by
  have hy := isPolyTime_cliqueToDensest
  have hn := (hy.comp polyFirstFrame).comp bitsNat
  have hes := (hy.comp polyAfterFrame).comp polyFirstFrame
  have hk := (((hy.comp polyAfterFrame).comp polyAfterFrame).comp polyFirstFrame).comp bitsNat
  have hR : PolyCount fun x => (frameMarks (firstFrame (afterFrame (cliqueToDensest x)))).length :=
    PolyCount.length (hes.comp (polyScan _ _ _))
  have hW : PolyCount fun x : List Bool => x.length + 3 :=
    (PolyCount.length polyId).add (PolyCount.const 3)
  have he : IsPolyTime fun s => frameAt (encodeNat (firstFrame s).length)
      (firstFrame (afterFrame (cliqueToDensest (afterFrame s)))) :=
    polyFrameAt (PolyCount.length polyFirstFrame).binary (polyAfterFrame.comp hes)
  exact polyIte (hy.comp polyIsEmpty) (polyConst []) (polyIte (comp2 hk hn isPolyTime_natLe)
    (polyTime_instance hR hW
      (comp2 hk (comp2 (polyTime_of_count hW) hn isPolyTime_natSub) isPolyTime_natAdd)
      (comp2 (polyTime_of_count hR) (comp2 hn hk isPolyTime_natSub) isPolyTime_natMul)
      ((he.comp polyFirstFrame).comp bitsNat) ((he.comp polyAfterFrame).comp bitsNat))
    (polyConst []))

private theorem exists_indepSet_iff {n k : ℕ} {bits : List Bool}
    (hb : bits.length = (pairs n).length) :
    (∃ s, (toGraph n bits).IsNIndepSet k s) ↔ ∃ s : Finset ℕ, (∀ v ∈ s, v < n) ∧ #s = k ∧
      ∀ e ∈ edgesOfBits n bits, ¬(e.1 ∈ s ∧ e.2 ∈ s) := by
  simp only [← SimpleGraph.isNClique_compl, ← toGraph_map_not hb]
  rw [exists_natClique_iff]
  refine exists_congr fun s => and_congr_right fun hs => and_congr_right fun _ =>
    ⟨fun h e he hes => ?_, fun h u hu v hv huv => ?_⟩
  · obtain ⟨huv, hvn⟩ := edge_increasing he
    have h' := h _ hes.1 _ hes.2 huv
    rw [adjBits_map_not hb huv.ne (huv.trans hvn) hvn, (mem_edges hb huv hvn).mp he] at h'
    exact Bool.false_ne_true h'
  · rw [adjBits_map_not hb huv.ne (hs u hu) (hs v hv), Bool.not_eq_true', Bool.eq_false_iff]
    exact fun h' => h _ ((mem_edges hb huv (hs v hv)).mpr h') ⟨hu, hv⟩

private theorem reduce_encodeKG {k n : ℕ} {bits : List Bool}
    (hb : bits.length = (pairs n).length) :
    indSetDec (encodeKG k n bits) = f3UnitChainsLateJobsDec (reduce (encodeKG k n bits)) := by
  set es := edgesOfBits n bits
  have hy : cliqueToDensest (encodeKG k n bits) = delimit (encodeNat n) ++
      (delimit (bitEncode es) ++ (delimit (encodeNat k) ++ encodeNat (k.choose 2))) := by
    simp only [cliqueToDensest, decodeKG_encodeKG, hb, ↓reduceIte]
    rfl
  have hne : (cliqueToDensest (encodeKG k n bits)).isEmpty = false := by
    rw [hy]
    cases encodeNat n <;> rfl
  have hR : (frameMarks (bitEncode es)).length = es.length := by
    change (frameMarks ((es.map bitEncode).map delimit).flatten).length = _
    rw [frameMarks_frames, List.length_replicate, List.length_map]
  have ends {r : ℕ} (hr : r < es.length) :
      decodeNat (firstFrame (frameAt (encodeNat r) (bitEncode es))) = es[r].1 ∧
        decodeNat (afterFrame (frameAt (encodeNat r) (bitEncode es))) = es[r].2 := by
    have h := frameAt_decode (bitDecode_bitEncode es) (j := encodeNat r)
      (by rwa [decode_encodeNat])
    simp only [decode_encodeNat] at h
    obtain ⟨h₁, h₂⟩ := decode_pair_fields h
    exact ⟨decodeNat_of_decode h₁, decodeNat_of_decode h₂⟩
  obtain ⟨f, hf, hW⟩ : ∃ f, 3 ≤ f ∧ (encodeKG k n bits).length + 3 = n + f :=
    ⟨k + 1 + 1 + bits.length + 3, by omega, by simp [encodeKG]; omega⟩
  rw [Bool.eq_iff_iff, indSetDec, kgDec_encodeKG_eq_true, and_iff_right hb,
    exists_indepSet_iff hb]
  simp only [reduce, hne, Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq]
  simp only [hy, firstFrame_delimit, afterFrame_delimit, decode_encodeNat, hR, hW,
    Nat.add_sub_cancel_left]
  split_ifs with hk
  · rw [f3UnitChainsLateJobsDec, bitDecode_bitEncode]
    simp only [decide_eq_true_eq]
    rw [and_iff_right (wellFormed_grid _ _ _ (by omega)), feasible_iff hf hk fun r hr => by
      rw [(ends hr).1, (ends hr).2]; exact edge_increasing (List.getElem_mem hr)]
    refine exists_congr fun s => and_congr_right fun _ => and_congr_right fun _ =>
      ⟨fun h r hr => ?_, fun h e he => ?_⟩
    · rw [(ends hr).1, (ends hr).2]
      exact h _ (List.getElem_mem hr)
    · obtain ⟨r, hr, rfl⟩ := List.getElem_of_mem he
      have h' := h r hr
      rwa [(ends hr).1, (ends hr).2] at h'
  · refine iff_of_false ?_ Bool.false_ne_true
    rintro ⟨s, hs, rfl, -⟩
    exact hk (by simpa using card_le_card fun v hv => mem_range.mpr (hs v hv))

private theorem indSetDec_polyManyOneRed :
    Cslib.Complexity.PolyManyOneRed indSetDec f3UnitChainsLateJobsDec := by
  refine ⟨reduce, polyTime_reduce, fun x => ?_⟩
  by_cases h : ∃ k n bits, encodeKG k n bits = x ∧ bits.length = (pairs n).length
  · obtain ⟨k, n, bits, rfl, hb⟩ := h
    exact reduce_encodeKG hb
  · have hy : cliqueToDensest x = [] := by
      unfold cliqueToDensest
      split
      · next k n bits hx =>
        exact ite_eq_right fun hb => h ⟨k, n, bits, (decodeKG_eq_some_iff.mp hx).symm, hb⟩
      · rfl
    have hx : indSetDec x = false := by
      rw [indSetDec, kgDec, decide_eq_false_iff_not]
      exact fun ⟨k, n, bits, hx, hb, _⟩ => h ⟨k, n, bits, hx, hb⟩
    rw [hx, show reduce x = [] by simp [reduce, hy]]
    rfl

/-- **SAT reduces to FLOW SHOP `F3|p_ij=1;chains|ΣU_i`.** The reduction is polynomial-time and
preserves the decision on every bit string.

For the underlying NP-hardness result: per the Brucker–Knust classification (*Complexity results for
scheduling problems*, class "Flow-shop problems without preemption", minimal NP-hard),
$F3|p_{ij} = 1; \mathrm{chains}|\sum U_i$ is NP-hard in the strong sense (citing Brucker and Knust
(1999)). -/
public theorem satDec_polyManyOneRed_f3UnitChainsLateJobs :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec f3UnitChainsLateJobsDec :=
  satDec_polyManyOneRed_cliqueDec.trans
    (cliqueDec_polyManyOneRed_indSetDec.trans indSetDec_polyManyOneRed)

end MetaMathlibExt.Complexity.NPComplete.F3UnitChainsLateJobs
