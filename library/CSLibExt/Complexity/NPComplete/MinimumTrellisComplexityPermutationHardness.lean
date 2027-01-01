/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.MinimumTrellisComplexityPermutationDefs
public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.DensestKSubgraph.Internal.Hardness.Reduction
import CSLibExt.Computability.Complexity.Karp.CliqueComplete
import CSLibExt.Computability.Complexity.PolynomialEncoding.LogTwoCeil
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRaw
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.StdBasis

/-!
# SAT reduces to MINIMUM TRELLIS COMPLEXITY UNDER COORDINATE PERMUTATION

This module proves `satDec_polyManyOneRed_minimumTrellisComplexityPermutation`: SAT has a
polynomial-time many-one reduction to MINIMUM TRELLIS COMPLEXITY UNDER COORDINATE PERMUTATION.

Source: derived here.
-/

namespace MetaMathlibExt.Complexity.NPComplete.MinimumTrellisComplexityPermutation

open Module Submodule

-- The construction. A family of sets of rows gives a code: every pair of members of a common set,
-- equal or not, gives two columns, both the indicator of the pair. The code has an order of width
-- at most `w` exactly when the sets can be placed at times with at most `w` rows alive at every
-- time. The sets used are a hub and its attachments, which fall into two groups: those placed
-- before the hub and those placed after it. The attachments of a graph are its edges and two
-- special sets, and the edges in one of the groups are the edges of a dense subgraph.

/-! ### Spans on the two sides of a cut -/

section Cut

variable {N : ℕ} {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]

-- The spans of the first `t` columns, and of the other columns, in the order `π`.
private def pre (z : Fin N → V) (π : Equiv.Perm (Fin N)) (t : ℕ) : Submodule (ZMod 2) V :=
  span (ZMod 2) (z '' {j | (π.symm j : ℕ) < t})

private def post (z : Fin N → V) (π : Equiv.Perm (Fin N)) (t : ℕ) : Submodule (ZMod 2) V :=
  span (ZMod 2) (z '' {j | t ≤ (π.symm j : ℕ)})

private theorem pre_mono (z : Fin N → V) (π : Equiv.Perm (Fin N)) : Monotone (pre z π) :=
  fun _ _ h => span_mono (Set.image_mono fun _ hj => lt_of_lt_of_le hj h)

private theorem post_anti (z : Fin N → V) (π : Equiv.Perm (Fin N)) : Antitone (post z π) :=
  fun _ _ h => span_mono (Set.image_mono fun _ hj => le_trans h hj)

-- A vector that occurs as two columns lies in both spans at some cut.
private theorem exists_mem_of_twice {z : Fin N → V} (π : Equiv.Perm (Fin N)) {j j' : Fin N}
    (hj : j ≠ j') (h : z j = z j') : ∃ t, z j ∈ pre z π t ⊓ post z π t := by
  wlog hlt : π.symm j < π.symm j' generalizing j j'
  · obtain ⟨t, ht⟩ := this hj.symm h.symm
      (lt_of_le_of_ne (not_lt.mp hlt) (π.symm.injective.ne hj.symm))
    exact ⟨t, h ▸ ht⟩
  exact ⟨π.symm j', subset_span ⟨j, hlt, rfl⟩,
    h ▸ subset_span ⟨j', le_refl (π.symm j' : ℕ), rfl⟩⟩

variable {A B : ℕ → Submodule (ZMod 2) V} (hA : Monotone A) (hB : Antitone B)
include hA hB

-- If `x`, `y` and `x + y` lie in both spans, each at some cut, then `x` and `y` do so at a common
-- cut: the middle one of the three.
private theorem exists_common_cut {x y : V} (hx : ∃ t, x ∈ A t ⊓ B t) (hy : ∃ t, y ∈ A t ⊓ B t)
    (hxy : ∃ t, x + y ∈ A t ⊓ B t) : ∃ t, x ∈ A t ⊓ B t ∧ y ∈ A t ⊓ B t := by
  obtain ⟨a, ha⟩ := hx
  obtain ⟨b, hb⟩ := hy
  obtain ⟨c, hc⟩ := hxy
  wlog hab : a ≤ b generalizing x y a b
  · obtain ⟨t, h₁, h₂⟩ := this b hb a ha (add_comm x y ▸ hc) (le_of_not_ge hab)
    exact ⟨t, h₂, h₁⟩
  rcases le_total c a with hca | hac
  · exact ⟨a, ha, ((A a).add_mem_iff_right ha.1).mp (hA hca hc.1), hB hab hb.2⟩
  rcases le_total c b with hcb | hbc
  · exact ⟨c, ⟨hA hac ha.1, ((B c).add_mem_iff_left (hB hcb hb.2)).mp hc.2⟩,
      ((A c).add_mem_iff_right (hA hac ha.1)).mp hc.1, hB hcb hb.2⟩
  · exact ⟨b, ⟨hA hab ha.1, ((B b).add_mem_iff_left hb.2).mp (hB hbc hc.2)⟩, hb⟩

-- If any two of finitely many vectors lie in both spans at a common cut, then so do all of them:
-- at the last of the cuts at which one of them first lies in `A`.
private theorem exists_common_cut_list {x : ℕ → V} {F : List ℕ}
    (h : ∀ u ∈ F, ∀ v ∈ F, ∃ t, x u ∈ A t ⊓ B t ∧ x v ∈ A t ⊓ B t) :
    ∃ t, ∀ u ∈ F, x u ∈ A t ⊓ B t := by
  rcases F.toFinset.eq_empty_or_nonempty with hF | hF
  · exact ⟨0, fun u hu => absurd (List.mem_toFinset.mpr hu) (by simp [hF])⟩
  obtain ⟨u, hu, hmax⟩ := F.toFinset.exists_max_image (fun u => sInf {t | x u ∈ A t}) hF
  refine ⟨sInf {t | x u ∈ A t}, fun v hv => ?_⟩
  obtain ⟨t, h₁, h₂⟩ := h u (List.mem_toFinset.mp hu) v hv
  exact ⟨hA (hmax v (List.mem_toFinset.mpr hv)) (Nat.sInf_mem (s := {t | x v ∈ A t}) ⟨t, h₂.1⟩),
    hB (Nat.sInf_le h₁.1) h₂.2⟩

end Cut

-- The width at a cut is the dimension of the common part of the two spans.
private theorem width_le_iff (i : MinimumTrellisComplexityPermutationInstance)
    (π : Equiv.Perm (Fin i.1)) (t w : ℕ) :
    coordRank i {j | (π.symm j : ℕ) < t} + coordRank i {j | t ≤ (π.symm j : ℕ)} ≤
        w + coordRank i Set.univ ↔
      finrank (ZMod 2) ↥(pre (column i) π t ⊓ post (column i) π t) ≤ w := by
  have h := finrank_sup_add_finrank_inf_eq (pre (column i) π t) (post (column i) π t)
  have hu : pre (column i) π t ⊔ post (column i) π t =
      span (ZMod 2) (column i '' Set.univ) := by
    rw [pre, post, ← span_union, ← Set.image_union]
    congr 2
    ext j
    simp [lt_or_ge]
  rw [hu] at h
  change finrank (ZMod 2) (pre (column i) π t) + finrank (ZMod 2) (post (column i) π t) ≤
    w + finrank (ZMod 2) (span (ZMod 2) (column i '' Set.univ)) ↔ _
  omega

/-! ### The code of a set system -/

-- The indicator of the rows `p.1` and `p.2` among the first `K` rows.
private def indicator (K : ℕ) (p : ℕ × ℕ) : Fin K → ZMod 2 :=
  fun r => if (r : ℕ) = p.1 ∨ (r : ℕ) = p.2 then 1 else 0

private theorem indicator_add (K : ℕ) {u v : ℕ} (h : u ≠ v) :
    indicator K (u, u) + indicator K (v, v) = indicator K (u, v) := by
  funext r
  by_cases hu : (r : ℕ) = u
  · simp [indicator, hu, h]
  · simp [indicator, hu]

private theorem eq_of_indicator_ne_zero {K : ℕ} {p : ℕ × ℕ} {r : Fin K}
    (h : indicator K p r ≠ 0) : (r : ℕ) = p.1 ∨ (r : ℕ) = p.2 := by
  by_contra hr
  exact h (ite_eq_right hr)

-- A space that contains the indicators of the single rows in `A` has dimension at least `|A|`.
private theorem card_le_finrank {K : ℕ} {A : Finset ℕ} (hA : ∀ r ∈ A, r < K)
    {M : Submodule (ZMod 2) (Fin K → ZMod 2)} (hM : ∀ r ∈ A, indicator K (r, r) ∈ M) :
    A.card ≤ finrank (ZMod 2) M := by
  have hf : LinearIndependent (ZMod 2)
      (fun r : A => (⟨indicator K (r, r), hM r r.2⟩ : M)) := by
    refine LinearIndependent.of_comp M.subtype ?_
    convert (Pi.linearIndependent_single_one (Fin K) (ZMod 2)).comp
      (fun r : A => (⟨r, hA r r.2⟩ : Fin K))
      (fun a b hab => Subtype.ext (congrArg Fin.val hab)) using 1
    funext r s
    simp [indicator, Pi.single_apply, Fin.ext_iff]
  simpa using hf.fintype_card_le_finrank

-- A space of vectors supported on `A` has dimension at most `|A|`.
private theorem finrank_le_card {K : ℕ} {A : Finset ℕ}
    {M : Submodule (ZMod 2) (Fin K → ZMod 2)} (hM : ∀ f ∈ M, ∀ r, f r ≠ 0 → (r : ℕ) ∈ A) :
    finrank (ZMod 2) M ≤ A.card := by
  classical
  have h : M ≤ span (ZMod 2) (A.image fun r => indicator K (r, r) : Finset (Fin K → ZMod 2)) := by
    intro f hf
    have hsum : f = ∑ r : Fin K, f r • indicator K (r, r) := by
      funext s
      simp [indicator, Fin.ext_iff.symm]
    rw [hsum]
    refine sum_mem fun r _ => ?_
    by_cases hr : f r = 0
    · simp [hr]
    · exact smul_mem _ _ (subset_span (by simpa using ⟨(r : ℕ), hM f hf r hr, rfl⟩))
  exact (finrank_mono h).trans ((finrank_span_finset_le_card _).trans Finset.card_image_le)

private theorem support_of_mem_span {K : ℕ} {Z : Set (Fin K → ZMod 2)} {P : Fin K → Prop}
    (hZ : ∀ z ∈ Z, ∀ r, z r ≠ 0 → P r) {f : Fin K → ZMod 2} (hf : f ∈ span (ZMod 2) Z)
    (r : Fin K) (hr : f r ≠ 0) : P r := by
  induction hf using span_induction with
  | mem z hz => exact hZ z hz r hr
  | zero => exact absurd rfl hr
  | add x y _ _ hx hy =>
    by_cases h : x r = 0
    · exact hy (by simpa [h] using hr)
    · exact hx h
  | smul a x _ hx => exact hx fun h => hr (by simp [h])

section Code

variable {ι : Type} {R w : ℕ} {items : List ι} {F : ι → List ℕ}

-- The pairs of members, equal or not, of a common set `F p` with `p` in `items`.
private def joins (items : List ι) (F : ι → List ℕ) : List (ℕ × ℕ) :=
  items.flatMap fun p => (F p).flatMap fun u => (F p).map fun v => (u, v)

private theorem mem_joins {u v : ℕ} :
    (u, v) ∈ joins items F ↔ ∃ p ∈ items, u ∈ F p ∧ v ∈ F p := by
  simp [joins]

-- The code with `R` rows whose columns are the indicators of the pairs, each taken twice.
private def code (R : ℕ) (items : List ι) (F : ι → List ℕ) (w : ℕ) :
    MinimumTrellisComplexityPermutationInstance :=
  ((joins items F ++ joins items F).length,
    (List.range R).map fun r => (joins items F ++ joins items F).map fun p =>
      decide (r = p.1) || decide (r = p.2), w)

private theorem wellFormed_code (hw : 0 < w) : WellFormed (code R items F w) := by
  refine ⟨fun row hrow => ?_, hw⟩
  obtain ⟨r, -, rfl⟩ := List.mem_map.mp hrow
  exact List.length_map _

private theorem column_code (j : Fin (code R items F w).1)
    (hj : (j : ℕ) < (joins items F ++ joins items F).length) :
    column (code R items F w) j = indicator _ (joins items F ++ joins items F)[(j : ℕ)] := by
  funext r
  have hr : (r : ℕ) < R := by simpa [code] using r.2
  simp only [column, code, indicator, List.getD_eq_getElem?_getD, List.getElem?_map,
    List.getElem?_range hr, List.getElem?_eq_getElem hj, Option.map_some, Option.getD_some,
    Bool.or_eq_true, decide_eq_true_eq]

open Classical in
-- The rows alive at time `t` when every set `F p` is placed at `time p`: the rows that lie in a
-- set placed at `t` or before and in a set placed at `t` or after.
private noncomputable def alive (R : ℕ) (items : List ι) (F : ι → List ℕ) (time : ι → ℕ)
    (t : ℕ) : Finset ℕ :=
  (Finset.range R).filter fun r =>
    (∃ p ∈ items, time p ≤ t ∧ r ∈ F p) ∧ ∃ p ∈ items, t ≤ time p ∧ r ∈ F p

private theorem mem_alive {time : ι → ℕ} {t r : ℕ} : r ∈ alive R items F time t ↔
    r < R ∧ (∃ p ∈ items, time p ≤ t ∧ r ∈ F p) ∧ ∃ p ∈ items, t ≤ time p ∧ r ∈ F p := by
  simp [alive]

-- The code has width at most `w` exactly when the sets can be placed at times such that at most
-- `w` rows are alive at every time.
private theorem feasible_code_iff :
    MinimumTrellisComplexityPermutationFeasible (code R items F w) ↔
      ∃ time : ι → ℕ, ∀ t, (alive R items F time t).card ≤ w := by
  have hz := column_code (R := R) (items := items) (F := F) (w := w)
  have hN : (code R items F w).1 = (joins items F ++ joins items F).length := rfl
  have hK : (code R items F w).2.1.length = R := by simp [code]
  have hw : (code R items F w).2.2 = w := rfl
  revert hz hN hK hw
  generalize code R items F w = i
  intro hz hN hK hw
  constructor
  · rintro ⟨π, hπ⟩
    have hdim (t : ℕ) : finrank (ZMod 2) ↥(pre (column i) π t ⊓ post (column i) π t) ≤ w := by
      rcases Nat.eq_zero_or_pos t with rfl | ht
      · have h : pre (column i) π 0 = ⊥ := by simp [pre]
        rw [h, bot_inf_eq, finrank_bot]
        exact Nat.zero_le w
      rcases le_or_gt t i.1 with htn | htn
      · exact (width_le_iff i π t w).mp (hw ▸ hπ t ht htn)
      · have h : {j : Fin i.1 | t ≤ (π.symm j : ℕ)} = ∅ :=
          Set.eq_empty_of_forall_notMem fun j hj => (htn.trans_le hj).not_ge (π.symm j).2.le
        have h' : post (column i) π t = ⊥ := by rw [post, h, Set.image_empty, span_empty]
        rw [h', inf_bot_eq, finrank_bot]
        exact Nat.zero_le w
    have hpair : ∀ p ∈ items, ∀ u ∈ F p, ∀ v ∈ F p,
        ∃ t, indicator i.2.1.length (u, v) ∈ pre (column i) π t ⊓ post (column i) π t := by
      intro p hp u hu v hv
      obtain ⟨m, hm, huv⟩ := List.getElem_of_mem (mem_joins.mpr ⟨p, hp, hu, hv⟩)
      have hj := hz ⟨m, by simp [hN]; omega⟩ (by simp; omega)
      have hj' := hz ⟨(joins items F).length + m, by simp [hN]; omega⟩ (by simp; omega)
      simp only [List.getElem_append_left hm, huv] at hj
      simp only [List.getElem_append_right (Nat.le_add_right _ m), Nat.add_sub_cancel_left,
        huv] at hj'
      obtain ⟨t, ht⟩ := exists_mem_of_twice π
        (Fin.ne_of_val_ne (by change m ≠ _ + m; omega)) (hj.trans hj'.symm)
      exact ⟨t, hj ▸ ht⟩
    have hset : ∀ p ∈ items, ∃ t, ∀ u ∈ F p,
        indicator i.2.1.length (u, u) ∈ pre (column i) π t ⊓ post (column i) π t := by
      intro p hp
      refine exists_common_cut_list (pre_mono _ _) (post_anti _ _)
        (x := fun u => indicator i.2.1.length (u, u)) fun u hu v hv => ?_
      rcases eq_or_ne u v with rfl | huv
      · obtain ⟨t, ht⟩ := hpair p hp u hu u hu
        exact ⟨t, ht, ht⟩
      · exact exists_common_cut (pre_mono _ _) (post_anti _ _) (hpair p hp u hu u hu)
          (hpair p hp v hv v hv) (by simpa only [indicator_add _ huv] using hpair p hp u hu v hv)
    choose! time htime using hset
    refine ⟨time, fun t => (card_le_finrank (fun r hr => ?_) fun r hr => ?_).trans (hdim t)⟩
    · exact hK ▸ (mem_alive.mp hr).1
    · obtain ⟨-, ⟨p, hp, hpt, hrp⟩, q, hq, hqt, hrq⟩ := mem_alive.mp hr
      exact ⟨pre_mono _ _ hpt (htime p hp r hrp).1, post_anti _ _ hqt (htime q hq r hrq).2⟩
  · rintro ⟨time, htime⟩
    have hcol (j : Fin i.1) : ∃ p ∈ items, ∀ r, column i j r ≠ 0 → (r : ℕ) ∈ F p := by
      have h := List.getElem_mem (l := joins items F ++ joins items F) (n := j) (hN ▸ j.2)
      rw [List.mem_append, or_self] at h
      obtain ⟨p, hp, h₁, h₂⟩ := mem_joins.mp h
      refine ⟨p, hp, fun r hr => ?_⟩
      rw [hz j (hN ▸ j.2)] at hr
      rcases eq_of_indicator_ne_zero hr with h | h
      · exact h ▸ h₁
      · exact h ▸ h₂
    -- Order the columns by the times of their sets.
    choose set hset hsupp using hcol
    have hmono := Tuple.monotone_sort (time ∘ set)
    refine ⟨Tuple.sort (time ∘ set), fun t ht htn => (width_le_iff i _ t _).mpr ?_⟩
    generalize Tuple.sort (time ∘ set) = π at hmono ⊢
    let s : Fin i.1 := ⟨t - 1, by omega⟩
    refine (finrank_le_card (A := alive R items F time (time (set (π s))))
      fun f hf r hr => mem_alive.mpr ⟨hK ▸ r.2, ?_, ?_⟩).trans (hw ▸ htime _)
    · refine support_of_mem_span (P := fun r => ∃ p ∈ items, time p ≤ time (set (π s)) ∧
        (r : ℕ) ∈ F p) ?_ hf.1 r hr
      rintro _ ⟨j, hj, rfl⟩ r hr
      refine ⟨set j, hset j, ?_, hsupp j r hr⟩
      have hj' : π.symm j ≤ s := Nat.le_sub_one_of_lt hj
      simpa using hmono hj'
    · refine support_of_mem_span (P := fun r => ∃ p ∈ items, time (set (π s)) ≤ time p ∧
        (r : ℕ) ∈ F p) ?_ hf.2 r hr
      rintro _ ⟨j, hj, rfl⟩ r hr
      refine ⟨set j, hset j, ?_, hsupp j r hr⟩
      have hj' : s ≤ π.symm j := (Nat.sub_le t 1).trans hj
      simpa using hmono hj'

end Code

/-! ### A hub and its attachments -/

-- The rows `0, …, c - 1` are the hub, and the other rows form blocks of `c` rows numbered from
-- `1`. The attachment `(b, T)` is the set of the hub rows in `T` and of the rows of block `b`; for
-- the pair `(0, [])` this set is the hub.
private def rowsOf (c : ℕ) (p : ℕ × List ℕ) : List ℕ :=
  p.2 ++ (List.range c).map (c * p.1 + ·)

private theorem mem_rowsOf {c : ℕ} (hc : 0 < c) {p : ℕ × List ℕ} {r : ℕ} :
    r ∈ rowsOf c p ↔ r ∈ p.2 ∨ r / c = p.1 := by
  simp only [rowsOf, List.mem_append, List.mem_map, List.mem_range]
  refine or_congr_right ⟨?_, fun h => ⟨r % c, Nat.mod_lt _ hc, h ▸ Nat.div_add_mod r c⟩⟩
  rintro ⟨s, hs, rfl⟩
  rw [Nat.mul_add_div hc, Nat.div_eq_of_lt hs, add_zero]

private def block (c b : ℕ) : Finset ℕ := (Finset.range c).image (c * b + ·)

private theorem mem_block {c : ℕ} (hc : 0 < c) {b r : ℕ} : r ∈ block c b ↔ r / c = b := by
  simpa [rowsOf, block] using mem_rowsOf hc (p := (b, [])) (r := r)

private theorem card_block (c b : ℕ) : (block c b).card = c := by
  rw [block, Finset.card_image_of_injective _ (add_right_injective _), Finset.card_range]

open Classical in
-- The hub rows in the attachments that satisfy `P`.
private noncomputable def cover (c : ℕ) (ps : List (ℕ × List ℕ)) (P : ℕ × List ℕ → Prop) :
    Finset ℕ :=
  (Finset.range c).filter fun r => ∃ p ∈ ps, P p ∧ r ∈ p.2

private theorem mem_cover {c : ℕ} {ps : List (ℕ × List ℕ)} {P : ℕ × List ℕ → Prop} {r : ℕ} :
    r ∈ cover c ps P ↔ r < c ∧ ∃ p ∈ ps, P p ∧ r ∈ p.2 := by
  simp [cover]

section Hub

variable {c h B : ℕ} {ps : List (ℕ × List ℕ)} (hc : 0 < c) (hb : ∀ p ∈ ps, 0 < p.1 ∧ p.1 < h)
include hc hb

-- Suppose that the attachments that satisfy `P` are placed on one side of the hub. When the one
-- closest to the hub is placed, its block and the hub rows of all of them are alive.
private theorem card_cover_le {time : ℕ × List ℕ → ℕ}
    (ht : ∀ t, (alive (h * c) ((0, []) :: ps) (rowsOf c) time t).card ≤ c + B)
    {P : ℕ × List ℕ → Prop} (hP : (∀ p ∈ ps, P p → time p ≤ time (0, [])) ∨
      ∀ p ∈ ps, P p → time (0, []) ≤ time p) : (cover c ps P).card ≤ B := by
  classical
  rcases (ps.toFinset.filter P).eq_empty_or_nonempty with hP₀ | hP₀
  · have h₀ : cover c ps P = ∅ := Finset.eq_empty_of_forall_notMem fun r hr => by
      obtain ⟨-, p, hp, hPp, -⟩ := mem_cover.mp hr
      exact Finset.filter_eq_empty_iff.mp hP₀ (List.mem_toFinset.mpr hp) hPp
    simp [h₀]
  obtain ⟨q, hq, hside⟩ : ∃ q ∈ ps, ∀ p ∈ ps, P p →
      time p ≤ time q ∧ time q ≤ time (0, []) ∨ time (0, []) ≤ time q ∧ time q ≤ time p := by
    have hmem {p} (hp : p ∈ ps) (hPp : P p) : p ∈ ps.toFinset.filter P :=
      Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hp, hPp⟩
    rcases hP with hP | hP
    · obtain ⟨q, hq, hmax⟩ := Finset.exists_max_image _ time hP₀
      obtain ⟨hq, hPq⟩ := Finset.mem_filter.mp hq
      rw [List.mem_toFinset] at hq
      exact ⟨q, hq, fun p hp hPp => Or.inl ⟨hmax p (hmem hp hPp), hP q hq hPq⟩⟩
    · obtain ⟨q, hq, hmin⟩ := Finset.exists_min_image _ time hP₀
      obtain ⟨hq, hPq⟩ := Finset.mem_filter.mp hq
      rw [List.mem_toFinset] at hq
      exact ⟨q, hq, fun p hp hPp => Or.inr ⟨hP q hq hPq, hmin p (hmem hp hPp)⟩⟩
  obtain ⟨hq₀, hq₁⟩ := hb q hq
  have hsub : cover c ps P ∪ block c q.1 ⊆
      alive (h * c) ((0, []) :: ps) (rowsOf c) time (time q) := by
    intro r hr
    rcases Finset.mem_union.mp hr with hr | hr
    · obtain ⟨hrc, p, hp, hPp, hrp⟩ := mem_cover.mp hr
      have hub : r ∈ rowsOf c (0, []) := (mem_rowsOf hc).mpr (Or.inr (Nat.div_eq_of_lt hrc))
      have hrp' : r ∈ rowsOf c p := (mem_rowsOf hc).mpr (Or.inl hrp)
      refine mem_alive.mpr ⟨hrc.trans_le (Nat.le_mul_of_pos_left c (by omega)), ?_⟩
      rcases hside p hp hPp with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
      · exact ⟨⟨p, List.mem_cons_of_mem _ hp, h₁, hrp'⟩, _, List.mem_cons_self, h₂, hub⟩
      · exact ⟨⟨_, List.mem_cons_self, h₁, hub⟩, p, List.mem_cons_of_mem _ hp, h₂, hrp'⟩
    · have hr' := (mem_block hc).mp hr
      have hrq : r ∈ rowsOf c q := (mem_rowsOf hc).mpr (Or.inr hr')
      have hq' := List.mem_cons_of_mem (0, []) hq
      exact mem_alive.mpr ⟨(Nat.div_lt_iff_lt_mul hc).mp (hr' ▸ hq₁), ⟨q, hq', le_rfl, hrq⟩,
        q, hq', le_rfl, hrq⟩
  have hdisj : Disjoint (cover c ps P) (block c q.1) :=
    Finset.disjoint_left.mpr fun r hr hr' => by
      have h₁ := Nat.div_eq_of_lt (mem_cover.mp hr).1
      have h₂ := (mem_block hc).mp hr'
      omega
  have hle := (Finset.card_le_card hsub).trans (ht _)
  rw [Finset.card_union_of_disjoint hdisj, card_block] at hle
  omega

-- The hub and its attachments can be placed at times with at most `c + B` rows alive at every time
-- exactly when the attachments split into two groups with at most `B` hub rows each: those placed
-- before the hub and those placed after it.
private theorem exists_time_iff (hT : ∀ p ∈ ps, ∀ r ∈ p.2, r < c)
    (hinj : ∀ p ∈ ps, ∀ q ∈ ps, p.1 = q.1 → p = q) :
    (∃ time, ∀ t, (alive (h * c) ((0, []) :: ps) (rowsOf c) time t).card ≤ c + B) ↔
      ∃ P : ℕ × List ℕ → Prop, (cover c ps P).card ≤ B ∧ (cover c ps fun p => ¬P p).card ≤ B := by
  classical
  constructor
  · rintro ⟨time, ht⟩
    exact ⟨fun p => time p ≤ time (0, []), card_cover_le hc hb ht (Or.inl fun _ _ h => h),
      card_cover_le hc hb ht (Or.inr fun _ _ h => (not_le.mp h).le)⟩
  · rintro ⟨P, hP, hP'⟩
    let time (p : ℕ × List ℕ) : ℕ := if p.1 = 0 then h else if P p then p.1 else h + p.1
    have h₀ : time (0, []) = h := rfl
    have h₁ {p} (hp : p ∈ ps) (hPp : P p) : time p = p.1 := by
      simp [time, (hb p hp).1.ne', hPp]
    have h₂ {p} (hp : p ∈ ps) (hPp : ¬P p) : time p = h + p.1 := by
      simp [time, (hb p hp).1.ne', hPp]
    -- A row outside the hub is alive only at the time of its attachment.
    have hout {t r : ℕ} (hr : r ∈ alive (h * c) ((0, []) :: ps) (rowsOf c) time t) (hrc : c ≤ r) :
        ∃ p ∈ ps, time p = t ∧ r / c = p.1 := by
      have key {p} (hp : p ∈ (0, []) :: ps) (hrp : r ∈ rowsOf c p) : p ∈ ps ∧ r / c = p.1 := by
        rcases List.mem_cons.mp hp with rfl | hp
        · have := ((mem_rowsOf hc).mp hrp).resolve_left List.not_mem_nil
          exact absurd (Nat.div_pos hrc hc) (by omega)
        · exact ⟨hp, ((mem_rowsOf hc).mp hrp).resolve_left fun h' => (hT p hp r h').not_ge hrc⟩
      obtain ⟨-, ⟨p, hp, hpt, hrp⟩, q, hq, hqt, hrq⟩ := mem_alive.mp hr
      obtain ⟨hp, hp'⟩ := key hp hrp
      obtain ⟨hq, hq'⟩ := key hq hrq
      obtain rfl := hinj p hp q hq (hp'.symm.trans hq')
      exact ⟨p, hp, le_antisymm hpt hqt, hp'⟩
    -- At a time `t < h` the block `t` and the hub rows of the first group cover the rows alive.
    have hbefore {t : ℕ} (hth : t < h) :
        alive (h * c) ((0, []) :: ps) (rowsOf c) time t ⊆ cover c ps P ∪ block c t := by
      intro r hr
      rw [Finset.mem_union, mem_block hc]
      rcases lt_or_ge r c with hrc | hrc
      · obtain ⟨-, ⟨p, hp, hpt, hrp⟩, -⟩ := mem_alive.mp hr
        rcases List.mem_cons.mp hp with rfl | hp
        · omega
        have hPp : P p := by
          by_contra hPp
          have := h₂ hp hPp
          omega
        have hp₀ := (hb p hp).1
        exact Or.inl (mem_cover.mpr ⟨hrc, p, hp, hPp, ((mem_rowsOf hc).mp hrp).resolve_right
          (by rw [Nat.div_eq_of_lt hrc]; omega)⟩)
      · obtain ⟨p, hp, hpt, hrp⟩ := hout hr hrc
        by_cases hPp : P p
        · exact Or.inr (by rw [hrp, ← h₁ hp hPp, hpt])
        · have := h₂ hp hPp
          omega
    -- At a time `t ≥ h` the block `t - h` and the hub rows of the second group do so.
    have hafter {t : ℕ} (hth : h ≤ t) : alive (h * c) ((0, []) :: ps) (rowsOf c) time t ⊆
        cover c ps (fun p => ¬P p) ∪ block c (t - h) := by
      intro r hr
      rw [Finset.mem_union, mem_block hc]
      rcases lt_or_ge r c with hrc | hrc
      · obtain ⟨-, -, p, hp, hpt, hrp⟩ := mem_alive.mp hr
        have hr₀ := Nat.div_eq_of_lt hrc
        rcases List.mem_cons.mp hp with rfl | hp
        · exact Or.inr (by omega)
        have hp₀ := hb p hp
        have hPp : ¬P p := by
          intro hPp
          have := h₁ hp hPp
          omega
        exact Or.inl (mem_cover.mpr
          ⟨hrc, p, hp, hPp, ((mem_rowsOf hc).mp hrp).resolve_right (by omega)⟩)
      · obtain ⟨p, hp, hpt, hrp⟩ := hout hr hrc
        have hp₀ := hb p hp
        by_cases hPp : P p
        · have := h₁ hp hPp
          omega
        · have := h₂ hp hPp
          exact Or.inr (by omega)
    refine ⟨time, fun t => ?_⟩
    rcases lt_or_ge t h with hth | hth
    · have := (Finset.card_le_card (hbefore hth)).trans (Finset.card_union_le _ _)
      rw [card_block] at this
      omega
    · have := (Finset.card_le_card (hafter hth)).trans (Finset.card_union_le _ _)
      rw [card_block] at this
      omega

end Hub

/-! ### The attachments of a DENSEST k-SUBGRAPH instance -/

open DensestKSubgraph (DensestKSubgraphInstance DensestKSubgraphFeasible)

section Edges

variable {s s' : ℕ} {es : List (ℕ × ℕ)}

-- The attachment of the edge at position `j`: its two ends, and the row `s + j` of its own.
private def edgeAt (s : ℕ) (es : List (ℕ × ℕ)) (j : ℕ) : ℕ × List ℕ :=
  (j + 1, [(es.getD j (0, 0)).1, (es.getD j (0, 0)).2, s + j])

private theorem mem_edgeAt {j r : ℕ} : r ∈ (edgeAt s es j).2 ↔
    r = (es.getD j (0, 0)).1 ∨ r = (es.getD j (0, 0)).2 ∨ r = s + j := by
  simp [edgeAt]

-- The attachments of a list of edges to a hub of `s + s'` rows: one for every edge, one with the
-- first `s` hub rows, and one with the last `s'` hub rows.
private def attachments (s s' : ℕ) (es : List (ℕ × ℕ)) : List (ℕ × List ℕ) :=
  es.zipIdx.map (fun x => (x.2 + 1, [x.1.1, x.1.2, s + x.2])) ++
    [(es.length + 1, List.range s), (es.length + 2, (List.range s').map (s + ·))]

private theorem mem_attachments {p : ℕ × List ℕ} :
    p ∈ attachments s s' es ↔ (∃ j < es.length, p = edgeAt s es j) ∨
      p = (es.length + 1, List.range s) ∨ p = (es.length + 2, (List.range s').map (s + ·)) := by
  have hz : es.zipIdx = (List.range es.length).map fun j => (es.getD j (0, 0), j) :=
    List.ext_getElem (by simp) fun j hj _ => by
      have h : j < es.length := by simpa using hj
      simp [List.getElem_zipIdx, List.getElem?_eq_getElem h]
  simp [attachments, hz, edgeAt, eq_comm]

private theorem mem_cover_attachments {P : ℕ × List ℕ → Prop} {r : ℕ} :
    r ∈ cover (s + s') (attachments s s' es) P ↔ r < s + s' ∧
      ((∃ j < es.length, P (edgeAt s es j) ∧ r ∈ (edgeAt s es j).2) ∨
        P (es.length + 1, List.range s) ∧ r < s ∨
        P (es.length + 2, (List.range s').map (s + ·)) ∧ s ≤ r) := by
  rw [mem_cover]
  refine and_congr_right fun hr => ⟨?_, ?_⟩
  · rintro ⟨p, hp, hPp, hrp⟩
    rcases mem_attachments.mp hp with ⟨j, hj, rfl⟩ | rfl | rfl
    · exact Or.inl ⟨j, hj, hPp, hrp⟩
    · exact Or.inr (Or.inl ⟨hPp, List.mem_range.mp hrp⟩)
    · obtain ⟨t, -, rfl⟩ := List.mem_map.mp hrp
      exact Or.inr (Or.inr ⟨hPp, Nat.le_add_right s t⟩)
  · rintro (⟨j, hj, hPp, hrp⟩ | ⟨hPp, hrp⟩ | ⟨hPp, hrp⟩)
    · exact ⟨_, mem_attachments.mpr (Or.inl ⟨j, hj, rfl⟩), hPp, hrp⟩
    · exact ⟨_, mem_attachments.mpr (Or.inr (Or.inl rfl)), hPp, List.mem_range.mpr hrp⟩
    · exact ⟨_, mem_attachments.mpr (Or.inr (Or.inr rfl)), hPp,
        List.mem_map.mpr ⟨r - s, List.mem_range.mpr (by omega), by omega⟩⟩

-- The ends of the edges at the positions in `J`.
private def endsOf (es : List (ℕ × ℕ)) (J : Finset ℕ) : Finset ℕ :=
  J.image (fun j => (es.getD j (0, 0)).1) ∪ J.image fun j => (es.getD j (0, 0)).2

private theorem mem_endsOf {J : Finset ℕ} {r : ℕ} : r ∈ endsOf es J ↔
    ∃ j ∈ J, r = (es.getD j (0, 0)).1 ∨ r = (es.getD j (0, 0)).2 := by
  simp only [endsOf, Finset.mem_union, Finset.mem_image, eq_comm (a := r), and_or_left, exists_or]

variable (hes : ∀ j < es.length, (es.getD j (0, 0)).1 < s ∧ (es.getD j (0, 0)).2 < s)
include hes

-- A group with the first special attachment only has the first `s` hub rows and a row per edge.
private theorem card_cover_first (hs' : es.length ≤ s') {P : ℕ × List ℕ → Prop} [DecidablePred P]
    (h₁ : P (es.length + 1, List.range s))
    (h₂ : ¬P (es.length + 2, (List.range s').map (s + ·))) :
    (cover (s + s') (attachments s s' es) P).card =
      s + ((Finset.range es.length).filter fun j => P (edgeAt s es j)).card := by
  have h : cover (s + s') (attachments s s' es) P = Finset.range s ∪
      ((Finset.range es.length).filter fun j => P (edgeAt s es j)).image (s + ·) := by
    ext r
    simp only [mem_cover_attachments, h₁, h₂, true_and, false_and, or_false, mem_edgeAt,
      Finset.mem_union, Finset.mem_range, Finset.mem_image, Finset.mem_filter]
    constructor
    · rintro ⟨-, ⟨j, hj, hP, hr⟩ | hr⟩
      · have := hes j hj
        rcases hr with rfl | rfl | rfl
        · exact Or.inl this.1
        · exact Or.inl this.2
        · exact Or.inr ⟨j, ⟨hj, hP⟩, rfl⟩
      · exact Or.inl hr
    · rintro (hr | ⟨j, ⟨hj, hP⟩, rfl⟩)
      · exact ⟨by omega, Or.inr hr⟩
      · exact ⟨by omega, Or.inl ⟨j, hj, hP, Or.inr (Or.inr rfl)⟩⟩
  rw [h, Finset.card_union_of_disjoint (Finset.disjoint_left.mpr (by simp; omega)),
    Finset.card_range, Finset.card_image_of_injective _ (add_right_injective s)]

-- A group with the second special attachment only has the last `s'` hub rows and the edge ends.
private theorem card_cover_second {P : ℕ × List ℕ → Prop} [DecidablePred P]
    (h₁ : ¬P (es.length + 1, List.range s))
    (h₂ : P (es.length + 2, (List.range s').map (s + ·))) :
    (cover (s + s') (attachments s s' es) P).card =
      (endsOf es ((Finset.range es.length).filter fun j => P (edgeAt s es j))).card + s' := by
  have h : cover (s + s') (attachments s s' es) P =
      endsOf es ((Finset.range es.length).filter fun j => P (edgeAt s es j)) ∪
        (Finset.range s').image (s + ·) := by
    ext r
    simp only [mem_cover_attachments, h₁, h₂, true_and, false_and, false_or, mem_edgeAt,
      Finset.mem_union, mem_endsOf, Finset.mem_image, Finset.mem_filter, Finset.mem_range]
    constructor
    · rintro ⟨hr, ⟨j, hj, hP, hr' | hr' | hr'⟩ | hr'⟩
      · exact Or.inl ⟨j, ⟨hj, hP⟩, Or.inl hr'⟩
      · exact Or.inl ⟨j, ⟨hj, hP⟩, Or.inr hr'⟩
      · exact Or.inr ⟨j, by omega, hr'.symm⟩
      · exact Or.inr ⟨r - s, by omega, by omega⟩
    · rintro (⟨j, ⟨hj, hP⟩, hr⟩ | ⟨t, ht, rfl⟩)
      · have := hes j hj
        exact ⟨by omega, Or.inl ⟨j, hj, hP, hr.imp_right Or.inl⟩⟩
      · exact ⟨by omega, Or.inr (by omega)⟩
  rw [h, Finset.card_union_of_disjoint, Finset.card_image_of_injective _ (add_right_injective s),
    Finset.card_range]
  refine Finset.disjoint_left.mpr fun r hr hr' => ?_
  obtain ⟨j, hj, hr⟩ := mem_endsOf.mp hr
  obtain ⟨t, -, rfl⟩ := Finset.mem_image.mp hr'
  have := hes j (Finset.mem_range.mp (Finset.mem_filter.mp hj).1)
  omega

end Edges

-- The number of entries of a list with a property, counted by position.
private theorem card_positions (l : List (ℕ × ℕ)) (f : ℕ × ℕ → Bool) :
    ((Finset.range l.length).filter fun j => f (l.getD j (0, 0)) = true).card =
      (l.filter f).length := by
  have h : (List.range l.length).map (fun j => l.getD j (0, 0)) = l :=
    List.ext_getElem (by simp) fun j _ hj => by simp [List.getElem?_eq_getElem hj]
  conv_rhs => rw [← h, List.filter_map, List.length_map]
  rfl

-- The number of edges to be found: `m`, or more than there are when `n < k` or `m` is too large.
private def quota (i : DensestKSubgraphInstance) : ℕ :=
  if i.2.2.1 ≤ i.1 ∧ i.2.2.2 ≤ i.2.1.length then i.2.2.2 else i.2.1.length + 1

-- The two groups of attachments with few hub rows amount to a set of `k` vertices with `m` edges:
-- the edges in the group of the second special attachment have at most `k` ends, and there are at
-- least `m` of them.
private theorem split_iff {ν n k m : ℕ} {es : List (ℕ × ℕ)} (hn : n ≤ ν) (hk : k < ν)
    (hes : ∀ j < es.length, (es.getD j (0, 0)).1 < n ∧ (es.getD j (0, 0)).2 < n) {s s' : ℕ}
    (hs : s = ν + quota (n, es, k, m)) (hs' : s' = es.length + (ν - k)) :
    (∃ P : ℕ × List ℕ → Prop, (cover (s + s') (attachments s s' es) P).card ≤ ν + es.length ∧
      (cover (s + s') (attachments s s' es) fun p => ¬P p).card ≤ ν + es.length) ↔
        DensestKSubgraphFeasible (n, es, k, m) := by
  classical
  have hes' : ∀ j < es.length, (es.getD j (0, 0)).1 < s ∧ (es.getD j (0, 0)).2 < s :=
    fun j hj => by have := hes j hj; omega
  constructor
  · have key (P : ℕ × List ℕ → Prop)
        (hP : (cover (s + s') (attachments s s' es) P).card ≤ ν + es.length)
        (hP' : (cover (s + s') (attachments s s' es) fun p => ¬P p).card ≤ ν + es.length)
        (h₁ : P (es.length + 1, List.range s)) : DensestKSubgraphFeasible (n, es, k, m) := by
      have h₂ : ¬P (es.length + 2, (List.range s').map (s + ·)) := by
        intro h₂
        have := (Finset.card_le_card fun r hr => mem_cover_attachments.mpr ⟨Finset.mem_range.mp hr,
          Or.inr ((lt_or_ge r s).imp (⟨h₁, ·⟩) (⟨h₂, ·⟩))⟩).trans hP
        rw [Finset.card_range] at this
        omega
      rw [card_cover_first hes' (by omega) h₁ h₂] at hP
      rw [card_cover_second hes' (not_not.mpr h₁) h₂] at hP'
      have hJ := (Finset.card_filter_add_card_filter_not (s := Finset.range es.length)
        fun j => P (edgeAt s es j)).trans (Finset.card_range _)
      set J := (Finset.range es.length).filter fun j => ¬P (edgeAt s es j)
      obtain ⟨hkn, hq⟩ : k ≤ n ∧ quota (n, es, k, m) = m := by
        by_cases h : k ≤ n ∧ m ≤ es.length
        · exact ⟨h.1, ite_eq_left h⟩
        · have : quota (n, es, k, m) = es.length + 1 := ite_eq_right h
          omega
      -- Complete the ends of the edges in `J` to `k` vertices.
      obtain ⟨S, hJS, hS, hSk⟩ := Finset.exists_subsuperset_card_eq (s := endsOf es J)
        (t := Finset.range n) (n := k)
        (fun r hr => by
          obtain ⟨j, hj, hr⟩ := mem_endsOf.mp hr
          have := hes j (Finset.mem_range.mp (Finset.mem_filter.mp hj).1)
          exact Finset.mem_range.mpr (by omega))
        (by omega) (by simpa using hkn)
      refine ⟨S, fun v hv => Finset.mem_range.mp (hS hv), hSk,
        es.filter fun x => decide (x.1 ∈ S) && decide (x.2 ∈ S), List.filter_sublist, ?_,
        fun x hx => by simpa using (List.mem_filter.mp hx).2⟩
      rw [← card_positions]
      refine le_trans (b := J.card) (by dsimp only; omega) (Finset.card_le_card fun j hj => ?_)
      exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hj).1, (Bool.and_eq_true _ _).mpr
        ⟨decide_eq_true (hJS (mem_endsOf.mpr ⟨j, hj, Or.inl rfl⟩)),
          decide_eq_true (hJS (mem_endsOf.mpr ⟨j, hj, Or.inr rfl⟩))⟩⟩
    rintro ⟨P, hP, hP'⟩
    by_cases h₁ : P (es.length + 1, List.range s)
    · exact key P hP hP' h₁
    · exact key (fun p => ¬P p) hP' (by simpa using hP) h₁
  · rintro ⟨S, hS, hSk, es', hsub, hm, hin⟩
    change S.card = k at hSk
    have hkn : k ≤ n := by
      simpa [hSk] using Finset.card_le_card (s := S) (t := Finset.range n)
        fun v hv => Finset.mem_range.mpr (hS v hv)
    have hq : quota (n, es, k, m) = m := ite_eq_left ⟨hkn, le_trans hm hsub.length_le⟩
    -- The edges with both ends in `S`.
    let f (x : ℕ × ℕ) : Bool := decide (x.1 ∈ S) && decide (x.2 ∈ S)
    have hJ : m ≤ ((Finset.range es.length).filter fun j => f (es.getD j (0, 0)) = true).card := by
      have h := (hsub.filter f).length_le
      rw [List.filter_eq_self.mpr fun x hx => by simpa [f] using hin x hx, ← card_positions] at h
      exact le_trans hm h
    let P (p : ℕ × List ℕ) : Prop := p.1 ≤ es.length + 1 ∧ ¬(p.1 ≤ es.length ∧
      f (es.getD (p.1 - 1) (0, 0)) = true)
    have hP {j : ℕ} (hj : j < es.length) : P (edgeAt s es j) ↔ ¬f (es.getD j (0, 0)) = true := by
      simp only [P, edgeAt, Nat.add_sub_cancel]
      constructor
      · exact fun h h' => h.2 ⟨hj, h'⟩
      · exact fun h => ⟨by omega, fun h' => h h'.2⟩
    have h₁ : P (es.length + 1, List.range s) := ⟨le_rfl, fun h => by simp at h⟩
    have h₂ : ¬P (es.length + 2, (List.range s').map (s + ·)) := fun h => by simp [P] at h
    have hcount := (Finset.card_filter_add_card_filter_not (s := Finset.range es.length)
      fun j => P (edgeAt s es j)).trans (Finset.card_range _)
    have hJ' : m ≤ ((Finset.range es.length).filter fun j => ¬P (edgeAt s es j)).card :=
      hJ.trans (Finset.card_le_card fun j hj => by
        obtain ⟨hj, hf⟩ := Finset.mem_filter.mp hj
        exact Finset.mem_filter.mpr ⟨hj, fun h => (hP (Finset.mem_range.mp hj)).mp h hf⟩)
    refine ⟨P, ?_, ?_⟩
    · rw [card_cover_first hes' (by omega) h₁ h₂]
      omega
    · rw [card_cover_second hes' (not_not.mpr h₁) h₂]
      have := Finset.card_le_card (s := endsOf es
        ((Finset.range es.length).filter fun j => ¬P (edgeAt s es j))) (t := S) fun r hr => by
          obtain ⟨j, hj, hr⟩ := mem_endsOf.mp hr
          obtain ⟨hj, hPj⟩ := Finset.mem_filter.mp hj
          have hf : (es.getD j (0, 0)).1 ∈ S ∧ (es.getD j (0, 0)).2 ∈ S := by
            simpa [f] using not_not.mp ((hP (Finset.mem_range.mp hj)).not.mp hPj)
          rcases hr with rfl | rfl
          · exact hf.1
          · exact hf.2
      omega

/-! ### The reduction -/

open MetaMathlibExt BitstringEncoding ComplexityTheory
open Cslib.Complexity Cslib.Complexity.Karp Cslib.Complexity.PolynomialEncoding
open Cslib.Complexity.DensestKSubgraph.Internal.CliqueCorrect
  (edgesOfBits cliqueToDensest cliqueDec_eq_densestKSubgraphDec wellFormed_edges)
open Cslib.Complexity.DensestKSubgraph.Internal.CliqueReduction (isPolyTime_cliqueToDensest)
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyEncode)

-- A bit string, used only for its length, and a DENSEST k-SUBGRAPH instance `(n, E, k, m)`. The
-- number `n` is written in binary, so the length `ν` of the bit string bounds it.
private abbrev Input := List Bool × DensestKSubgraphInstance

-- The hub rows of the two special attachments: `ν` rows for the vertices and a row for every edge
-- to be found, then a row for every edge and `ν - k` rows.
private def low (a : Input) : ℕ := a.1.length + quota a.2

private def high (a : Input) : ℕ := a.2.2.1.length + (a.1.length - a.2.2.2.1)

private def toCode (a : Input) : MinimumTrellisComplexityPermutationInstance :=
  code ((a.2.2.1.length + 3) * (low a + high a)) ((0, []) :: attachments (low a) (high a) a.2.2.1)
    (rowsOf (low a + high a)) (low a + high a + (a.1.length + a.2.2.1.length))

private theorem feasible_toCode_iff {x : List Bool} {n k m : ℕ} {es : List (ℕ × ℕ)}
    (hn : n ≤ x.length) (hk : k < x.length) (hes : ∀ e ∈ es, e.1 < n ∧ e.2 < n) :
    MinimumTrellisComplexityPermutationFeasible (toCode (x, n, es, k, m)) ↔
      DensestKSubgraphFeasible (n, es, k, m) := by
  have hes' : ∀ j < es.length, (es.getD j (0, 0)).1 < n ∧ (es.getD j (0, 0)).2 < n := by
    intro j hj
    rw [List.getD_eq_getElem _ _ hj]
    exact hes _ (List.getElem_mem hj)
  have hs : low (x, n, es, k, m) = x.length + quota (n, es, k, m) := rfl
  have hs' : high (x, n, es, k, m) = es.length + (x.length - k) := rfl
  rw [toCode]
  generalize low (x, n, es, k, m) = s at hs ⊢
  generalize high (x, n, es, k, m) = s' at hs' ⊢
  dsimp only
  rw [feasible_code_iff, exists_time_iff (by omega) ?_ ?_ ?_, split_iff hn hk hes' hs hs']
  · intro p hp
    rcases mem_attachments.mp hp with ⟨j, hj, rfl⟩ | rfl | rfl <;>
      simp only [edgeAt] <;> omega
  · intro p hp r hr
    rcases mem_attachments.mp hp with ⟨j, hj, rfl⟩ | rfl | rfl
    · have := hes' j hj
      rcases mem_edgeAt.mp hr with rfl | rfl | rfl <;> omega
    · have := List.mem_range.mp hr
      omega
    · obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hr
      have := List.mem_range.mp ht
      omega
  · intro p hp q hq h
    rcases mem_attachments.mp hp with ⟨j, hj, rfl⟩ | rfl | rfl <;>
      rcases mem_attachments.mp hq with ⟨j', hj', rfl⟩ | rfl | rfl <;>
      simp only [edgeAt] at h ⊢ <;> try omega
    obtain rfl : j = j' := by omega
    rfl

/-! ### Polynomial time -/

private theorem polyQuota : PolyRaw quota := by
  have he : PolyRaw fun i : DensestKSubgraphInstance => i.2.1.length :=
    PolyRaw.comp PolyRaw.snd_fst PolyRaw.length
  have hkm : PolyRaw fun i : DensestKSubgraphInstance => i.2.2 := PolyRaw.snd_snd
  have hk : PolyRaw fun i : DensestKSubgraphInstance => i.2.2.1 := PolyRaw.comp hkm PolyRaw.fst
  have hm : PolyRaw fun i : DensestKSubgraphInstance => i.2.2.2 := PolyRaw.comp hkm PolyRaw.snd
  have hle {f g : DensestKSubgraphInstance → ℕ} (hf : PolyRaw f) (hg : PolyRaw g) :
      PolyRaw fun i => decide (f i < g i + 1) :=
    PolyRaw.comp (PolyRaw.pair hf (PolyRaw.comp hg PolyRaw.succ)) PolyRaw.natLt
  refine (PolyRaw.ite (PolyRaw.boolOp and (hle hk PolyRaw.fst) (hle hm he)) hm
    (PolyRaw.comp he PolyRaw.succ)).congr fun i => ?_
  simp only [quota, Bool.and_eq_true, decide_eq_true_eq, Nat.lt_succ_iff]

private theorem polyShift {α : Type} [BitstringEncoding α] {f g : α → ℕ} (hf : PolyRaw f)
    (hg : PolyRaw fun a => List.range (g a)) :
    PolyRaw fun a => (List.range (g a)).map (f a + ·) :=
  PolyRaw.listMap (h := fun a => List.range (g a)) (f := fun a r => f a + r) hg
    (PolyRaw.natAdd (PolyRaw.comp PolyRaw.fst hf) PolyRaw.snd)

section

variable {α ι : Type} [BitstringEncoding α] [BitstringEncoding ι] {items : α → List ι}
  {F : α → ι → List ℕ} (hi : PolyRaw items) (hF : PolyRaw fun q : α × ι => F q.1 q.2)
include hi hF

private theorem polyJoins : PolyRaw fun a => joins (items a) (F a) := by
  have hF' : PolyRaw fun q : (α × ι) × ℕ => F q.1.1 q.1.2 :=
    PolyRaw.comp (f := fun q : (α × ι) × ℕ => q.1) PolyRaw.fst hF
  refine PolyRaw.listFlatMap (h := items)
    (f := fun a p => (F a p).flatMap fun u => (F a p).map fun v => (u, v)) hi ?_
  refine PolyRaw.listFlatMap (h := fun q : α × ι => F q.1 q.2)
    (f := fun q u => (F q.1 q.2).map fun v => (u, v)) hF ?_
  exact PolyRaw.listMap (h := fun q : (α × ι) × ℕ => F q.1.1 q.1.2) (f := fun q v => (q.2, v)) hF'
    (PolyRaw.pair (PolyRaw.comp PolyRaw.fst PolyRaw.snd) PolyRaw.snd)

private theorem polyCode {R w : α → ℕ} (hR : PolyRaw fun a => List.range (R a)) (hw : PolyRaw w) :
    PolyRaw fun a => code (R a) (items a) (F a) (w a) := by
  have hj := PolyRaw.append (polyJoins hi hF) (polyJoins hi hF)
  have hr : PolyRaw fun q : (α × ℕ) × (ℕ × ℕ) => q.1.2 := PolyRaw.comp PolyRaw.fst PolyRaw.snd
  have hrow : PolyRaw fun q : α × ℕ =>
      (joins (items q.1) (F q.1) ++ joins (items q.1) (F q.1)).map fun p =>
        decide (q.2 = p.1) || decide (q.2 = p.2) :=
    PolyRaw.listMap (h := fun q : α × ℕ => joins (items q.1) (F q.1) ++ joins (items q.1) (F q.1))
      (f := fun q p => decide (q.2 = p.1) || decide (q.2 = p.2))
      (PolyRaw.comp (f := fun q : α × ℕ => q.1) PolyRaw.fst hj)
      (PolyRaw.boolOp or
        (PolyRaw.comp (PolyRaw.pair hr (PolyRaw.comp PolyRaw.snd PolyRaw.fst)) PolyRaw.natEq)
        (PolyRaw.comp (PolyRaw.pair hr (PolyRaw.comp PolyRaw.snd PolyRaw.snd)) PolyRaw.natEq))
  exact PolyRaw.pair (PolyRaw.comp hj PolyRaw.length) (PolyRaw.pair
    (PolyRaw.listMap (h := fun a => List.range (R a)) (f := fun a r =>
      (joins (items a) (F a) ++ joins (items a) (F a)).map fun p =>
        decide (r = p.1) || decide (r = p.2)) hR hrow) hw)

end

-- The size of the hub and the number of blocks are at most the length of the encoded input.
private theorem size_le (a : Input) :
    low a + high a ≤ (bitEncode a).length ∧ a.2.2.1.length + 3 ≤ (bitEncode a).length := by
  obtain ⟨x, n, es, k, m⟩ := a
  have h₁ := PolyRaw.length_le_encode_list x
  have h₂ := PolyRaw.length_le_encode_list es
  have h₃ : quota (n, es, k, m) ≤ es.length + 1 := by
    unfold quota
    split_ifs with h
    · exact h.2.trans (Nat.le_succ _)
    · exact le_rfl
  simp only [PolyRaw.encode_pair, List.length_append, length_delimit, low, high]
  omega

private theorem polyToCode : PolyRaw toCode := by
  have hx : PolyRaw fun a : Input => a.1.length := PolyRaw.comp PolyRaw.fst PolyRaw.length
  have hi : PolyRaw fun a : Input => a.2 := PolyRaw.snd
  have hi' : PolyRaw fun a : Input => a.2.2 := PolyRaw.comp hi PolyRaw.snd
  have hes : PolyRaw fun a : Input => a.2.2.1 := PolyRaw.comp hi' PolyRaw.fst
  have he : PolyRaw fun a : Input => a.2.2.1.length := PolyRaw.comp hes PolyRaw.length
  have hk : PolyRaw fun a : Input => a.2.2.2.1 :=
    PolyRaw.comp (f := fun a : Input => a.2.2) hi' PolyRaw.snd_fst
  have hs : PolyRaw low := PolyRaw.natAdd hx (PolyRaw.comp hi polyQuota)
  have hs' : PolyRaw high := PolyRaw.natAdd he (PolyRaw.natSub hx hk)
  have hc : PolyRaw fun a => low a + high a := PolyRaw.natAdd hs hs'
  have hrange {f : Input → ℕ} (hf : PolyRaw f) (h : ∀ a, f a ≤ low a + high a) :
      PolyRaw fun a => List.range (f a) :=
    PolyRaw.range hf Polynomial.X fun a => by
      rw [Polynomial.eval_X]
      exact (h a).trans (size_le a).1
  have hR : PolyRaw fun a : Input => List.range ((a.2.2.1.length + 3) * (low a + high a)) :=
    PolyRaw.range (PolyRaw.natMul (PolyRaw.natAdd he (PolyRaw.const 3)) hc)
      (Polynomial.X * Polynomial.X) fun a => by
        rw [Polynomial.eval_mul, Polynomial.eval_X]
        exact Nat.mul_le_mul (size_le a).2 (size_le a).1
  -- The attachments.
  have hx₁ : PolyRaw fun q : Input × ((ℕ × ℕ) × ℕ) => q.2.1 := PolyRaw.snd_fst
  have hx₂ : PolyRaw fun q : Input × ((ℕ × ℕ) × ℕ) => q.2.2 := PolyRaw.snd_snd
  have hedge : PolyRaw fun q : Input × ((ℕ × ℕ) × ℕ) =>
      (q.2.2 + 1, [q.2.1.1, q.2.1.2, low q.1 + q.2.2]) :=
    PolyRaw.pair (PolyRaw.comp hx₂ PolyRaw.succ)
      (PolyRaw.cons (PolyRaw.comp hx₁ PolyRaw.fst) (PolyRaw.cons (PolyRaw.comp hx₁ PolyRaw.snd)
        (PolyRaw.singleton (PolyRaw.natAdd (PolyRaw.comp PolyRaw.fst hs) hx₂))))
  have hatt : PolyRaw fun a : Input => attachments (low a) (high a) a.2.2.1 :=
    PolyRaw.append
      (PolyRaw.listMap (h := fun a : Input => a.2.2.1.zipIdx)
        (f := fun a x => (x.2 + 1, [x.1.1, x.1.2, low a + x.2]))
        (PolyRaw.comp hes PolyRaw.zipIdx) hedge)
      (PolyRaw.cons (PolyRaw.pair (PolyRaw.natAdd he (PolyRaw.const 1))
        (hrange hs fun a => Nat.le_add_right _ _))
        (PolyRaw.singleton (PolyRaw.pair (PolyRaw.natAdd he (PolyRaw.const 2))
          (polyShift hs (hrange hs' fun a => Nat.le_add_left _ _)))))
  -- The rows of an attachment.
  have hc' : PolyRaw fun q : Input × (ℕ × List ℕ) => low q.1 + high q.1 :=
    PolyRaw.comp (f := fun q : Input × (ℕ × List ℕ) => q.1) PolyRaw.fst hc
  have hblock : PolyRaw fun q : Input × (ℕ × List ℕ) => (low q.1 + high q.1) * q.2.1 :=
    PolyRaw.natMul hc' PolyRaw.snd_fst
  have hrange' : PolyRaw fun q : Input × (ℕ × List ℕ) => List.range (low q.1 + high q.1) :=
    PolyRaw.comp (f := fun q : Input × (ℕ × List ℕ) => q.1) PolyRaw.fst
      (hrange hc fun a => le_rfl)
  have hT : PolyRaw fun q : Input × (ℕ × List ℕ) => q.2.2 := PolyRaw.snd_snd
  have hF : PolyRaw fun q : Input × (ℕ × List ℕ) => rowsOf (low q.1 + high q.1) q.2 :=
    PolyRaw.append hT (polyShift hblock hrange')
  exact polyCode (PolyRaw.cons (PolyRaw.const (0, [])) hatt) hF hR
    (PolyRaw.natAdd hc (PolyRaw.natAdd hx he))

/-! ### The map on bit strings -/

-- An instance with bound `0`, which is malformed: a no-instance.
private def noInst : MinimumTrellisComplexityPermutationInstance := (0, [], 0)

-- The conversion of `x` to a DENSEST k-SUBGRAPH instance, or to the empty string when `x` is not a
-- graph instance, is decoded together with `x`.
private def reduce (x : List Bool) : List Bool :=
  bitEncode ((bitDecode (α := Input) (delimit (bitEncode x) ++ cliqueToDensest x)).elim noInst
    toCode)

private theorem polyReduce : IsPolyTime reduce :=
  have hnat := polyCanonical_prod polyCanonical_nat polyCanonical_nat
  have hnat' := FrameLoop.polyDecodable_prod FrameLoop.polyDecodable_nat FrameLoop.polyDecodable_nat
  ((FrameLoop.polyPack polyEncode isPolyTime_cliqueToDensest).comp (PolyRaw.decodeElim
    (polyCanonical_prod (polyCanonical_list polyCanonical_bool)
      (polyCanonical_prod polyCanonical_nat (polyCanonical_prod (polyCanonical_list hnat) hnat)))
    (FrameLoop.polyDecodable_prod (FrameLoop.polyDecodable_list FrameLoop.polyDecodable_bool)
      (FrameLoop.polyDecodable_prod FrameLoop.polyDecodable_nat
        (FrameLoop.polyDecodable_prod (FrameLoop.polyDecodable_list hnat') hnat')))
    polyToCode noInst)).comp polyEncode

private theorem rejects_unparsed {x : List Bool} (hx : cliqueToDensest x = []) :
    minimumTrellisComplexityPermutationDec (reduce x) = false := by
  have hnone : bitDecode (α := Input) (delimit (bitEncode x) ++ []) = none :=
    Option.eq_none_iff_forall_ne_some.mpr fun a ha => by
      have h := (FrameLoop.decode_pair_fields ha).2
      rw [FrameLoop.afterFrame_delimit] at h
      exact Option.some_ne_none _ h.symm
  rw [reduce, hx, hnone]
  simp [minimumTrellisComplexityPermutationDec, noInst, WellFormed]

private theorem reduce_correct (x : List Bool) :
    cliqueDec x = minimumTrellisComplexityPermutationDec (reduce x) := by
  rw [cliqueDec_eq_densestKSubgraphDec]
  rcases hx : decodeKG x with _ | ⟨k, n, bits⟩
  · have h : cliqueToDensest x = [] := by simp [cliqueToDensest, hx]
    rw [rejects_unparsed h, h]
    rfl
  obtain rfl := decodeKG_eq_some_iff.mp hx
  by_cases hb : bits.length = (pairs n).length
  · have hlen : k + n < (encodeKG k n bits).length := by simp [encodeKG]
    have hwf := wellFormed_edges n k bits
    have hwf' : WellFormed (toCode (encodeKG k n bits, n, edgesOfBits n bits, k, k.choose 2)) :=
      wellFormed_code (by dsimp only; omega)
    rw [reduce, show cliqueToDensest (encodeKG k n bits) =
      bitEncode (n, edgesOfBits n bits, k, k.choose 2) by simp [cliqueToDensest, hb],
      ← PolyRaw.encode_pair, bitDecode_bitEncode, Option.elim_some]
    simp only [DensestKSubgraph.densestKSubgraphDec, minimumTrellisComplexityPermutationDec,
      bitDecode_bitEncode]
    rw [decide_eq_decide, and_iff_right hwf, and_iff_right hwf',
      feasible_toCode_iff (by omega) (by omega) fun e he => ⟨(hwf.2 e he).1, (hwf.2 e he).2.1⟩]
  · have h : cliqueToDensest (encodeKG k n bits) = [] := by simp [cliqueToDensest, hb]
    rw [rejects_unparsed h, h]
    rfl

/-- **SAT reduces to MINIMUM TRELLIS COMPLEXITY UNDER COORDINATE PERMUTATION.** The reduction is
polynomial-time and preserves the decision on every bit string.

For the underlying NP-hardness result: Kashyap (2008), Corollary 3.3 and Section 4. -/
public theorem satDec_polyManyOneRed_minimumTrellisComplexityPermutation :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec minimumTrellisComplexityPermutationDec :=
  satDec_polyManyOneRed_cliqueDec.trans ⟨reduce, polyReduce, reduce_correct⟩

end MetaMathlibExt.Complexity.NPComplete.MinimumTrellisComplexityPermutation
