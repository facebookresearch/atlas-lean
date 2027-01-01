/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.SteinerRatio.Tables
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Reading a checked subdivision in the plane

For each plan, a nonnegative linear combination of the generators gives the same
combination of junctions and ray parameters. The excess over the plan's own budget
is subadditive in these joint variables. A nonpositive weighted sum of excesses
therefore gives a feasible plan at every point of the cone, with the choice allowed
to vary from point to point.
-/

@[expose] public section

namespace MathlibExt.Geometry.SteinerRatio

private theorem Frame.pos_add (f : Frame) (x y : Arm → ℝ) (i : Site) :
    f.pos (x + y) i = f.pos x i + f.pos y i := by
  unfold Frame.pos
  rw [← map_add]
  congr 1
  cases i <;> ext <;> simp [coords] <;> ring

private theorem Frame.pos_smul (f : Frame) (c : ℝ) (x : Arm → ℝ) (i : Site) :
    f.pos (c • x) i = c • f.pos x i := by
  unfold Frame.pos
  rw [← map_smul]
  congr 1
  cases i <;> ext <;> simp [coords] <;> ring

private theorem charge_add (x y d e : Plane) (a b c k : ℝ) :
    charge (x + y) d e (a + c) (b + k) ≤ charge x d e a b + charge y d e c k := by
  unfold charge
  rw [add_smul, add_smul, add_sub_add_comm, add_sub_add_comm]
  refine max_le ?_ (max_le ?_ ?_)
  · exact (by linarith only [norm_add_le x y] :
      206 * ‖x + y‖ ≤ 206 * ‖x‖ + 206 * ‖y‖).trans (add_le_add
        (le_max_left ..) (le_max_left ..))
  · apply le_trans _ (add_le_add ((le_max_left ..).trans (le_max_right ..))
      ((le_max_left ..).trans (le_max_right ..)))
    linarith only [norm_add_le (x - a • d) (y - c • d)]
  · apply le_trans _ (add_le_add ((le_max_right ..).trans (le_max_right ..))
      ((le_max_right ..).trans (le_max_right ..)))
    linarith only [norm_add_le (x - b • e) (y - k • e)]

private theorem charge_smul (x d e : Plane) (a b c : ℝ) (hc : 0 ≤ c) :
    charge (c • x) d e (c * a) (c * b) = c * charge x d e a b := by
  simp only [charge, mul_smul, ← smul_sub, norm_smul, Real.norm_of_nonneg hc,
    mul_max_of_nonneg _ _ hc, mul_left_comm c]

private theorem Frame.gap_add (f : Frame) (p : Plan) (x y : Arm → ℝ) (u v : Witness) :
    f.gap p (x + y) (u + v) ≤ f.gap p x u + f.gap p y v := by
  unfold Frame.gap
  dsimp only [Prod.fst_add]
  have eb : (p.bill.map (x + y)).sum = (p.bill.map x).sum + (p.bill.map y).sum :=
    List.sum_map_add (l := p.bill) (f := x) (g := y)
  rw [sub_add_sub_comm, eb, mul_add, add_add_add_comm,
    add_add_add_comm (List.sum (List.map _ p.pay)), ← List.sum_map_add,
    ← List.sum_map_add, ← List.sum_map_add]
  refine sub_le_sub (add_le_add (add_le_add ?_ ?_) ?_) le_rfl
  · refine List.sum_le_sum fun i _ => ?_
    rw [f.pos_add, f.pos_add, add_sub_add_comm, ← mul_add]
    exact mul_le_mul_of_nonneg_left (norm_add_le ..) (by norm_num)
  · refine List.sum_le_sum fun i _ => ?_
    rw [f.pos_add, add_sub_add_comm, ← mul_add]
    exact mul_le_mul_of_nonneg_left (norm_add_le ..) (by norm_num)
  · refine List.sum_le_sum fun g _ => ?_
    simp only [Frame.toll, f.pos_add, add_sub_add_comm, Prod.snd_add, Pi.add_apply,
      Prod.fst_add]
    exact charge_add ..

private theorem Frame.gap_smul (f : Frame) (p : Plan) (x : Arm → ℝ) (u : Witness)
    (c : ℝ) (hc : 0 ≤ c) : f.gap p (c • x) (c • u) = c * f.gap p x u := by
  have eb : (p.bill.map (c • x)).sum = c * (p.bill.map x).sum :=
    List.sum_map_mul_left p.bill x c
  have et : f.toll (f.pos (c • x)) (c • u) = fun g => c * f.toll (f.pos x) u g := by
    funext g
    simp only [Frame.toll, f.pos_smul, Prod.smul_snd, Pi.smul_apply, Prod.smul_fst,
      smul_eq_mul, ← smul_sub, charge_smul _ _ _ _ _ _ hc]
  simp only [Frame.gap, et, eb, f.pos_smul, Prod.smul_fst, ← smul_sub,
    norm_smul, Real.norm_of_nonneg hc,
    mul_left_comm 206 c, mul_left_comm 250 c, List.sum_map_mul_left, mul_sub, mul_add]

/-- Membership in the nonnegative span of the listed integral rays. -/
def InCone (r : Rays) (x : Arm → ℝ) : Prop :=
  ∃ c : ℕ → ℝ, 0 ≤ c ∧ x = ∑ i ∈ Finset.range r.length, c i • realRay (r[i]?.getD 0)

/-- A plan from the list has a feasible junction and ray parameters within its own budget. -/
def Affordable (f : Frame) (ps : List Plan) (x : Arm → ℝ) : Prop :=
  ∃ p ∈ ps, ∃ u : Witness, Feasible u ∧ f.gap p x u ≤ 0


private def pick (ps : List Plan) (e : ℕ × ℕ) := ps[e.1]?.getD ⟨[], [], [], []⟩

private def Mixed (f : Frame) (ps : List Plan) (w : List (ℕ × ℕ)) (x : Arm → ℝ) : Prop :=
  ∃ u : ℕ × ℕ → Witness, (∀ e, Feasible (u e)) ∧
    (w.map fun e => (e.2 : ℝ) * f.gap (pick ps e) x (u e)).sum ≤ 0

private theorem mixed_add {f : Frame} {ps : List Plan} {w : List (ℕ × ℕ)} {x y : Arm → ℝ}
    (hx : Mixed f ps w x) (hy : Mixed f ps w y) : Mixed f ps w (x + y) := by
  obtain ⟨u, hu, hx⟩ := hx
  obtain ⟨v, hv, hy⟩ := hy
  refine ⟨u + v, fun e g =>
    ⟨add_nonneg (hu e g).1 (hv e g).1, add_nonneg (hu e g).2 (hv e g).2⟩, ?_⟩
  have h := add_nonpos hx hy
  rw [← List.sum_map_add] at h
  refine (List.sum_le_sum ?_).trans h
  intro i _
  rw [← mul_add]
  exact mul_le_mul_of_nonneg_left (f.gap_add ..) (Nat.cast_nonneg _)

private theorem mixed_smul {f : Frame} {ps : List Plan} {w : List (ℕ × ℕ)} {x : Arm → ℝ}
    (hx : Mixed f ps w x) {c : ℝ} (hc : 0 ≤ c) : Mixed f ps w (c • x) := by
  obtain ⟨u, hu, hx⟩ := hx
  refine ⟨c • u, fun e => ?_, ?_⟩
  · intro g
    exact ⟨mul_nonneg hc ((hu e) g).1, mul_nonneg hc ((hu e) g).2⟩
  · simp only [Pi.smul_apply, f.gap_smul _ _ _ _ hc, mul_left_comm _ c, List.sum_map_mul_left]
    exact mul_nonpos_of_nonneg_of_nonpos hc hx

private theorem mixed_ray (f : Frame) (ps : List Plan) (w : List (ℕ × ℕ)) (l : Arm → ℤ)
    (h : (w.map fun e => (e.2 : ℤ) * excess l (pick ps e)).sum ≤ 0) :
    Mixed f ps w (realRay l) := by
  choose u hu hb using fun e => f.realize (pick ps e) l
  refine ⟨u, hu, ?_⟩
  have hc : ((w.map fun e => (e.2 : ℤ) * excess l (pick ps e)).sum : ℝ) ≤ 0 := by
    exact_mod_cast h
  simp only [Int.cast_list_sum, List.map_map, Function.comp_def, Int.cast_mul,
    Int.cast_natCast] at hc
  exact (List.sum_le_sum fun e _ => mul_le_mul_of_nonneg_left (hb e) (Nat.cast_nonneg _)).trans hc

/-- On a cone whose weights pass the leaf check, each real length vector admits
a listed plan with feasible witnesses and nonpositive excess in any frame. -/
theorem affordable_of_leaf (f : Frame) {ps : List Plan} {r : Rays} {w : List (ℕ × ℕ)}
    {x : Arm → ℝ} (h : checkLeaf ps r w = true) (hx : InCone r x) : Affordable f ps x := by
  simp only [checkLeaf, Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff,
    List.all_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨hn, hw⟩, hr⟩ := h
  obtain ⟨c, hc, rfl⟩ := hx
  have mix (s : Finset ℕ) (hs : s ⊆ Finset.range r.length) :
      Mixed f ps w (∑ i ∈ s, c i • realRay (r[i]?.getD 0)) := by
    induction s using Finset.induction_on with
    | empty =>
      rw [Finset.sum_empty]
      refine ⟨0, fun _ => le_rfl, ?_⟩
      have hz (p : Plan) : f.gap p 0 0 = 0 := by
        simpa using f.gap_smul p 0 0 0 le_rfl
      simp [hz]
    | @insert i s hi ih =>
      rw [Finset.sum_insert hi]
      apply mixed_add _ (ih ((Finset.subset_insert ..).trans hs))
      have hi' := Finset.mem_range.mp (hs (Finset.mem_insert_self i s))
      apply mixed_smul _ (hc i)
      rw [List.getElem?_eq_getElem hi']
      exact mixed_ray f ps w _ (hr _ (List.getElem_mem hi'))
  obtain ⟨u, hu, hsum⟩ := mix _ (Finset.Subset.refl _)
  by_contra hh
  apply (not_lt.mpr hsum)
  refine List.sum_pos _ ?_ (by simpa using hn)
  intro z hz
  obtain ⟨e, he, rfl⟩ := List.mem_map.mp hz
  obtain ⟨hi, hp⟩ := hw e he
  have hm : pick ps e ∈ ps := by
    rw [pick, List.getElem?_eq_getElem hi]
    exact List.getElem_mem hi
  exact mul_pos (by exact_mod_cast hp) (lt_of_not_ge fun hle => hh ⟨_, hm, _, hu e, hle⟩)

private theorem replace_ray {r : Rays} {c : ℕ → ℝ} (hc : 0 ≤ c)
    {i j : ℕ} (hi : i < r.length) (hj : j < r.length) (hne : i ≠ j) (hle : c i ≤ c j)
    (m : Arm → ℤ) (hm : (2 : ℝ) • realRay m =
      realRay (r[i]?.getD 0) + realRay (r[j]?.getD 0)) :
    InCone (r.set i m) (∑ k ∈ Finset.range r.length, c k • realRay (r[k]?.getD 0)) := by
  let a := fun k => if i = k then 2 * c i else if j = k then c j - c i else c k
  refine ⟨a, fun k => ?_, ?_⟩
  · dsimp only [a, Pi.zero_apply]
    split
    · exact mul_nonneg (by norm_num) (hc _)
    · split
      · exact sub_nonneg.mpr hle
      · exact hc _
  rw [List.length_set]
  let s := Finset.range r.length
  have hi' : i ∈ s := Finset.mem_range.mpr hi
  have hj' : j ∈ s.erase i := Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_range.mpr hj⟩
  rw [← Finset.add_sum_erase s _ hi', ← Finset.add_sum_erase s _ hi',
    ← Finset.add_sum_erase (s.erase i) _ hj', ← Finset.add_sum_erase (s.erase i) _ hj',
    ← add_assoc, ← add_assoc]
  congr 1
  · simp only [a, List.getElem?_set, hi, hne, ↓reduceIte, Option.getD_some]
    rw [mul_comm, mul_smul, hm]
    module
  · refine Finset.sum_congr rfl fun k hk => ?_
    obtain ⟨hk', hk⟩ := Finset.mem_erase.mp hk
    simp [a, hk'.symm, (Finset.mem_erase.mp hk).1.symm]

private theorem split_cone {r : Rays} {i j : ℕ} {x : Arm → ℝ}
    (hd : divisible r i j = true) (h : InCone r x) :
    InCone (r.set i (middle r i j)) x ∨ InCone (r.set j (middle r i j)) x := by
  simp only [divisible, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hd
  obtain ⟨⟨hi, hj⟩, hs⟩ := hd
  have hm (k : Arm) := hs k (by cases k <;> simp)
  by_cases hne : i = j
  · subst j
    have he : middle r i i = r[i] := by
      funext k
      have e := hm k
      rw [List.getElem?_eq_getElem hi, Option.getD_some] at e
      omega
    left
    rw [he, List.set_getElem_self]
    exact h
  have he : (2 : ℝ) • realRay (middle r i j) =
      realRay (r[i]?.getD 0) + realRay (r[j]?.getD 0) := by
    funext k
    simp only [realRay, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    exact_mod_cast hm k
  obtain ⟨c, hc, rfl⟩ := h
  rcases le_total (c i) (c j) with hle | hle
  · exact Or.inl (replace_ray hc hi hj hne hle _ he)
  · exact Or.inr (replace_ray hc hj hi (Ne.symm hne) hle _ (he.trans (add_comm ..)))

/-- Every vector in a cone with a checked subdivision admits a feasible plan
from its list within that plan's budget, in any frame. -/
private theorem Certified.affordable (f : Frame) {ps : List Plan} {r : Rays} {x : Arm → ℝ}
    (h : Certified ps r) (hx : InCone r x) : Affordable f ps x := by
  obtain ⟨t, ht⟩ := h
  induction t generalizing r with
  | leaf w => exact affordable_of_leaf f ht hx
  | split i j a b ha hb =>
    simp only [Cut.check, Bool.and_eq_true] at ht
    exact (split_cone ht.1.1 hx).elim (fun h => ha h ht.1.2) (fun h => hb h ht.2)

private theorem InCone.ray {r : Rays} {u : Arm → ℤ} (h : u ∈ r)
    (a : ℝ) (ha : 0 ≤ a) : InCone r (a • realRay u) := by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem h
  refine ⟨fun j => if i = j then a else 0, fun j => ?_, ?_⟩
  · dsimp only [Pi.zero_apply]; split <;> simp [ha]
  · simp [ite_smul, Finset.sum_ite_eq, hi]

private theorem InCone.add {r : Rays} {x y : Arm → ℝ} (h : InCone r x) (g : InCone r y) :
    InCone r (x + y) := by
  obtain ⟨a, ha, rfl⟩ := h
  obtain ⟨b, hb, rfl⟩ := g
  exact ⟨a + b, fun i => add_nonneg (ha i) (hb i), by
    simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]⟩

private def block (second swap : Bool) (a b c : ℝ) :=
  let x := if swap then b else a
  let y := if swap then a else b
  if second then arms 0 0 0 c y x else arms x y c 0 0 0

private theorem sorted_block (second swap : Bool) (a b c : ℝ)
    (hab : a ≤ b) (hb : b ≤ 3 * a) (hc : 0 ≤ c) (hca : c ≤ 5 * a) :
    ∃ i : Fin 4, ∀ r : Rays, fan second i ⊆ r → InCone r (block second swap a b c) := by
  rcases le_total ((b - a) / 2 + c / 5) a with h | h
  · let i : Fin 4 := if swap then 1 else 0
    refine ⟨i, fun r hr => ?_⟩
    let v := fan second i
    have hlen : v.length = 3 := by cases swap <;> simp [v, i, fan]
    have h₀ := InCone.ray (hr (List.getElem_mem (l := v) (n := 0) (by omega)))
      ((a - (b - a) / 2 - c / 5) / 541165879296) (by linarith)
    have h₁ := InCone.ray (hr (List.getElem_mem (l := v) (n := 1) (by omega)))
      ((b - a) / 2 / 270582939648) (by linarith)
    have h₂ := InCone.ray (hr (List.getElem_mem (l := v) (n := 2) (by omega)))
      (c / 5 / 154618822656) (by linarith)
    refine Eq.mp (congrArg (InCone r) ?_) ((h₀.add h₁).add h₂)
    funext k
    cases swap <;> cases second <;> cases k <;> norm_num [block, v, i, fan, realRay, arms] <;>
      ring
  · let i : Fin 4 := if swap then 3 else 2
    refine ⟨i, fun r hr => ?_⟩
    let v := fan second i
    have hlen : v.length = 3 := by cases swap <;> simp [v, i, fan]
    have h₀ := InCone.ray (hr (List.getElem_mem (l := v) (n := 0) (by omega)))
      ((a - c / 5) / 270582939648) (by linarith)
    have h₁ := InCone.ray (hr (List.getElem_mem (l := v) (n := 1) (by omega)))
      ((a - (b - a) / 2) / 154618822656) (by linarith)
    have h₂ := InCone.ray (hr (List.getElem_mem (l := v) (n := 2) (by omega)))
      (((b - a) / 2 + c / 5 - a) / 120259084288) (by linarith)
    refine Eq.mp (congrArg (InCone r) ?_) ((h₀.add h₁).add h₂)
    funext k
    cases swap <;> cases second <;> cases k <;> norm_num [block, v, i, fan, realRay, arms] <;>
      ring

/-- The larger arm is at most three times the smaller, and the stem is nonnegative
and at most five times the smaller arm. -/
def BoundedCherry (a b c : ℝ) : Prop :=
  max a b ≤ 3 * min a b ∧ 0 ≤ c ∧ c ≤ 5 * min a b

private theorem BoundedCherry.cover {a b c : ℝ} (h : BoundedCherry a b c) (s : Bool) :
    ∃ i : Fin 4, ∀ r : Rays, fan s i ⊆ r → InCone r (block s false a b c) := by
  rcases le_total a b with ab | ba
  · rw [BoundedCherry, max_eq_right ab, min_eq_left ab] at h
    exact sorted_block s false a b c ab h.1 h.2.1 h.2.2
  · rw [BoundedCherry, max_eq_left ba, min_eq_right ba] at h
    exact sorted_block s true b a c ba h.1 h.2.1 h.2.2

/-- For three tips, a bounded cherry and nonnegative lengths d and e admit
a listed plan meeting its own budget in any frame. -/
theorem three_affordable (f : Frame) {a b c d e : ℝ} (h : BoundedCherry a b c)
    (hd : 0 ≤ d) (he : 0 ≤ e) : Affordable f threePlans (arms a b c d e 0) := by
  obtain ⟨i, hi⟩ := h.cover false
  apply (three_certified i).affordable f
  have hx := hi (threeRays i) (List.subset_append_left ..)
  have hy := InCone.ray (r := threeRays i) (u := arms 0 0 0 1082331758592 0 0)
    (by simp [threeRays]) (d / 1082331758592) (by positivity)
  have hz := InCone.ray (r := threeRays i) (u := arms 0 0 0 0 1082331758592 0)
    (by simp [threeRays]) (e / 1082331758592) (by positivity)
  refine Eq.mp (congrArg (InCone _) ?_) ((hx.add hy).add hz)
  funext k
  cases k <;> norm_num [block, arms, realRay]

/-- For four tips, bounded cherries with arms a,b and t,e and stems c,d respectively
admit a listed plan meeting its own budget in any frame. -/
theorem four_affordable (f : Frame) {a b c d e t : ℝ} (h : BoundedCherry a b c)
    (g : BoundedCherry t e d) : Affordable f fourPlans (arms a b c d e t) := by
  obtain ⟨i, hi⟩ := h.cover false
  obtain ⟨j, hj⟩ := g.cover true
  apply (four_certified i j).affordable f
  have hx := hi (fourRays i j) (List.subset_append_left ..)
  have hy := hj (fourRays i j) (List.subset_append_right ..)
  refine Eq.mp (congrArg (InCone _) ?_) (hx.add hy)
  funext k
  cases k <;> simp [block, arms]

end MathlibExt.Geometry.SteinerRatio
