/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Nat.Find
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Finset.Image
public import Mathlib.Logic.Function.Iterate
public import Mathlib.Logic.Equiv.Basic
public import Mathlib.Tactic.Tauto
public import MathlibExt.Dynamics.Preperiodic

/-!
# Orbits of a permutation of `0..N-1`

Each alternating cycle of a signed permutation gives two `cycleStep` orbits of the positions.
This module develops the orbit counting that is needed for them, for a function `σ : ℕ → ℕ`
that permutes `0..N-1` (`PermOn`): the orbit `orb σ N x` of `x`, the set `cls σ N` of orbits, and
the effect on the number of orbits of composing `σ` with a transposition (`nc_swp_of_reach`,
`nc_swp_of_not_reach`): a transposition of two points of one orbit splits it in two, and one of two
points of different orbits merges them. This is the standard fact on the cycles of the product of a
permutation and a transposition.
-/

@[expose] public section

namespace Cslib.Bioinformatics.Rearrangement.HannenhalliPevzner

open Function (forwardOrbit)

/-- `σ` permutes the numbers below `N`. -/
structure PermOn (N : ℕ) (σ : ℕ → ℕ) : Prop where
  /-- `σ` maps the numbers below `N` to numbers below `N`. -/
  lt : ∀ x, x < N → σ x < N
  /-- `σ` is injective on the numbers below `N`. -/
  inj : ∀ x y, x < N → y < N → σ x = σ y → x = y

variable {N : ℕ} {σ : ℕ → ℕ}

theorem PermOn.iter_lt (h : PermOn N σ) (k : ℕ) {x : ℕ} (hx : x < N) : σ^[k] x < N := by
  induction k generalizing x with
  | zero => exact hx
  | succ k ih => rw [Function.iterate_succ_apply]; exact ih (h.lt x hx)

theorem PermOn.iter_inj (h : PermOn N σ) (k : ℕ) {x y : ℕ} (hx : x < N) (hy : y < N)
    (e : σ^[k] x = σ^[k] y) : x = y := by
  induction k generalizing x y with
  | zero => exact e
  | succ k ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply] at e
    exact h.inj x y hx hy (ih (h.lt x hx) (h.lt y hy) e)

/-- Every point returns to itself. -/
theorem PermOn.exists_period (h : PermOn N σ) {x : ℕ} (hx : x < N) :
    ∃ p, 0 < p ∧ σ^[p] x = x := by
  have hmaps : ∀ i ∈ Finset.range (N + 1), (fun i => σ^[i] x) i ∈ Finset.range N := by
    intro i _
    exact Finset.mem_range.mpr (h.iter_lt i hx)
  obtain ⟨i, hi, j, hj, hij, e⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to
    (by simp) hmaps
  have key : ∀ i j : ℕ, i < j → σ^[i] x = σ^[j] x → ∃ p, 0 < p ∧ σ^[p] x = x := by
    intro i j hlt e
    refine ⟨j - i, by omega, ?_⟩
    have e2 : σ^[i] (σ^[j - i] x) = σ^[i] x := by
      rw [← Function.iterate_add_apply, show i + (j - i) = j by omega]; exact e.symm
    exact h.iter_inj i (h.iter_lt _ hx) hx e2
  rcases Nat.lt_or_gt_of_ne hij with hlt | hlt
  · exact key i j hlt e
  · exact key j i hlt e.symm

theorem reach_trans {x y z : ℕ} (h1 : y ∈ forwardOrbit σ x) (h2 : z ∈ forwardOrbit σ y) :
    z ∈ forwardOrbit σ x := by
  obtain ⟨a, rfl⟩ := Function.mem_forwardOrbit.mp h1
  obtain ⟨b, rfl⟩ := Function.mem_forwardOrbit.mp h2
  exact Function.mem_forwardOrbit.mpr ⟨b + a, by rw [Function.iterate_add_apply]⟩

theorem PermOn.reach_symm (h : PermOn N σ) {x y : ℕ} (hx : x < N) (hxy : y ∈ forwardOrbit σ x) :
    x ∈ forwardOrbit σ y := by
  obtain ⟨k, rfl⟩ := Function.mem_forwardOrbit.mp hxy
  obtain ⟨p, hp, hpx⟩ := h.exists_period hx
  refine Function.mem_forwardOrbit.mpr ⟨p * k - k, ?_⟩
  have hk : k ≤ p * k := Nat.le_mul_of_pos_left k hp
  have hper : ∀ m, σ^[p * m] x = x := by
    intro m
    induction m with
    | zero => rfl
    | succ m ih =>
      rw [Nat.mul_succ, Function.iterate_add_apply, hpx, ih]
  rw [← Function.iterate_add_apply, show p * k - k + k = p * k by omega]
  exact hper k

theorem PermOn.reach_lt (h : PermOn N σ) {x y : ℕ} (hx : x < N) (hxy : y ∈ forwardOrbit σ x) :
    y < N := by
  obtain ⟨k, rfl⟩ := Function.mem_forwardOrbit.mp hxy
  exact h.iter_lt k hx

open Classical in
/-- The orbit of `x` under `σ`, as a set of numbers below `N`. -/
noncomputable def orb (σ : ℕ → ℕ) (N x : ℕ) : Finset ℕ :=
  (Finset.range N).filter fun y => ∃ k, σ^[k] x = y

theorem mem_orb {y : ℕ} {x : ℕ} : y ∈ orb σ N x ↔ y < N ∧ y ∈ forwardOrbit σ x := by
  unfold orb
  simp

theorem PermOn.mem_orb_self (_h : PermOn N σ) {x : ℕ} (hx : x < N) : x ∈ orb σ N x :=
  mem_orb.mpr ⟨hx, Function.mem_forwardOrbit_self σ x⟩

/-- Points reached from each other have the same orbit. -/
theorem PermOn.orb_eq_of_reach (h : PermOn N σ) {x y : ℕ} (hx : x < N)
    (hxy : y ∈ forwardOrbit σ x) : orb σ N y = orb σ N x := by
  ext z
  rw [mem_orb, mem_orb]
  constructor
  · rintro ⟨hz, hyz⟩
    exact ⟨hz, reach_trans hxy hyz⟩
  · rintro ⟨hz, hxz⟩
    exact ⟨hz, reach_trans (h.reach_symm hx hxy) hxz⟩

theorem PermOn.orb_eq_iff (h : PermOn N σ) {x y : ℕ} (hx : x < N) (hy : y < N) :
    orb σ N x = orb σ N y ↔ y ∈ forwardOrbit σ x := by
  constructor
  · intro e
    have : y ∈ orb σ N x := by rw [e]; exact h.mem_orb_self hy
    exact (mem_orb.mp this).2
  · intro hxy
    exact (h.orb_eq_of_reach hx hxy).symm

/-- The set of orbits of `σ` on the numbers below `N`. -/
noncomputable def cls (σ : ℕ → ℕ) (N : ℕ) : Finset (Finset ℕ) :=
  (Finset.range N).image (orb σ N)

/-- The number of orbits of `σ` on the numbers below `N`. -/
noncomputable def nc (σ : ℕ → ℕ) (N : ℕ) : ℕ := (cls σ N).card

/-- The composition of `σ` with the transposition of `u` and `v`. -/
def swp (σ : ℕ → ℕ) (u v : ℕ) : ℕ → ℕ := fun x => σ (Equiv.swap u v x)

theorem swp_swp (σ : ℕ → ℕ) (u v : ℕ) : swp (swp σ u v) u v = σ := by
  funext x
  simp [swp]

theorem swp_of_ne {u v x : ℕ} (hu : x ≠ u) (hv : x ≠ v) : swp σ u v x = σ x := by
  simp [swp, Equiv.swap_apply_of_ne_of_ne hu hv]

theorem swp_left (σ : ℕ → ℕ) (u v : ℕ) : swp σ u v u = σ v := by
  simp [swp]

theorem swp_right (σ : ℕ → ℕ) (u v : ℕ) : swp σ u v v = σ u := by
  simp [swp]

theorem PermOn.swp (h : PermOn N σ) {u v : ℕ} (hu : u < N) (hv : v < N) :
    PermOn N (swp σ u v) := by
  have hs : ∀ x, x < N → Equiv.swap u v x < N := by
    intro x hx
    rw [Equiv.swap_apply_def]
    split_ifs <;> assumption
  refine ⟨fun x hx => h.lt _ (hs x hx), fun x y hx hy e => ?_⟩
  exact (Equiv.swap u v).injective (h.inj _ _ (hs x hx) (hs y hy) e)

/-- The iterates of `σ` from `x` meet `u` or `v`. -/
def Hit (σ : ℕ → ℕ) (u v x : ℕ) : Prop := ∃ k, σ^[k] x = u ∨ σ^[k] x = v

theorem hit_swp_of_hit {u v x : ℕ} (hx : Hit σ u v x) : Hit (swp σ u v) u v x := by
  obtain ⟨k, hk⟩ := hx
  induction k generalizing x with
  | zero =>
    refine ⟨0, ?_⟩
    simpa using hk
  | succ k ih =>
    by_cases hxu : x = u
    · exact ⟨0, Or.inl hxu⟩
    by_cases hxv : x = v
    · exact ⟨0, Or.inr hxv⟩
    rw [Function.iterate_succ_apply] at hk
    obtain ⟨j, hj⟩ := ih hk
    refine ⟨j + 1, ?_⟩
    rw [Function.iterate_succ_apply, swp_of_ne hxu hxv]
    exact hj

theorem hit_swp_iff {u v x : ℕ} : Hit (swp σ u v) u v x ↔ Hit σ u v x := by
  constructor
  · intro hx
    have := hit_swp_of_hit hx
    rwa [swp_swp] at this
  · exact hit_swp_of_hit

theorem iter_swp_of_not_hit {u v x : ℕ} (hx : ¬ Hit σ u v x) (k : ℕ) :
    (swp σ u v)^[k] x = σ^[k] x := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih,
      swp_of_ne]
    · intro e; exact hx ⟨k, Or.inl e⟩
    · intro e; exact hx ⟨k, Or.inr e⟩

theorem orb_swp_of_not_hit {u v x : ℕ} (hx : ¬ Hit σ u v x) :
    orb (swp σ u v) N x = orb σ N x := by
  ext y
  rw [mem_orb, mem_orb]
  simp only [Function.mem_forwardOrbit, iter_swp_of_not_hit hx]

/-- Two points of different orbits are joined by a transposition: they are then in one orbit. -/
theorem reach_swp_of_not_reach (h : PermOn N σ) {u v : ℕ} (hv : v < N)
    (hn : v ∉ forwardOrbit σ u) : v ∈ forwardOrbit (swp σ u v) u := by
  have hex : ∃ k, σ^[k] (σ v) = v := by
    obtain ⟨p, hp, hpx⟩ := h.exists_period hv
    obtain ⟨q, rfl⟩ : ∃ q, p = q + 1 := ⟨p - 1, by omega⟩
    exact ⟨q, by rwa [Function.iterate_succ_apply] at hpx⟩
  classical
  let k := Nat.find hex
  have hk : σ^[k] (σ v) = v := Nat.find_spec hex
  have hmin : ∀ i < k, σ^[i] (σ v) ≠ v := fun i hi => Nat.find_min hex hi
  have hnu : ∀ i, σ^[i] (σ v) ≠ u := by
    intro i hi
    apply hn
    have hvu : u ∈ forwardOrbit σ v :=
      Function.mem_forwardOrbit.mpr ⟨i + 1, by rw [Function.iterate_succ_apply]; exact hi⟩
    exact h.reach_symm hv hvu
  have claim : ∀ i ≤ k, (swp σ u v)^[i + 1] u = σ^[i] (σ v) := by
    intro i
    induction i with
    | zero => intro _; simp [swp_left]
    | succ i ih =>
      intro hi
      rw [Function.iterate_succ_apply', ih (by omega), swp_of_ne (hnu i) (hmin i (by omega)),
        Function.iterate_succ_apply']
  exact Function.mem_forwardOrbit.mpr ⟨k + 1, by rw [claim k le_rfl, hk]⟩

/-- Two points of one orbit are separated by a transposition: they are then in different
orbits. -/
theorem not_reach_swp_of_reach (h : PermOn N σ) {u v : ℕ} (hu : u < N) (hv : v < N) (huv : u ≠ v)
    (hr : v ∈ forwardOrbit σ u) : v ∉ forwardOrbit (swp σ u v) u := by
  classical
  have hex : ∃ j, 0 < j ∧ σ^[j] u = v := by
    obtain ⟨k, hk⟩ := Function.mem_forwardOrbit.mp hr
    refine ⟨k, ?_, hk⟩
    rcases Nat.eq_zero_or_pos k with rfl | hk0
    · exact absurd (by simpa using hk) huv
    · exact hk0
  let j := Nat.find hex
  have hj : 0 < j ∧ σ^[j] u = v := Nat.find_spec hex
  have hmin : ∀ i < j, ¬ (0 < i ∧ σ^[i] u = v) := fun i hi => Nat.find_min hex hi
  -- the arc `σ u, ..., σ^j u = v`
  let Arc : ℕ → Prop := fun x => ∃ i, 1 ≤ i ∧ i ≤ j ∧ σ^[i] u = x
  have hxu : ∀ i, 1 ≤ i → i ≤ j → σ^[i] u ≠ u := by
    intro i hi1 hij e
    rcases Nat.lt_or_ge i j with hlt | hge
    · apply hmin (j - i) (by omega)
      refine ⟨by omega, ?_⟩
      have : σ^[j - i] (σ^[i] u) = v := by
        rw [← Function.iterate_add_apply, show j - i + i = j by omega]; exact hj.2
      rwa [e] at this
    · have hij' : i = j := by omega
      rw [hij'] at e
      exact huv (e.symm.trans hj.2)
  have hxv : ∀ i, 1 ≤ i → i < j → σ^[i] u ≠ v := fun i hi1 hij e => hmin i hij ⟨by omega, e⟩
  have huA : ¬ Arc u := by
    rintro ⟨i, hi1, hij, e⟩
    exact hxu i hi1 hij e
  have hvA : Arc v := ⟨j, hj.1, le_rfl, hj.2⟩
  have hsw : PermOn N (swp σ u v) := h.swp hu hv
  have step : ∀ z, z < N → ¬ Arc z → ¬ Arc (swp σ u v z) := by
    intro z hz hzA hA
    obtain ⟨i, hi1, hij, hi⟩ := hA
    -- `σ^[i] u = σ (σ^[i-1] u)`
    obtain ⟨i', rfl⟩ : ∃ i', i = i' + 1 := ⟨i - 1, by omega⟩
    have hprev : σ (σ^[i'] u) = σ^[i' + 1] u := by rw [Function.iterate_succ_apply']
    by_cases hzu : z = u
    · subst hzu
      rw [swp_left] at hi
      -- `σ v = σ (σ^[i'] u)`
      have e : σ v = σ (σ^[i'] z) := by rw [hprev, hi]
      have := h.inj _ _ hv (h.iter_lt i' hu) e
      rcases Nat.eq_zero_or_pos i' with h0 | h0
      · subst h0; exact huv this.symm
      · exact hxv i' h0 (by omega) this.symm
    by_cases hzv : z = v
    · subst hzv; exact hzA hvA
    rw [swp_of_ne hzu hzv] at hi
    have e : σ z = σ (σ^[i'] u) := by rw [hprev, hi]
    have := h.inj _ _ hz (h.iter_lt i' hu) e
    rcases Nat.eq_zero_or_pos i' with h0 | h0
    · subst h0; exact hzu this
    · exact hzA ⟨i', h0, by omega, this.symm⟩
  intro hreach
  obtain ⟨k, hk⟩ := Function.mem_forwardOrbit.mp hreach
  have : ∀ k, (swp σ u v)^[k] u < N ∧ ¬ Arc ((swp σ u v)^[k] u) := by
    intro k
    induction k with
    | zero => exact ⟨hu, huA⟩
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      exact ⟨hsw.lt _ ih.1, step _ ih.1 ih.2⟩
  have hkv : (swp σ u v)^[k] u = v := hk
  exact (this k).2 (by rw [hkv]; exact hvA)

open Classical in
/-- The orbits of the points that never meet `u` or `v`. -/
noncomputable def farCls (σ : ℕ → ℕ) (N u v : ℕ) : Finset (Finset ℕ) :=
  ((Finset.range N).filter fun x => ¬ Hit σ u v x).image (orb σ N)

theorem PermOn.cls_eq (h : PermOn N σ) {u v : ℕ} (hu : u < N) (hv : v < N) :
    cls σ N = farCls σ N u v ∪ {orb σ N u, orb σ N v} := by
  classical
  ext z
  simp only [cls, farCls, Finset.mem_image, Finset.mem_range, Finset.mem_filter,
    Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨x, hx, rfl⟩
    by_cases hxh : Hit σ u v x
    · right
      obtain ⟨k, hk | hk⟩ := hxh
      · left; exact (h.orb_eq_of_reach hx ⟨k, hk⟩).symm
      · right; exact (h.orb_eq_of_reach hx ⟨k, hk⟩).symm
    · left; exact ⟨x, ⟨hx, hxh⟩, rfl⟩
  · rintro (⟨x, ⟨hx, -⟩, rfl⟩ | rfl | rfl)
    · exact ⟨x, hx, rfl⟩
    · exact ⟨u, hu, rfl⟩
    · exact ⟨v, hv, rfl⟩

theorem PermOn.far_disjoint (h : PermOn N σ) {u v : ℕ} (hu : u < N) (hv : v < N) :
    Disjoint (farCls σ N u v) {orb σ N u, orb σ N v} := by
  classical
  rw [Finset.disjoint_left]
  intro z hz hz2
  simp only [farCls, Finset.mem_image, Finset.mem_filter, Finset.mem_range] at hz
  obtain ⟨x, ⟨hx, hxh⟩, rfl⟩ := hz
  simp only [Finset.mem_insert, Finset.mem_singleton] at hz2
  rcases hz2 with e | e
  · apply hxh
    have : u ∈ orb σ N x := by rw [e]; exact h.mem_orb_self hu
    obtain ⟨k, hk⟩ := Function.mem_forwardOrbit.mp (mem_orb.mp this).2
    exact ⟨k, Or.inl hk⟩
  · apply hxh
    have : v ∈ orb σ N x := by rw [e]; exact h.mem_orb_self hv
    obtain ⟨k, hk⟩ := Function.mem_forwardOrbit.mp (mem_orb.mp this).2
    exact ⟨k, Or.inr hk⟩

theorem PermOn.card_cls_of_reach (h : PermOn N σ) {u v : ℕ} (hu : u < N) (hv : v < N)
    (hr : v ∈ forwardOrbit σ u) : nc σ N = (farCls σ N u v).card + 1 := by
  classical
  unfold nc
  rw [h.cls_eq hu hv, Finset.card_union_of_disjoint (h.far_disjoint hu hv),
    (h.orb_eq_iff hu hv).mpr hr, Finset.pair_eq_singleton, Finset.card_singleton]

theorem PermOn.card_cls_of_not_reach (h : PermOn N σ) {u v : ℕ} (hu : u < N) (hv : v < N)
    (hr : v ∉ forwardOrbit σ u) : nc σ N = (farCls σ N u v).card + 2 := by
  classical
  unfold nc
  rw [h.cls_eq hu hv, Finset.card_union_of_disjoint (h.far_disjoint hu hv), Finset.card_pair]
  intro e
  exact hr ((h.orb_eq_iff hu hv).mp e)

theorem farCls_swp (σ : ℕ → ℕ) (N u v : ℕ) : farCls (swp σ u v) N u v = farCls σ N u v := by
  classical
  unfold farCls
  have : (Finset.range N).filter (fun x => ¬ Hit (swp σ u v) u v x) =
      (Finset.range N).filter (fun x => ¬ Hit σ u v x) := by
    ext x
    simp only [Finset.mem_filter, hit_swp_iff]
  rw [this]
  apply Finset.image_congr
  intro x hx
  simp only [Finset.mem_coe, Finset.mem_filter] at hx
  exact orb_swp_of_not_hit hx.2

/-- **Composing with a transposition of two points of one orbit splits it**: the number of orbits
grows by one. -/
theorem nc_swp_of_reach (h : PermOn N σ) {u v : ℕ} (hu : u < N) (hv : v < N) (huv : u ≠ v)
    (hr : v ∈ forwardOrbit σ u) : nc (swp σ u v) N = nc σ N + 1 := by
  have e1 := h.card_cls_of_reach hu hv hr
  have e2 := (h.swp hu hv).card_cls_of_not_reach hu hv (not_reach_swp_of_reach h hu hv huv hr)
  rw [farCls_swp] at e2
  omega

/-- If the two points are in different orbits, composing with their transposition merges the two
orbits. -/
theorem nc_swp_of_not_reach (h : PermOn N σ) {u v : ℕ} (hu : u < N) (hv : v < N)
    (hr : v ∉ forwardOrbit σ u) : nc σ N = nc (swp σ u v) N + 1 := by
  have e1 := h.card_cls_of_not_reach hu hv hr
  have e2 := (h.swp hu hv).card_cls_of_reach hu hv (reach_swp_of_not_reach h hv hr)
  rw [farCls_swp] at e2
  omega

open Classical in
/-- The fixed points of `σ` among the numbers below `N`. -/
noncomputable def fixPts (σ : ℕ → ℕ) (N : ℕ) : Finset ℕ :=
  (Finset.range N).filter fun x => σ x = x

theorem mem_fixPts {x : ℕ} : x ∈ fixPts σ N ↔ x < N ∧ σ x = x := by
  unfold fixPts
  rw [Finset.mem_filter, Finset.mem_range]

open Classical in
/-- The numbers below `N` that are the least element of their orbit. -/
noncomputable def reps (σ : ℕ → ℕ) (N : ℕ) : Finset ℕ :=
  (Finset.range N).filter fun x => ∀ y ∈ orb σ N x, x ≤ y

theorem mem_reps {x : ℕ} : x ∈ reps σ N ↔ x < N ∧ ∀ y ∈ orb σ N x, x ≤ y := by
  unfold reps
  rw [Finset.mem_filter, Finset.mem_range]

/-- The number of orbits is the number of orbit representatives. -/
theorem PermOn.nc_eq_card_reps (h : PermOn N σ) : nc σ N = (reps σ N).card := by
  classical
  unfold nc cls
  have himg : (reps σ N).image (orb σ N) = (Finset.range N).image (orb σ N) := by
    ext O
    simp only [Finset.mem_image]
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨x, Finset.mem_range.mpr (mem_reps.mp hx).1, rfl⟩
    · rintro ⟨x, hx, rfl⟩
      have hx' := Finset.mem_range.mp hx
      have hne : (orb σ N x).Nonempty := ⟨x, h.mem_orb_self hx'⟩
      set m := (orb σ N x).min' hne with hm
      have hmmem : m ∈ orb σ N x := Finset.min'_mem _ _
      have hmN := (mem_orb.mp hmmem).1
      have hxm := (mem_orb.mp hmmem).2
      have heq : orb σ N m = orb σ N x := h.orb_eq_of_reach hx' hxm
      refine ⟨m, mem_reps.mpr ⟨hmN, ?_⟩, heq⟩
      intro y hy
      rw [heq] at hy
      exact Finset.min'_le _ _ hy
  rw [← himg]
  apply Finset.card_image_of_injOn
  intro x hx y hy e
  have hx' := mem_reps.mp hx
  have hy' := mem_reps.mp hy
  have e : orb σ N x = orb σ N y := e
  have h1 : y ∈ orb σ N x := by rw [e]; exact h.mem_orb_self hy'.1
  have h2 : x ∈ orb σ N y := by rw [← e]; exact h.mem_orb_self hx'.1
  exact le_antisymm (hx'.2 y h1) (hy'.2 x h2)

/-- A point is moved exactly when its orbit has at least two points. -/
theorem PermOn.two_le_card_orb_iff (h : PermOn N σ) {x : ℕ} (hx : x < N) :
    2 ≤ (orb σ N x).card ↔ σ x ≠ x := by
  constructor
  · intro h2 hfix
    have : orb σ N x ⊆ {x} := by
      intro y hy
      obtain ⟨k, rfl⟩ := Function.mem_forwardOrbit.mp (mem_orb.mp hy).2
      rw [Function.iterate_fixed hfix]
      exact Finset.mem_singleton_self _
    have := Finset.card_le_card this
    simp at this
    omega
  · intro hne
    have h1 : x ∈ orb σ N x := h.mem_orb_self hx
    have h2 : σ x ∈ orb σ N x := mem_orb.mpr ⟨h.lt x hx, 1, rfl⟩
    exact Finset.one_lt_card.mpr ⟨σ x, h2, x, h1, hne⟩

/-- The orbits with at least two points, and the fixed points, make up all orbits. -/
theorem PermOn.card_reps_two_add_fix (h : PermOn N σ) :
    ((reps σ N).filter fun x => 2 ≤ (orb σ N x).card).card + (fixPts σ N).card = nc σ N := by
  classical
  rw [h.nc_eq_card_reps]
  have e1 : ((reps σ N).filter fun x => 2 ≤ (orb σ N x).card) =
      (reps σ N).filter fun x => σ x ≠ x := by
    apply Finset.filter_congr
    intro x hx
    exact h.two_le_card_orb_iff (mem_reps.mp hx).1
  have e2 : fixPts σ N = (reps σ N).filter fun x => σ x = x := by
    ext x
    simp only [Finset.mem_filter, mem_fixPts, mem_reps]
    constructor
    · rintro ⟨hx, hfix⟩
      refine ⟨⟨hx, fun y hy => ?_⟩, hfix⟩
      obtain ⟨k, rfl⟩ := Function.mem_forwardOrbit.mp (mem_orb.mp hy).2
      rw [Function.iterate_fixed hfix]
    · rintro ⟨⟨hx, -⟩, hfix⟩
      exact ⟨hx, hfix⟩
  rw [e1, e2, Nat.add_comm]
  exact Finset.card_filter_add_card_filter_not _

/-- `ρ` is an involution of the numbers below `N`. -/
structure InvolOn (N : ℕ) (ρ : ℕ → ℕ) : Prop where
  /-- `ρ` maps the numbers below `N` to numbers below `N`. -/
  lt : ∀ x, x < N → ρ x < N
  /-- `ρ` is its own inverse. -/
  inv : ∀ x, x < N → ρ (ρ x) = x

/-- The composite `ρ ∘ σ ∘ ρ`. On a range where `ρ` is an involution it is the conjugate of `σ` by
`ρ`. -/
def conj (σ ρ : ℕ → ℕ) : ℕ → ℕ := fun x => ρ (σ (ρ x))

theorem PermOn.conj (h : PermOn N σ) {ρ : ℕ → ℕ} (hρ : InvolOn N ρ) : PermOn N (conj σ ρ) := by
  refine ⟨fun x hx => hρ.lt _ (h.lt _ (hρ.lt _ hx)), fun x y hx hy e => ?_⟩
  have e : ρ (σ (ρ x)) = ρ (σ (ρ y)) := e
  have e1 := congrArg ρ e
  rw [hρ.inv _ (h.lt _ (hρ.lt _ hx)), hρ.inv _ (h.lt _ (hρ.lt _ hy))] at e1
  have e2 := h.inj _ _ (hρ.lt _ hx) (hρ.lt _ hy) e1
  have e3 := congrArg ρ e2
  rwa [hρ.inv _ hx, hρ.inv _ hy] at e3

theorem iter_conj (h : PermOn N σ) {ρ : ℕ → ℕ} (hρ : InvolOn N ρ) (k : ℕ) {x : ℕ} (hx : x < N) :
    (conj σ ρ)^[k] (ρ x) = ρ (σ^[k] x) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, Function.iterate_succ_apply']
    simp only [conj]
    rw [hρ.inv _ (h.iter_lt k hx)]

theorem orb_conj (h : PermOn N σ) {ρ : ℕ → ℕ} (hρ : InvolOn N ρ) {x : ℕ} (hx : x < N) :
    orb (conj σ ρ) N (ρ x) = (orb σ N x).image ρ := by
  classical
  ext y
  simp only [mem_orb, Function.mem_forwardOrbit, Finset.mem_image]
  constructor
  · rintro ⟨hy, k, rfl⟩
    refine ⟨σ^[k] x, ⟨h.iter_lt k hx, k, rfl⟩, ?_⟩
    rw [iter_conj h hρ k hx]
  · rintro ⟨z, ⟨hz, k, rfl⟩, rfl⟩
    exact ⟨hρ.lt _ hz, k, iter_conj h hρ k hx⟩

/-- Conjugation by an involution does not change the number of orbits. -/
theorem nc_conj (h : PermOn N σ) {ρ : ℕ → ℕ} (hρ : InvolOn N ρ) :
    nc (conj σ ρ) N = nc σ N := by
  classical
  unfold nc cls
  symm
  apply Finset.card_bij (fun O _ => O.image ρ)
  · intro O hO
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hO
    have hx' := Finset.mem_range.mp hx
    refine Finset.mem_image.mpr ⟨ρ x, Finset.mem_range.mpr (hρ.lt _ hx'), ?_⟩
    rw [orb_conj h hρ hx']
  · intro O1 hO1 O2 hO2 e
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hO1
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hO2
    have hsub : ∀ (z : ℕ), ∀ w ∈ orb σ N z, ρ (ρ w) = w := fun z w hw =>
      hρ.inv _ (mem_orb.mp hw).1
    have e' := congrArg (Finset.image ρ) e
    rw [Finset.image_image, Finset.image_image] at e'
    have h1 : (orb σ N x).image (ρ ∘ ρ) = orb σ N x := by
      conv_rhs => rw [← Finset.image_id (s := orb σ N x)]
      apply Finset.image_congr
      intro w hw
      exact hsub x w hw
    have h2 : (orb σ N y).image (ρ ∘ ρ) = orb σ N y := by
      conv_rhs => rw [← Finset.image_id (s := orb σ N y)]
      apply Finset.image_congr
      intro w hw
      exact hsub y w hw
    rw [h1, h2] at e'
    exact e'
  · intro O' hO'
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hO'
    have hy' := Finset.mem_range.mp hy
    refine ⟨orb σ N (ρ y), Finset.mem_image.mpr ⟨ρ y, Finset.mem_range.mpr (hρ.lt _ hy'), rfl⟩, ?_⟩
    have := orb_conj h hρ (hρ.lt _ hy')
    rw [hρ.inv _ hy'] at this
    exact this.symm

/-- Two permutations that agree below `N` have the same orbits. -/
theorem iter_congr (h : PermOn N σ) {σ' : ℕ → ℕ} (hs : ∀ x, x < N → σ x = σ' x) (k : ℕ) {x : ℕ}
    (hx : x < N) : σ'^[k] x = σ^[k] x := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, hs _ (h.iter_lt k hx)]

theorem nc_congr (h : PermOn N σ) {σ' : ℕ → ℕ} (hs : ∀ x, x < N → σ x = σ' x) :
    nc σ' N = nc σ N := by
  classical
  unfold nc cls
  congr 1
  apply Finset.image_congr
  intro x hx
  have hx' := Finset.mem_coe.mp hx |> Finset.mem_range.mp
  ext y
  simp only [mem_orb, Function.mem_forwardOrbit, iter_congr h hs _ hx']

end Cslib.Bioinformatics.Rearrangement.HannenhalliPevzner
