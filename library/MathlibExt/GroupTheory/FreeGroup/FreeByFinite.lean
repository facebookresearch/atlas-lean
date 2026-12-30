/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.GroupTheory.Finiteness
public import Mathlib.GroupTheory.FreeGroup.IsFreeGroup
public import Mathlib.GroupTheory.SemidirectProduct
public import MathlibExt.GroupTheory.KourovkaNotebookShared
import Mathlib.Algebra.EuclideanDomain.Int
import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Data.Nat.Prime.Int
import Mathlib.Data.Set.Finite.List
import Mathlib.GroupTheory.FreeGroup.Center
import Mathlib.GroupTheory.FreeGroup.CyclicallyReduced
import Mathlib.GroupTheory.Schreier
import Mathlib.RingTheory.PrincipalIdealDomain
import MathlibExt.GroupTheory.FreeGroup.ConjugacySeparable
import MathlibExt.GroupTheory.FreeGroup.FixedSubgroup
import MathlibExt.GroupTheory.FreeGroup.RoseSeparation
import MathlibExt.GroupTheory.FreeGroupHyperbolic

/-!
# Conjugacy separability of finite extensions of free groups of finite rank

A group with a normal subgroup of finite index that is free of finite rank is conjugacy separable.
So is the semidirect product of a free group of finite rank and the integers, if some positive power
of the automorphism that gives the action is inner.
-/

open MathlibExt.GroupTheory.KourovkaNotebookShared (IsConjugacySeparable)

section Walks

variable {ι : Type} [DecidableEq ι]

/- The word distance. -/
private def gap (x y : FreeGroup ι) : ℕ := (x⁻¹ * y).norm

private theorem gap_comm (x y : FreeGroup ι) : gap x y = gap y x := by
  rw [gap, gap, ← FreeGroup.norm_inv_eq, mul_inv_rev, inv_inv]

private theorem norm_le_add_gap (x y : FreeGroup ι) : x.norm ≤ y.norm + gap x y := by
  rw [gap_comm]
  simpa [gap] using FreeGroup.norm_mul_le y (y⁻¹ * x)

private theorem gap_le_add (x y : FreeGroup ι) : gap x y ≤ x.norm + y.norm := by
  simpa [gap] using FreeGroup.norm_mul_le x⁻¹ y

private theorem walk_mono {X : Type*} {r p : X → X → Prop} {x y : X}
    (h : Relation.ReflTransGen r x y) (H : ∀ u v, r u v → p u v) : Relation.ReflTransGen p x y :=
  Relation.ReflTransGen.mono H _ _ h

private theorem walk_symm {X : Type*} {r : X → X → Prop} (hr : ∀ u v, r u v → r v u) {x y : X}
    (h : Relation.ReflTransGen r x y) : Relation.ReflTransGen r y x := by
  induction h with
  | refl => exact .refl
  | tail _ e ih => exact .head (hr _ _ e) ih

/- The two elements have a common prefix of length at least `r / 2`. -/
private def Shared (r : ℕ) (x y : FreeGroup ι) : Prop := r + gap x y ≤ x.norm + y.norm

private theorem Shared.symm {r : ℕ} {x y : FreeGroup ι} (h : Shared r x y) : Shared r y x := by
  rwa [Shared, gap_comm, add_comm y.norm]

private theorem Shared.trans {r : ℕ} {x y z : FreeGroup ι} (h : Shared r x y)
    (h' : Shared r y z) : Shared r x z := by
  let P : Group.Generators (FreeGroup ι) ι := ⟨FreeGroup.of, FreeGroup.closure_range_of _⟩
  let _ := P.normedGroup
  have hd (u v : FreeGroup ι) : dist u v = (gap u v : ℝ) := by
    rw [dist_eq_norm_inv_mul]
    refine congrArg Nat.cast (show P.wordLength (u⁻¹ * v) = (u⁻¹ * v).norm from ?_)
    generalize u⁻¹ * v = w
    have eval (l : List (ι × Bool)) : P.wordProd l = FreeGroup.mk l := FreeGroup.lift_of_apply _
    apply le_antisymm
    · exact (P.wordLength_le_iff w).mpr ⟨w.toWord, le_rfl, (eval _).trans FreeGroup.mk_toWord⟩
    · obtain ⟨l, hl, rfl⟩ := P.exists_isGeodesic w
      rw [hl.eq, eval]
      exact FreeGroup.norm_mk_le
  have he := (MathlibExt.GroupTheory.HyperbolicGroupWanted.freeGroup_isDeltaHyperbolic_zero
    ι).2 1 x y z
  have h1 : ∀ a : FreeGroup ι, gap 1 a = a.norm := by simp [gap]
  simp only [Metric.gromovProduct_eq, hd, h1, sub_zero, min_le_iff] at he
  have hx : (r : ℝ) + gap x y ≤ (x.norm : ℝ) + y.norm := by exact_mod_cast h
  have hy : (r : ℝ) + gap y z ≤ (y.norm : ℝ) + z.norm := by exact_mod_cast h'
  have : (r : ℝ) + gap x z ≤ (x.norm : ℝ) + z.norm := by rcases he with he | he <;> linarith
  exact_mod_cast this

/- A walk with bounded steps outside a ball stays in one direction. -/
private theorem shared_of_walk {S : Set (FreeGroup ι)} {m L : ℕ} (hS : ∀ z ∈ S, m ≤ z.norm)
    {x y : FreeGroup ι} (hx : x ∈ S)
    (h : Relation.ReflTransGen (fun u v => v ∈ S ∧ gap u v ≤ L) x y) :
    Shared (2 * m - L) x y := by
  suffices Shared (2 * m - L) x y ∧ y ∈ S from this.1
  induction h with
  | refl =>
    have := hS x hx
    exact ⟨by simp only [Shared, gap, inv_mul_cancel, FreeGroup.norm_one]; omega, hx⟩
  | @tail u v _ h ih =>
    have h1 := hS u ih.2
    have h2 := hS v h.1
    have h3 := gap_le_add u v
    exact ⟨ih.1.trans (by have := h.2; unfold Shared; omega), h.1⟩

/- If `x` and `α⁻¹ x` have a long common prefix, then `α` maps some element near `x` into the ball
through `x`. -/
private theorem exists_near (α : MulAut (FreeGroup ι)) {L : ℕ}
    (hL : ∀ x : FreeGroup ι, x.norm ≤ 1 → (α⁻¹ x).norm ≤ L) {x : FreeGroup ι}
    (hx : x.norm ≤ (α⁻¹ x).norm) (h : Shared (2 * x.norm - L) x (α⁻¹ x)) :
    ∃ z, (α z).norm ≤ x.norm ∧ gap x z ≤ 2 * L := by
  let c (k : ℕ) := FreeGroup.mk (x.toWord.take k)
  have hc (k : ℕ) : (c k).norm ≤ x.norm :=
    FreeGroup.norm_mk_le.trans (List.length_take_le' k x.toWord)
  have hs (k : ℕ) : gap (α⁻¹ (c k)) (α⁻¹ (c (k + 1))) ≤ L := by
    rw [gap, ← map_inv, ← map_mul]
    refine hL _ ?_
    change (((FreeGroup.mk _)⁻¹ * FreeGroup.mk _ : FreeGroup ι)).norm ≤ 1
    rw [List.take_add_one, ← FreeGroup.mul_mk, inv_mul_cancel_left]
    refine FreeGroup.norm_mk_le.trans ?_
    cases x.toWord[k]? <;> simp
  have key : ∀ k, x.norm ≤ (α⁻¹ (c k)).norm →
      ∃ z, (α z).norm ≤ x.norm ∧ z.norm ≤ x.norm + L ∧ Shared (2 * x.norm - L) (α⁻¹ (c k)) z := by
    intro k
    induction k with
    | zero =>
      intro h0
      have h1 : α⁻¹ (c 0) = 1 := map_one α⁻¹
      rw [h1, FreeGroup.norm_one] at h0
      refine ⟨1, by simp, by simp, ?_⟩
      simp only [h1, Shared, gap, inv_mul_cancel, FreeGroup.norm_one]
      omega
    | succ k ih =>
      intro h0
      by_cases hk : x.norm ≤ (α⁻¹ (c k)).norm
      · obtain ⟨z, hz, hl, hz'⟩ := ih hk
        have h1 := hs k
        have h2 := gap_le_add (α⁻¹ (c k)) (α⁻¹ (c (k + 1)))
        exact ⟨z, hz, hl, Shared.trans (Shared.symm (by unfold Shared; omega)) hz'⟩
      · refine ⟨α⁻¹ (c (k + 1)), by rw [MulAut.apply_inv_self]; exact hc _, ?_, ?_⟩
        · have := norm_le_add_gap (α⁻¹ (c (k + 1))) (α⁻¹ (c k))
          rw [gap_comm] at this
          have := hs k
          omega
        · simp only [Shared, gap, inv_mul_cancel, FreeGroup.norm_one]
          omega
  have he : c x.norm = x := by
    change FreeGroup.mk (x.toWord.take x.toWord.length) = x
    rw [List.take_length, FreeGroup.mk_toWord]
  obtain ⟨z, hz, hl, hs⟩ := key x.norm (by rwa [he])
  rw [he] at hs
  have := h.trans hs
  unfold Shared at this
  exact ⟨z, hz, by omega⟩

private theorem finite_ball [Finite ι] (R : ℕ) : {x : FreeGroup ι | x.norm ≤ R}.Finite :=
  ((List.finite_length_le (ι × Bool) R).image FreeGroup.mk).subset
    fun x hx => ⟨x.toWord, hx, FreeGroup.mk_toWord⟩

/- Let `S` be a set that `α` and the fixed elements of `α` preserve, and in which every `x` can be
joined, by steps bounded by `L`, to `h * α x` for some fixed element `h`. Then `α` moves some
element of `S` by a bounded amount. -/
private theorem exists_small_step [Finite ι] {α : MulAut (FreeGroup ι)} {p : ℕ} (hp : 0 < p)
    (ha : α ^ p = 1) {L A : ℕ} (hL : ∀ x : FreeGroup ι, x.norm ≤ 1 → (α⁻¹ x).norm ≤ L)
    (hA : ∀ x : FreeGroup ι, x.norm ≤ 2 * L → (α x).norm ≤ A) {S : Set (FreeGroup ι)}
    (hne : S.Nonempty) (hα : ∀ x ∈ S, α x ∈ S) (hfix : ∀ h, α h = h → ∀ x ∈ S, h * x ∈ S)
    (hw : ∀ x ∈ S, ∃ h, α h = h ∧ Relation.ReflTransGen
      (fun u v => v ∈ S ∧ ∀ i : ℕ, gap ((α ^ i) u) ((α ^ i) v) ≤ L) x (h * α x)) :
    ∃ x ∈ S, gap x (α x) ≤ A + L := by
  obtain ⟨x, hx, hm⟩ := (measure (FreeGroup.norm (α := ι))).wf.has_min S hne
  replace hm : ∀ y ∈ S, x.norm ≤ y.norm := fun y hy => not_lt.mp (hm y hy)
  let R (u v : FreeGroup ι) := v ∈ S ∧ ∀ i : ℕ, gap ((α ^ i) u) ((α ^ i) v) ≤ L
  have act : ∀ {u v}, Relation.ReflTransGen R u v → Relation.ReflTransGen R (α u) (α v) :=
    fun h => h.lift α fun u v e => ⟨hα v e.1, fun i => by
      simpa only [pow_succ, MulAut.mul_apply] using e.2 (i + 1)⟩
  have tr : ∀ {g u v}, α g = g → Relation.ReflTransGen R u v →
      Relation.ReflTransGen R (g * u) (g * v) := fun {g u v} hg h =>
    h.lift (g * ·) fun u v e => ⟨hfix g hg v e.1, fun i => by
      simpa [gap, mul_assoc] using e.2 i⟩
  have sh : ∀ {u v}, u ∈ S → Relation.ReflTransGen R u v → Shared (2 * x.norm - L) u v :=
    fun hu h => shared_of_walk hm hu (walk_mono h fun u v e => ⟨e.1, by simpa using e.2 0⟩)
  have key : ∀ z ∈ S, Shared (2 * x.norm - L) z (α z) := by
    intro z hz
    obtain ⟨h, hh, hW⟩ := hw z hz
    by_cases h1 : h = 1
    · rw [h1, one_mul] at hW
      exact sh hz hW
    have hk : ∀ k : ℕ, Relation.ReflTransGen R z (h ^ k * (α ^ k) z) := by
      intro k
      induction k with
      | zero => simpa using Relation.ReflTransGen.refl
      | succ k ih =>
        have := tr hh (act ih)
        rw [map_mul, map_pow, hh, ← mul_assoc, ← pow_succ', ← MulAut.mul_apply, ← pow_succ'] at this
        exact hW.trans this
    have hg : α (h ^ p) = h ^ p := by rw [map_pow, hh]
    have hz' := hk p
    rw [ha, MulAut.one_apply] at hz'
    have rep : ∀ {u}, Relation.ReflTransGen R u (h ^ p * u) → ∀ n : ℕ,
        Relation.ReflTransGen R u ((h ^ p) ^ n * u) := by
      intro u hu n
      induction n with
      | zero => simpa using Relation.ReflTransGen.refl
      | succ n ih =>
        rw [pow_succ', mul_assoc]
        exact hu.trans (tr hg ih)
    obtain ⟨n, hn⟩ : ∃ n : ℕ, 2 * x.norm + gap z (α z) + z.norm < ((h ^ p) ^ n).norm := by
      by_contra! hf
      refine Set.infinite_range_of_injective (IsMulTorsionFree.pow_right_injective
        (fun e => h1 ((pow_left_inj hp.ne').mp (e.trans (one_pow p).symm)))) ((finite_ball
          (2 * x.norm + gap z (α z) + z.norm)).subset (Set.range_subset_iff.mpr hf))
    have hαz := act hz'
    rw [map_mul, hg] at hαz
    refine ((sh hz (rep hz' n)).trans ?_).trans (sh (hα z hz) (rep hαz n)).symm
    have h2 : ((h ^ p) ^ n).norm ≤ ((h ^ p) ^ n * z).norm + z.norm := by
      simpa using FreeGroup.norm_mul_le ((h ^ p) ^ n * z) z⁻¹
    have h3 : gap ((h ^ p) ^ n * z) ((h ^ p) ^ n * α z) = gap z (α z) := by simp [gap, mul_assoc]
    unfold Shared
    omega
  have hi : α⁻¹ x ∈ S := by
    have h1 : ∀ k : ℕ, (α ^ k) x ∈ S := fun k => by
      induction k with
      | zero => exact hx
      | succ k ih => rw [pow_succ', MulAut.mul_apply]; exact hα _ ih
    rw [← show α ^ (p - 1) = α⁻¹ by rw [eq_inv_iff_mul_eq_one, ← pow_succ,
      Nat.sub_add_cancel hp, ha]]
    exact h1 _
  have h1 := key _ hi
  rw [MulAut.apply_inv_self] at h1
  obtain ⟨z, hz, hz'⟩ := exists_near α hL (hm _ hi) h1.symm
  have h2 : gap (α x) (α z) ≤ A := by simpa [gap] using hA _ hz'
  have h3 := norm_le_add_gap (α x) (α z)
  have h4 := key x hx
  unfold Shared at h4
  have h5 := gap_le_add x (α x)
  exact ⟨x, hx, by omega⟩

end Walks

section Colouring

open Filter

/- For a permutation of prime order `p`, the points can be coloured by the integers modulo `p` such
that the colour increases by one along every nontrivial cycle. -/
private theorem exists_cyclic_colouring {X : Type*} (T : Equiv.Perm X) {p : ℕ} (hp : p.Prime)
    (ht : T ^ p = 1) : ∃ g : X → ZMod p, ∀ x, T x ≠ x → g (T x) = g x + 1 := by
  let s := Equiv.Perm.SameCycle.setoid T
  have h : ∀ x : X, ∃ i : ℤ, (T ^ i) (Quotient.mk s x).out = x := Quotient.mk_out (s := s)
  choose i hi using h
  refine ⟨fun x => i x, fun x hx => ?_⟩
  have he : Quotient.mk s (T x) = Quotient.mk s x :=
    Quotient.sound (show T.SameCycle (T x) x from ⟨-1, by simp⟩)
  have h1 := hi (T x)
  rw [he] at h1
  have h0 := hi x
  set r := (Quotient.mk s x).out
  have h2 : (T ^ (1 + i x)) r = T x := by rw [zpow_one_add, Equiv.Perm.mul_apply, h0]
  have h3 : (T ^ (i (T x) - (1 + i x))) r = r := by
    rw [sub_eq_neg_add, zpow_add, Equiv.Perm.mul_apply, h1, ← h2, ← Equiv.Perm.mul_apply,
      ← zpow_add, neg_add_cancel, zpow_zero, Equiv.Perm.one_apply]
  by_cases hd : (p : ℤ) ∣ i (T x) - (1 + i x)
  · have := (ZMod.intCast_eq_intCast_iff_dvd_sub (1 + i x) (i (T x)) p).mpr hd
    change ((i (T x) : ℤ) : ZMod p) = (i x : ℤ) + 1
    rw [← this, Int.cast_add, Int.cast_one, add_comm]
  · obtain ⟨a, b, hab⟩ := ((Nat.prime_iff_prime_int.mp hp).coprime_iff_not_dvd).mpr hd
    have h4 : T r = r := by
      have h5 : (T ^ (a * p + b * (i (T x) - (1 + i x)))) r = r := by
        rw [zpow_add, mul_comm a, mul_comm b, zpow_mul, zpow_natCast, ht, one_zpow, one_mul,
          zpow_mul]
        exact Equiv.Perm.zpow_apply_eq_self_of_apply_eq_self h3 b
      rwa [hab, zpow_one] at h5
    have h5 : r = x := (Equiv.Perm.zpow_apply_eq_self_of_apply_eq_self h4 _).symm.trans h0
    exact absurd (h5 ▸ h4) hx

variable {ι : Type} [DecidableEq ι]

/- The powers of an automorphism of finite order are uniformly bounded on every ball. -/
private theorem exists_bound [Finite ι] {α : MulAut (FreeGroup ι)} {p : ℕ} (hp : 0 < p)
    (ha : α ^ p = 1) (R : ℕ) :
    ∃ L : ℕ, ∀ (i : ℤ) (x : FreeGroup ι), x.norm ≤ R → ((α ^ i) x).norm ≤ L := by
  have := finite_zpowers.mpr (isOfFinOrder_iff_pow_eq_one.mpr ⟨p, hp, ha⟩)
  obtain ⟨L, hL⟩ := ((Set.toFinite (Subgroup.zpowers α : Set (MulAut (FreeGroup ι)))).image2
    (fun σ x => FreeGroup.norm (σ x)) (finite_ball R)).bddAbove
  exact ⟨L, fun i x hx => hL ⟨_, ⟨i, rfl⟩, x, hx, rfl⟩⟩

variable (α : MulAut (FreeGroup ι)) (L B : ℕ)

/- All images of `q` under the powers of `α` have length more than `B`. -/
private def Far (q : FreeGroup ι) : Prop := ∀ i : ℤ, B < ((α ^ i) q).norm

private theorem eventually_far [Finite ι] {p : ℕ} (hp : 0 < p) (ha : α ^ p = 1) :
    ∀ᶠ q in cofinite, Far α B q := by
  obtain ⟨L, hL⟩ := exists_bound hp ha B
  refine eventually_cofinite.mpr ((finite_ball L).subset fun q hq => ?_)
  obtain ⟨i, hi⟩ := not_forall.mp hq
  have := hL (-i) _ (not_lt.mp hi)
  rwa [← MulAut.mul_apply, ← zpow_add, neg_add_cancel, zpow_zero, MulAut.one_apply] at this

/- A bounded twisted conjugation between elements far from `1`. -/
private def Step (q q' : FreeGroup ι) : Prop :=
  Far α B q ∧ Far α B q' ∧ ∃ w, (∀ i : ℤ, ((α ^ i) w).norm ≤ L) ∧ w⁻¹ * q * α w = q'

variable {α L B}

private theorem Far.act {q : FreeGroup ι} (h : Far α B q) (j : ℤ) : Far α B ((α ^ j) q) :=
  fun i => by simpa only [zpow_add, MulAut.mul_apply] using h (i + j)

private theorem Step.symm {q q' : FreeGroup ι} (h : Step α L B q q') : Step α L B q' q := by
  obtain ⟨h1, h2, w, hw, rfl⟩ := h
  exact ⟨h2, h1, w⁻¹, fun i => by rw [map_inv, FreeGroup.norm_inv_eq]; exact hw i,
    by simp [mul_assoc]⟩

private theorem Step.act {q q' : FreeGroup ι} (h : Step α L B q q') (j : ℤ) :
    Step α L B ((α ^ j) q) ((α ^ j) q') := by
  obtain ⟨h1, h2, w, hw, rfl⟩ := h
  refine ⟨h1.act j, h2.act j, (α ^ j) w, fun i => by
    simpa only [zpow_add, MulAut.mul_apply] using hw (i + j), ?_⟩
  rw [map_mul, map_mul, map_inv, ← MulAut.mul_apply, ← MulAut.mul_apply,
    (Commute.self_zpow α j).eq]

variable (α L B)

/- Two elements are equivalent if a sequence of such steps joins them. -/
private def component : Setoid (FreeGroup ι) where
  r := Relation.ReflTransGen (Step α L B)
  iseqv := ⟨fun _ => .refl, walk_symm fun _ _ => Step.symm, fun h h' => h.trans h'⟩

variable {α L B}

/- A path of twisted conjugates of `x⁻¹ * α x` comes from a walk that starts at `x`. -/
private theorem exists_walk {q q' : FreeGroup ι} (h : Relation.ReflTransGen (Step α L B) q q')
    {x : FreeGroup ι} (hx : x⁻¹ * α x = q) : ∃ y, y⁻¹ * α y = q' ∧ Relation.ReflTransGen
      (fun u v => (Far α B (v⁻¹ * α v) ∧ Relation.ReflTransGen (Step α L B) q (v⁻¹ * α v)) ∧
        ∀ i : ℕ, gap ((α ^ i) u) ((α ^ i) v) ≤ L) x y := by
  induction h with
  | refl => exact ⟨x, hx, .refl⟩
  | tail h e ih =>
    obtain ⟨y, rfl, hy⟩ := ih
    obtain ⟨w, hw, he⟩ := e.2.2
    have hd : (y * w)⁻¹ * α (y * w) = _ :=
      (by simp [mul_assoc] : _ = w⁻¹ * (y⁻¹ * α y) * α w).trans he
    refine ⟨y * w, hd, hy.tail ⟨by rw [hd]; exact ⟨e.2.1, h.tail e⟩, fun i => ?_⟩⟩
    simpa [gap] using hw i

omit [DecidableEq ι] in
/- For an automorphism `α` of prime order `p`, there is a function to the integers modulo `p` that
every twisted conjugation `q ↦ w⁻¹ * q * α w` changes at finitely many points only, and that
increases by one from `q` to `α q` for all but finitely many `q` of the form `v⁻¹ * α v`. -/
private theorem exists_colouring [Finite ι] {p : ℕ} (hp : p.Prime) (ha : α ^ p = 1) :
    ∃ f : FreeGroup ι → ZMod p, (∀ w, ∀ᶠ q in cofinite, f (w⁻¹ * q * α w) = f q) ∧
      ∀ᶠ q in cofinite, ∀ v, v⁻¹ * α v = q → f (α q) = f q + 1 := by
  classical
  obtain ⟨L, hL⟩ := exists_bound hp.pos ha 1
  obtain ⟨A, hA⟩ := exists_bound hp.pos ha (2 * L)
  let B := A + L
  let s := component α L B
  let T : Equiv.Perm (Quotient s) := Quotient.congr α.toEquiv fun a b =>
    ⟨fun h => h.lift _ fun u v e => by simpa using e.act 1,
      fun h => by
        have := h.lift (α ^ (-1 : ℤ)) fun u v e => e.act (-1)
        change Relation.ReflTransGen (Step α L B) a b
        simpa [Function.onFun] using this⟩
  have ht : ∀ (k : ℕ) q, (T ^ k) (Quotient.mk s q) = Quotient.mk s ((α ^ k) q) := by
    intro k q
    induction k with
    | zero => rfl
    | succ k ih => rw [pow_succ', Equiv.Perm.mul_apply, ih, pow_succ']; rfl
  obtain ⟨g, hg⟩ := exists_cyclic_colouring T hp (Equiv.ext fun q => by
    induction q using Quotient.inductionOn with
    | _ q => rw [ht, ha]; rfl)
  have hinj : ∀ w, Function.Injective fun q => w⁻¹ * q * α w := fun w a b h => by simpa using h
  refine ⟨fun q => g (Quotient.mk s q), fun w => ?_, ?_⟩
  · induction w using FreeGroup.induction_on with
    | one => simp
    | of i =>
      filter_upwards [eventually_far α B hp.pos ha,
        (hinj (FreeGroup.of i)).tendsto_cofinite.eventually (eventually_far α B hp.pos ha)]
        with q h h'
      exact congrArg g (Quotient.sound (Relation.ReflTransGen.single
        (Step.symm ⟨h, h', _, fun j => hL j _ (by simp), rfl⟩)))
    | inv_of i ih =>
      filter_upwards [(hinj (FreeGroup.of i)⁻¹).tendsto_cofinite.eventually ih] with q h
      simpa [mul_assoc] using h.symm
    | mul w v hw hv =>
      filter_upwards [hw, (hinj w).tendsto_cofinite.eventually hv] with q h h'
      simpa [mul_assoc] using h'.trans h
  · filter_upwards [eventually_far α B hp.pos ha] with q hq v hv
    refine hg (Quotient.mk s q) fun he => ?_
    have hr : Relation.ReflTransGen (Step α L B) (α q) q := Quotient.exact he
    have hsym : ∀ {a b}, Relation.ReflTransGen (Step α L B) a b →
        Relation.ReflTransGen (Step α L B) b a := fun h => s.symm h
    have hact : ∀ {a b}, Relation.ReflTransGen (Step α L B) a b →
        Relation.ReflTransGen (Step α L B) (α a) (α b) := fun h =>
      h.lift _ fun u v e => by simpa using e.act 1
    let S : Set (FreeGroup ι) :=
      {y | Far α B (y⁻¹ * α y) ∧ Relation.ReflTransGen (Step α L B) (y⁻¹ * α y) q}
    have hd : ∀ y, (α y)⁻¹ * α (α y) = α (y⁻¹ * α y) := fun y => by rw [map_mul, map_inv]
    obtain ⟨x, hx, hle⟩ := exists_small_step hp.pos ha (fun x hx => by simpa using hL (-1) x hx)
      (fun x hx => by simpa using hA 1 x hx) (S := S)
      ⟨v, by change Far α B (v⁻¹ * α v) ∧ _; rw [hv]; exact ⟨hq, .refl⟩⟩
      (fun x hx => by
        change Far α B ((α x)⁻¹ * α (α x)) ∧ Relation.ReflTransGen _ ((α x)⁻¹ * α (α x)) q
        rw [hd]
        exact ⟨by simpa using hx.1.act 1, (hact hx.2).trans hr⟩)
      (fun h hh x hx => by
        change Far α B ((h * x)⁻¹ * α (h * x)) ∧ Relation.ReflTransGen _ ((h * x)⁻¹ * α (h * x)) q
        rw [show (h * x)⁻¹ * α (h * x) = x⁻¹ * α x by simp [hh, mul_assoc]]
        exact hx)
      (fun x hx => by
        obtain ⟨y, hy, hW⟩ := exists_walk (hx.2.trans (hsym ((hact hx.2).trans hr))) rfl
        have hh : α (y * (α x)⁻¹) = y * (α x)⁻¹ := by
          rw [map_mul, map_inv, eq_mul_of_inv_mul_eq hy, map_mul, map_inv]
          group
        refine ⟨_, hh, ?_⟩
        rw [inv_mul_cancel_right]
        exact walk_mono hW fun u v e => ⟨⟨e.1.1, (hsym e.1.2).trans hx.2⟩, e.2⟩)
    have := hx.1 0
    rw [zpow_zero, MulAut.one_apply] at this
    exact absurd hle (not_le.mpr this)

end Colouring

section PrimeOrder

open Filter

variable {ι : Type} [Finite ι]

/- Below a subgroup of finite index there is a normal subgroup of finite index that every
automorphism preserves. -/
private theorem exists_core (N : Subgroup (FreeGroup ι)) [N.FiniteIndex] :
    ∃ K : Subgroup (FreeGroup ι), K.Normal ∧ K.FiniteIndex ∧ K ≤ N ∧
      ∀ (α : MulAut (FreeGroup ι)), ∀ w ∈ K, α w ∈ K := by
  let Q := FreeGroup ι ⧸ N.normalCore
  have : Finite (FreeGroup ι →* Q) := Finite.of_equiv (ι → Q) FreeGroup.lift
  refine ⟨⨅ f : FreeGroup ι →* Q, f.ker, Subgroup.normal_iInf_normal fun f => inferInstance,
    Subgroup.finiteIndex_iInf fun f => inferInstance, fun w hw => ?_, fun α w hw => ?_⟩
  · exact N.normalCore_le ((QuotientGroup.eq_one_iff _).mp
      (Subgroup.mem_iInf.mp hw (QuotientGroup.mk' N.normalCore)))
  · exact Subgroup.mem_iInf.mpr fun f => Subgroup.mem_iInf.mp hw (f.comp α.toMonoidHom)

/- Finitely many elements are separated by a normal subgroup of finite index, inside a given one,
that every automorphism preserves. -/
private theorem exists_core_injOn (N : Subgroup (FreeGroup ι)) [N.FiniteIndex]
    {S : Set (FreeGroup ι)} (hS : S.Finite) : ∃ K : Subgroup (FreeGroup ι), K.Normal ∧
      K.FiniteIndex ∧ K ≤ N ∧ (∀ (α : MulAut (FreeGroup ι)), ∀ w ∈ K, α w ∈ K) ∧
        ∀ x ∈ S, ∀ k ∈ K, x * k ∈ S → k = 1 := by
  have := hS.to_subtype
  have h (t : S × S) : ∃ N : Subgroup (FreeGroup ι), N.FiniteIndex ∧
      (t.1.val⁻¹ * t.2.val ∈ N → t.1.val⁻¹ * t.2.val = 1) := by
    by_contra! hn
    exact (hn ⊤ inferInstance).2 (Group.eq_one_of_forall_finiteIndexNormalSubgroup _ fun N =>
      (hn N.toSubgroup inferInstance).1)
  choose J hJ h using h
  have : (⨅ t, J t).FiniteIndex := Subgroup.finiteIndex_iInf hJ
  obtain ⟨K, h1, h2, h3, h4⟩ := exists_core (N ⊓ ⨅ t, J t)
  refine ⟨K, h1, h2, h3.trans inf_le_left, h4, fun x hx k hk hxk => ?_⟩
  simpa using h (⟨x, hx⟩, ⟨x * k, hxk⟩) (Subgroup.mem_iInf.mp (h3 (by simpa using hk)).2 _)

/- Let `h` be a function that the twisted conjugations by elements of `K` change at finitely many
points only, and that `α` changes by the function `L` up to finitely many points, where `L` is
invariant under these twisted conjugations. If `L` takes different values at two elements of `K`,
then some finite quotient shows that no twisted conjugation by `K` relates them. -/
private theorem exists_finiteIndex_of_ne {M : Type*} [AddCommGroup M] [Finite M]
    {α : MulAut (FreeGroup ι)} (K : Subgroup (FreeGroup ι)) [K.FiniteIndex]
    (hK : ∀ w ∈ K, α w ∈ K) {h L : FreeGroup ι → M}
    (h1 : ∀ w ∈ K, ∀ᶠ q in cofinite, h (w⁻¹ * q * α w) = h q)
    (h2 : ∀ᶠ q in cofinite, h (α q) = h q + L q)
    (h3 : ∀ w ∈ K, ∀ q, L (w⁻¹ * q * α w) = L q) {q₀ b : FreeGroup ι} (hq : q₀ ∈ K) (hb : b ∈ K) :
    ∃ N : Subgroup (FreeGroup ι), N.FiniteIndex ∧
      ∀ k ∈ K, k⁻¹ * q₀ * α k * b⁻¹ ∈ N → L q₀ = L b := by
  let D (w q : FreeGroup ι) : M := h (w⁻¹ * q * α w) - h q
  let r (q : FreeGroup ι) : M := h (α q) - h q - L q
  have hD : ∀ w ∈ K, (Function.support (D w)).Finite := fun w hw =>
    (eventually_cofinite.mp (h1 w hw)).subset fun q hq he => hq (sub_eq_zero.mpr he)
  have hr : (Function.support r).Finite := (eventually_cofinite.mp h2).subset fun q hq he =>
    hq (by simp only [r, he, add_sub_cancel_left, sub_self])
  let S := (Function.support (D q₀⁻¹) ∪ Function.support (D b)) ∪ (Function.support r ∪
    {α q₀, b, q₀})
  obtain ⟨C, _, _, hCK, hC, hS⟩ := exists_core_injOn K (S := S)
    (((hD _ (inv_mem hq)).union (hD _ hb)).union (hr.union (Set.toFinite _)))
  -- the sums over the cosets of `C`
  let P (v : FreeGroup ι → M) (x : FreeGroup ι) : M := ∑ᶠ k : C, v (x * k)
  have fin : ∀ {v : FreeGroup ι → M}, (Function.support v).Finite → ∀ x,
      (Function.support fun k : C => v (x * k)).Finite := fun hv x =>
    hv.preimage (f := fun k : C => x * k) fun a _ b _ e => Subtype.ext (mul_left_cancel e)
  have P_mul : ∀ v x, ∀ c ∈ C, P v (x * c) = P v x := fun v x c hc => by
    simp only [P, mul_assoc]
    exact finsum_comp_equiv (Equiv.mulLeft (⟨c, hc⟩ : C)) (f := fun k : C => v (x * k))
  have P_twist : ∀ v w x, P (fun q => v (w⁻¹ * q * α w)) x = P v (w⁻¹ * x * α w) := by
    intro v w x
    refine (finsum_congr fun k => congrArg v ?_).trans (finsum_comp_equiv
      (MulAut.conjNormal (α w)⁻¹ : MulAut C).toEquiv (f := fun k : C => v (w⁻¹ * x * α w * k)))
    simp [mul_assoc]
  have P_act : ∀ v x, P (fun q => v (α q)) x = P v (α x) := by
    intro v x
    let e : C ≃ C := ⟨fun k => ⟨α k, hC α k k.2⟩, fun k => ⟨α⁻¹ k, hC α⁻¹ k k.2⟩,
      fun k => Subtype.ext (MulAut.inv_apply_self _ α k),
      fun k => Subtype.ext (MulAut.apply_inv_self _ α k)⟩
    exact (finsum_congr fun k : C => congrArg v (map_mul α x k)).trans
      (finsum_comp_equiv e (f := fun k : C => v (α x * k)))
  have P_one : ∀ {v : FreeGroup ι → M}, Function.support v ⊆ S → ∀ x ∈ S, P v x = v x := by
    intro v hv x hx
    refine (finsum_eq_single _ (1 : C) fun k hk => ?_).trans (by simp)
    by_contra hne
    exact hk (Subtype.ext (hS x hx k k.2 (hv hne)))
  have coc : ∀ w ∈ K, ∀ v ∈ K, ∀ x,
      P (D (w * v)) x = P (D w) x + P (D v) (w⁻¹ * x * α w) := by
    intro w hw v hv x
    rw [← P_twist, ← finsum_add_distrib (fin (hD w hw) x)
      (fin ((hD v hv).preimage (f := fun q => w⁻¹ * q * α w) fun a _ b _ e => by simpa using e) x)]
    refine finsum_congr fun k => ?_
    simp only [D, mul_inv_rev, map_mul, mul_assoc]
    abel
  have act : ∀ w ∈ K, ∀ x, P (D (α w)) (α x) + P r x = P (D w) x + P r (w⁻¹ * x * α w) := by
    intro w hw x
    have hr' := hr.preimage (f := fun q => w⁻¹ * q * α w) fun a _ b _ e => by simpa using e
    rw [← P_twist, ← P_act, ← finsum_add_distrib (fin ((hD _ (hK w hw)).preimage (f := α)
      α.injective.injOn) x) (fin hr x), ← finsum_add_distrib (fin (hD w hw) x) (fin hr' x)]
    refine finsum_congr fun k => ?_
    have he := h3 w hw (x * k)
    simp only [D, r, map_mul, map_inv] at he ⊢
    rw [he]
    abel
  let Φ : C →* Multiplicative (FreeGroup ι ⧸ C → M) := MonoidHom.mk'
    (fun v => Multiplicative.ofAdd fun c => P (D v) c.out) fun v w => by
      refine congrArg Multiplicative.ofAdd (funext fun c => ?_)
      rw [Subgroup.coe_mul, coc _ (hCK v.2) _ (hCK w.2)]
      refine congrArg _ ?_
      have hc : (c.out)⁻¹ * (v.val⁻¹ * c.out * α v) ∈ C := by
        rw [← mul_assoc]
        exact mul_mem (by simpa [mul_assoc] using ‹C.Normal›.conj_mem _ (inv_mem v.2) (c.out)⁻¹)
          (hC α _ v.2)
      simpa using P_mul (D w) c.out _ hc
  have hΦ : ∀ v ∈ Φ.ker.map C.subtype, v ∈ C ∧ ∀ x, P (D v) x = 0 := by
    rintro _ ⟨v, hv, rfl⟩
    refine ⟨v.2, fun x => ?_⟩
    have h0 := congrFun (congrArg Multiplicative.toAdd (MonoidHom.mem_ker.mp hv))
      (x : FreeGroup ι ⧸ C)
    have hx : (x : FreeGroup ι ⧸ C).out⁻¹ * x ∈ C := QuotientGroup.eq.mp (Quotient.out_eq' _)
    have h1 := P_mul (D v) (x : FreeGroup ι ⧸ C).out _ hx
    rw [mul_inv_cancel_left] at h1
    exact h1.trans h0
  have : (Φ.ker.map C.subtype).FiniteIndex := ⟨by
    rw [Subgroup.index_map_subtype]
    exact mul_ne_zero Subgroup.FiniteIndex.index_ne_zero Subgroup.FiniteIndex.index_ne_zero⟩
  refine ⟨(Φ.ker.map C.subtype).normalCore, inferInstance, fun k hk hT => ?_⟩
  set T := k⁻¹ * q₀ * α k with hTd
  have hT' : b⁻¹ * T ∈ Φ.ker.map C.subtype := Subgroup.normalCore_le _ (by
    simpa [mul_assoc] using (inferInstance : (Φ.ker.map C.subtype).normalCore.Normal).conj_mem _ hT
      b⁻¹)
  have hbT : ∀ v, P v T = P v b := fun v => by
    simpa using P_mul v b _ (hΦ _ hT').1
  have e1 := act k hk q₀
  have e2 : α k = q₀⁻¹ * k * b * (b⁻¹ * T) := by rw [hTd]; group
  have hw : q₀⁻¹ * k * b ∈ K := mul_mem (mul_mem (inv_mem hq) hk) hb
  rw [← hTd, hbT, e2, coc _ hw _ (hCK (hΦ _ hT').1), (hΦ _ hT').2, add_zero,
    coc _ (mul_mem (inv_mem hq) hk) _ hb, coc _ (inv_mem hq) _ hk,
    show q₀⁻¹⁻¹ * α q₀ * α q₀⁻¹ = q₀ by rw [map_inv]; group,
    show (q₀⁻¹ * k)⁻¹ * α q₀ * α (q₀⁻¹ * k) = T by rw [hTd, map_mul, map_inv]; group, hbT] at e1
  have m1 : α q₀ ∈ S := .inr (.inr (.inl rfl))
  have m2 : b ∈ S := .inr (.inr (.inr (.inl rfl)))
  have m3 : q₀ ∈ S := .inr (.inr (.inr (.inr rfl)))
  rw [P_one (v := D q₀⁻¹) (fun _ h => .inl (.inl h)) _ m1,
    P_one (v := D b) (fun _ h => .inl (.inr h)) _ m2,
    P_one (v := r) (fun _ h => .inr (.inl h)) _ m2,
    P_one (v := r) (fun _ h => .inr (.inl h)) _ m3] at e1
  simp only [D, r, inv_inv, map_inv, mul_inv_cancel_right, inv_mul_cancel, one_mul] at e1
  rw [← sub_eq_zero] at e1 ⊢
  rw [← neg_eq_zero, ← e1]
  abel

/- For an automorphism `α` of prime order, the solutions `w` of the equation `w⁻¹ * α w = b` in a
sufficiently fine finite quotient come, modulo `K`, from solutions in the free group. -/
private theorem exists_lift_of_prime {α : MulAut (FreeGroup ι)} {p : ℕ} (hp : p.Prime)
    (ha : α ^ p = 1) (K : Subgroup (FreeGroup ι)) [K.FiniteIndex] (hK : ∀ w ∈ K, α w ∈ K)
    {b : FreeGroup ι} (hb : b ∈ K) :
    ∃ N : Subgroup (FreeGroup ι), N.FiniteIndex ∧
      ∀ w, w⁻¹ * α w * b⁻¹ ∈ N → ∃ k ∈ K, (w * k)⁻¹ * α (w * k) = b := by
  classical
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨f, hf, hf'⟩ := exists_colouring hp ha
  suffices ∀ a, ∃ N : Subgroup (FreeGroup ι), N.FiniteIndex ∧ ∀ k ∈ K,
      (a * k)⁻¹ * α (a * k) * b⁻¹ ∈ N → ∃ k ∈ K, (a * k)⁻¹ * α (a * k) = b by
    choose N hN h using fun c : FreeGroup ι ⧸ K => this c.out
    refine ⟨⨅ c, N c, Subgroup.finiteIndex_iInf hN, fun w hw => ?_⟩
    have hk : (w : FreeGroup ι ⧸ K).out⁻¹ * w ∈ K := QuotientGroup.eq.mp (Quotient.out_eq' _)
    obtain ⟨k, hk', he⟩ := h w _ hk (by
      rw [mul_inv_cancel_left]; exact Subgroup.mem_iInf.mp hw _)
    exact ⟨w⁻¹ * (w : FreeGroup ι ⧸ K).out * k,
      mul_mem (by simpa using inv_mem hk) hk', by simpa [mul_assoc] using he⟩
  intro a
  by_cases hq : a⁻¹ * α a ∈ K
  swap
  · refine ⟨K, inferInstance, fun k hk h => absurd ?_ hq⟩
    have h1 := mul_mem (mul_mem hk (mul_mem h hb)) (inv_mem (hK k hk))
    simpa [mul_assoc] using h1
  -- the twisted conjugates that come from the coset of `a`
  let O : Set (FreeGroup ι) := {q | ∃ k ∈ K, (a * k)⁻¹ * α (a * k) = q}
  have O1 : ∀ w ∈ K, ∀ q ∈ O, w⁻¹ * q * α w ∈ O := by
    rintro w hw _ ⟨k, hk, rfl⟩
    exact ⟨k * w, mul_mem hk hw, by simp [mul_assoc]⟩
  have O2 : ∀ w ∈ K, ∀ q, w⁻¹ * q * α w ∈ O ↔ q ∈ O := fun w hw q =>
    ⟨fun h => by simpa [mul_assoc] using O1 w⁻¹ (inv_mem hw) _ h, O1 w hw q⟩
  have O3 : ∀ q ∈ O, α q ∈ O := by
    rintro _ ⟨k, hk, rfl⟩
    exact ⟨a⁻¹ * α a * α k, mul_mem hq (hK k hk), by simp [mul_assoc]⟩
  have O4 : ∀ q, α q ∈ O ↔ q ∈ O := fun q => ⟨fun h => by
    have h1 : ∀ i : ℕ, (α ^ i) (α q) ∈ O := fun i => by
      induction i with
      | zero => exact h
      | succ i ih => rw [pow_succ', MulAut.mul_apply]; exact O3 _ ih
    have h2 := h1 (p - 1)
    rwa [← MulAut.mul_apply, ← pow_succ, Nat.sub_add_cancel hp.pos, ha] at h2, O3 q⟩
  obtain ⟨N, hN, h⟩ := exists_finiteIndex_of_ne (M := ZMod p) K hK
    (h := fun q => if q ∈ O then f q else 0) (L := fun q => if q ∈ O then 1 else 0)
    (fun w hw => (hf w).mono fun q h => by simp only [O2 w hw, h])
    (hf'.mono fun q h => by
      by_cases hqO : q ∈ O
      · obtain ⟨k, -, hk⟩ := id hqO
        simp only [O4, ite_eq_left hqO, h _ hk]
      · simp only [O4, ite_eq_right hqO, add_zero])
    (fun w hw q => by simp only [O2 w hw]) hq hb
  refine ⟨N, hN, fun k hk hk' => ?_⟩
  have h1 := h k hk (by simpa [mul_assoc] using hk')
  have h2 : a⁻¹ * α a ∈ O := ⟨1, one_mem K, by simp⟩
  by_contra hbO
  rw [ite_eq_left h2, ite_eq_right (show b ∉ O from hbO)] at h1
  exact one_ne_zero h1

end PrimeOrder

section FiniteOrder

/- A finitely generated free group has a finite basis. -/
private theorem exists_basis (H : Type*) [Group H] [IsFreeGroup H] [Group.FG H] :
    ∃ r : ℕ, Nonempty (FreeGroup (Fin r) ≃* H) := by
  classical
  let C := Multiplicative (ZMod 2)
  obtain ⟨S, hS⟩ := Group.exists_of_isMulFG H
  have : Finite (H →* C) := Finite.of_injective (fun f : H →* C => fun x : S => f x) fun f g h =>
    MonoidHom.eq_of_eqOn_dense hS fun x hx => congrFun h ⟨x, hx⟩
  have : Finite (IsFreeGroup.Generators H → C) := Finite.of_equiv (H →* C) IsFreeGroup.lift.symm
  have : Finite (IsFreeGroup.Generators H) := Finite.of_injective
    (fun i : IsFreeGroup.Generators H => fun j => if i = j then
      Multiplicative.ofAdd (1 : ZMod 2) else (1 : C)) fun i j h => by
        by_contra hn
        have e := congrFun h j
        have he : (0 : ZMod 2) = 1 := by simpa [hn, C] using congrArg Multiplicative.toAdd e
        exact zero_ne_one he
  let := Fintype.ofFinite (IsFreeGroup.Generators H)
  exact ⟨_, ⟨(FreeGroup.freeGroupCongr (Fintype.equivFin _)).symm.trans (IsFreeGroup.mulEquiv H)⟩⟩

/- A subgroup of finite index of a finitely generated subgroup `H` contains the trace on `H` of a
subgroup of finite index of the free group. -/
private theorem exists_trace_le {n : ℕ} (H : Subgroup (FreeGroup (Fin n))) [Group.FG H]
    (N : Subgroup H) [N.FiniteIndex] : ∃ J : Subgroup (FreeGroup (Fin n)), J.FiniteIndex ∧
      ∀ x : H, x.val ∈ J → x ∈ N := by
  classical
  have : Fintype (H ⧸ N) := Fintype.ofFinite _
  have hN : (N.map H.subtype).FG := (Group.fg_iff_subgroup_fg _).mp
    (Group.fg_of_surjective (H.subtype.subgroupMap_surjective N))
  let B : Finset (FreeGroup (Fin n)) :=
    (Finset.univ.filter fun c : H ⧸ N => c.out ∉ N).image fun c => (c.out : FreeGroup (Fin n))
  obtain ⟨Q, _, _, q, _, h⟩ := FreeGroup.RoseSeparation.common_quotient (N.map H.subtype) hN B (by
    intro b hb ⟨n, hn, he⟩
    obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hb
    exact (Finset.mem_filter.mp hc).2 ((Subtype.ext he : n = c.out) ▸ hn))
  refine ⟨q.ker, inferInstance, fun x hx => ?_⟩
  by_contra hxN
  have hn : x⁻¹ * (x : H ⧸ N).out ∈ N := QuotientGroup.eq.mp (Quotient.out_eq' _).symm
  have ho : (x : H ⧸ N).out ∉ N := fun ho => hxN (by simpa using N.mul_mem ho (N.inv_mem hn))
  exact h _ (Finset.mem_image.mpr ⟨_, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ho⟩, rfl⟩)
    ⟨_, ⟨_, hn, rfl⟩, by simp [MonoidHom.mem_ker.mp hx]⟩

variable {G : Type*} [Group G]

/- In the following lemmas, `y` acts on the image of `j` by conjugation as the automorphism `α`. -/
private theorem map_pow_apply {F : Type*} [Group F] {j : F →* G} {α : MulAut F} {y : G}
    (hα : ∀ w, j (α w) = y * j w * y⁻¹) (k : ℕ) (w : F) :
    j ((α ^ k) w) = y ^ k * j w * (y ^ k)⁻¹ := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ', MulAut.mul_apply, hα, ih, pow_succ']; group

private theorem eq_mul_of_conj_eq {F : Type*} [Group F] {j : F →* G} {α : MulAut F} {x y : G}
    (hα : ∀ w, j (α w) = y * j w * y⁻¹) {w c : F} (h : j w * x * (j w)⁻¹ = j c * y) :
    x = j (w⁻¹ * c * α w) * y := by
  rw [map_mul, map_mul, map_inv, hα, mul_assoc _ (j c), ← mul_assoc (j c), ← mul_assoc (j c), ← h]
  group

private theorem exists_pow_eq {F : Type*} [Group F] {j : F →* G} {α : MulAut F} {y : G}
    (hα : ∀ w, j (α w) = y * j w * y⁻¹) {N : Subgroup F} (hN : ∀ w ∈ N, α w ∈ N) {b : F}
    (hb : b ∈ N) (k : ℕ) : ∃ c ∈ N, (j b * y) ^ k = j c * y ^ k := by
  induction k with
  | zero => exact ⟨1, one_mem N, by simp⟩
  | succ k ih =>
    obtain ⟨c, hc, h⟩ := ih
    refine ⟨b * α c, mul_mem hb (hN c hc), ?_⟩
    rw [pow_succ', h, map_mul, hα, pow_succ']
    group

/- Conjugation by an element that normalizes the image of an embedding. -/
private theorem exists_aut {F : Type*} [Group F] {j : F →* G} (hj : Function.Injective j) {y : G}
    (h : ∀ w, ∃ v, j v = y * j w * y⁻¹) (h' : ∀ w, ∃ v, j v = y⁻¹ * j w * y) :
    ∃ α : MulAut F, ∀ w, j (α w) = y * j w * y⁻¹ := by
  choose f hf using h
  choose g hg using h'
  exact ⟨{ toFun := f
           invFun := g
           left_inv := fun w => hj (by rw [hg, hf]; group)
           right_inv := fun w => hj (by rw [hf, hg]; group)
           map_mul' := fun v w => hj (by rw [map_mul, hf, hf, hf, map_mul]; group) }, hf⟩

open MathlibExt.GroupTheory.FixedSubgroupBasisLengthKourovka14Problem23Wanted (fixedSubgroup)

/- Let `y` act on a free subgroup of finite rank as an automorphism of finite order. If, for every
subgroup `N` of finite index of the free group, some conjugate of `x` by the free group lies in
`N * y`, then `x` is conjugate to `y` by an element of the free group. -/
private theorem exists_conj_eq_of_finite_order (m : ℕ) (hm : 0 < m) :
    ∀ {n : ℕ} {j : FreeGroup (Fin n) →* G}, Function.Injective j →
      ∀ {α : MulAut (FreeGroup (Fin n))} {x y : G}, (∀ w, j (α w) = y * j w * y⁻¹) → α ^ m = 1 →
        (∀ N : Subgroup (FreeGroup (Fin n)), N.FiniteIndex →
          ∃ w, ∃ c ∈ N, j w * x * (j w)⁻¹ = j c * y) → ∃ w, j w * x * (j w)⁻¹ = y := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
  intro n j hj α x y hα ha h
  -- the element is a translate of `y`
  have hx : ∀ {x : G}, (∀ N : Subgroup (FreeGroup (Fin n)), N.FiniteIndex →
      ∃ w, ∃ c ∈ N, j w * x * (j w)⁻¹ = j c * y) → ∃ b, x = j b * y := fun h => by
    obtain ⟨w, c, -, he⟩ := h ⊤ inferInstance
    exact ⟨_, eq_mul_of_conj_eq hα he⟩
  have conj : ∀ b w, j w * (j b * y) * (j w)⁻¹ = j (w * b * (α w)⁻¹) * y := fun b w => by
    rw [map_mul, map_mul, map_inv, hα]
    group
  by_cases hm1 : m = 1
  · obtain ⟨b, rfl⟩ := hx h
    rw [hm1, pow_one] at ha
    have hb : b = 1 := Group.eq_one_of_forall_finiteIndexNormalSubgroup _ fun N => by
      obtain ⟨w, c, hc, he⟩ := h N.toSubgroup inferInstance
      rw [conj, mul_left_inj, hj.eq_iff, ha, MulAut.one_apply] at he
      have := (inferInstance : N.toSubgroup.Normal).conj_mem c hc w⁻¹
      rw [← he] at this
      change b ∈ N.toSubgroup
      simpa [mul_assoc] using this
    exact ⟨1, by simp [hb]⟩
  obtain ⟨p, hp, d, rfl⟩ := Nat.exists_prime_and_dvd hm1
  have hd : 0 < d := Nat.pos_of_mul_pos_left hm
  have hlt : d < p * d := by have := hp.one_lt; nlinarith
  let σ := α ^ d
  have hσ : ∀ w, j (σ w) = y ^ d * j w * (y ^ d)⁻¹ := map_pow_apply hα d
  have hσp : σ ^ p = 1 := by rw [← pow_mul, Nat.mul_comm, ha]
  have conjσ : ∀ b w, j w * (j b * y ^ d) * (j w)⁻¹ = j (w * b * (σ w)⁻¹) * y ^ d := fun b w => by
    rw [map_mul, map_mul, map_inv, hσ]
    group
  -- conjugate `x` so that its power is the power of `y`
  obtain ⟨u, hu⟩ : ∃ u, (j u * x * (j u)⁻¹) ^ d = y ^ d := by
    obtain ⟨b, rfl⟩ := hx h
    obtain ⟨b', -, hb'⟩ := exists_pow_eq hα (N := ⊤) (fun w _ => Subgroup.mem_top _)
      (Subgroup.mem_top b) d
    obtain ⟨N, hN, hl⟩ := exists_lift_of_prime hp hσp ⊤ (fun w _ => Subgroup.mem_top _)
      (Subgroup.mem_top b')
    obtain ⟨C, _, _, hCN, hC⟩ := exists_core N
    obtain ⟨w, c, hc, he⟩ := h C inferInstance
    obtain ⟨c', hc', he'⟩ := exists_pow_eq hα (hC α) hc d
    rw [← he, conj_pow, hb', conjσ, mul_left_inj, hj.eq_iff] at he'
    obtain ⟨k, -, hk⟩ := hl w (hCN (by
      have := ‹C.Normal›.conj_mem _ (inv_mem hc') w⁻¹
      rw [← he'] at this
      simpa [mul_assoc] using this))
    refine ⟨w * k, ?_⟩
    rw [conj_pow, hb', conjσ, ← hk]
    simp [mul_assoc]
  replace h : ∀ N : Subgroup (FreeGroup (Fin n)), N.FiniteIndex →
      ∃ w, ∃ c ∈ N, j w * (j u * x * (j u)⁻¹) * (j w)⁻¹ = j c * y := fun N hN => by
    obtain ⟨w, c, hc, he⟩ := h N hN
    exact ⟨w * u⁻¹, c, hc, by rw [← he, map_mul, map_inv]; group⟩
  suffices ∃ w, j w * (j u * x * (j u)⁻¹) * (j w)⁻¹ = y by
    obtain ⟨w, hw⟩ := this
    exact ⟨w * u, by rw [← hw, map_mul]; group⟩
  generalize j u * x * (j u)⁻¹ = x at h hu ⊢
  obtain ⟨b, rfl⟩ := hx h
  -- pass to the subgroup fixed by the power
  let H := fixedSubgroup σ
  have mem : ∀ w, w ∈ H ↔ σ w = w := fun w => Iff.rfl
  have mem' : ∀ w, w ∈ H ↔ Commute (y ^ d) (j w) := fun w => by
    rw [mem, ← hj.eq_iff, hσ, mul_inv_eq_iff_eq_mul]
    rfl
  have : Group.FG H := FreeGroup.fg_fixedSubgroup σ
  obtain ⟨r, ⟨e⟩⟩ := exists_basis H
  let j' : FreeGroup (Fin r) →* G := j.comp (H.subtype.comp e.toMonoidHom)
  have hj'e : ∀ w, j' w = j (e w).val := fun _ => rfl
  have hj'b : ∀ h : H, j' (e.symm h) = j h := fun h => by rw [hj'e, e.apply_symm_apply]
  have hj' : Function.Injective j' := hj.comp (Subtype.val_injective.comp e.injective)
  have hyd : Commute (y ^ d) y := Commute.pow_self y d
  obtain ⟨α', hα'⟩ : ∃ α' : MulAut (FreeGroup (Fin r)), ∀ w, j' (α' w) = y * j' w * y⁻¹ := by
    refine exists_aut hj' (fun w => ?_) fun w => ?_
    · have hw : α (e w) ∈ H := (mem' _).mpr (by
        rw [hα]; exact (hyd.mul_right ((mem' _).mp (e w).2)).mul_right hyd.inv_right)
      exact ⟨e.symm ⟨_, hw⟩, by rw [hj'b, hα]; rfl⟩
    · have hi : j (α⁻¹ (e w)) = y⁻¹ * j (e w) * y := by
        have := hα (α⁻¹ (e w))
        rw [MulAut.apply_inv_self] at this
        rw [this]
        group
      have hw : α⁻¹ (e w) ∈ H := (mem' _).mpr (by
        rw [hi]; exact (hyd.inv_right.mul_right ((mem' _).mp (e w).2)).mul_right hyd)
      exact ⟨e.symm ⟨_, hw⟩, by rw [hj'b, hi]; rfl⟩
  have ha' : α' ^ d = 1 := MulEquiv.ext fun w => hj' (by
    rw [map_pow_apply hα', MulAut.one_apply, hj'e, ((mem' _).mp (e w).2).eq, mul_inv_cancel_right])
  obtain ⟨w, hw⟩ := ih d hlt hd hj' (x := j b * y) hα' ha' fun U hU => by
    have : (U.map e.toMonoidHom).FiniteIndex := ⟨by
      rw [Subgroup.index_map_of_bijective e.bijective]; exact hU.index_ne_zero⟩
    obtain ⟨J, _, hJ⟩ := exists_trace_le H (U.map e.toMonoidHom)
    obtain ⟨J', _, _, hJJ, hJ'⟩ := exists_core J
    obtain ⟨N, _, hl⟩ := exists_lift_of_prime hp hσp J' (hJ' σ) (one_mem J')
    obtain ⟨C, _, _, hCN, hC⟩ := exists_core (N ⊓ J')
    obtain ⟨w, c, hc, he⟩ := h C inferInstance
    obtain ⟨c', hc', he'⟩ := exists_pow_eq hα (hC α) hc d
    have hcw : c' = w * (σ w)⁻¹ := hj (mul_right_cancel (b := y ^ d) (by
      rw [← he', ← he, conj_pow, hu]
      simpa using conjσ 1 w))
    obtain ⟨k, hk, hwk⟩ := hl w (hCN (by
      have := ‹C.Normal›.conj_mem _ (inv_mem hc') w⁻¹
      rw [hcw] at this
      simpa [mul_assoc] using this)).1
    have hfix : w * k ∈ H := (mem _).mpr (inv_mul_eq_one.mp hwk).symm
    rw [conj, mul_left_inj, hj.eq_iff] at he
    -- the difference for the new conjugator
    have hv : w * k * b * (α (w * k))⁻¹ ∈ J' := by
      have h1 : k * (b * (α k)⁻¹ * b⁻¹) ∈ J' :=
        mul_mem hk (‹J'.Normal›.conj_mem _ (inv_mem (hJ' α k hk)) b)
      have h2 := mul_mem (‹J'.Normal›.conj_mem _ h1 w) (hCN hc).2
      rw [← he] at h2
      simpa [mul_assoc] using h2
    have hvH : w * k * b * (α (w * k))⁻¹ ∈ H := (mem' _).mpr (by
      have h1 := (mem' _).mp hfix
      have h2 : Commute (y ^ d) (j b * y) := hu ▸ Commute.pow_self _ d
      have h3 := ((h1.mul_right h2).mul_right h1.inv_right).mul_right hyd.inv_right
      rw [conj, mul_inv_cancel_right] at h3
      exact h3)
    obtain ⟨t, ht, hte⟩ := hJ ⟨_, hvH⟩ (hJJ hv)
    refine ⟨e.symm ⟨_, hfix⟩, t, ht, ?_⟩
    have : j' t = j (w * k * b * (α (w * k))⁻¹) := congrArg (fun z : H => j z) hte
    rw [hj'b, conj, this]
  exact ⟨e w, hw⟩

end FiniteOrder

section Extension

open Multiplicative

/- Elements that are conjugate in every finite quotient have the same image in the integers. -/
private theorem map_eq_of_forall_finiteIndex {G : Type*} [Group G] (χ : G →* Multiplicative ℤ)
    {x y : G} (h : ∀ M : Subgroup G, M.Normal → M.FiniteIndex → ∃ g, g * x * g⁻¹ * y⁻¹ ∈ M) :
    χ x = χ y := by
  by_contra hne
  have hd0 : toAdd (χ x) - toAdd (χ y) ≠ 0 := fun h0 => hne (toAdd.injective (sub_eq_zero.mp h0))
  let k := (toAdd (χ x) - toAdd (χ y)).natAbs + 1
  let f : G →* Multiplicative (ZMod k) := (AddMonoidHom.toMultiplicative (Int.castAddHom _)).comp χ
  obtain ⟨g, hg⟩ := h f.ker inferInstance inferInstance
  rw [MonoidHom.mem_ker, map_mul, map_mul, map_mul, map_inv, map_inv, mul_comm (f g),
    mul_inv_cancel_right, mul_inv_eq_one] at hg
  have h1 := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ k).mp (congrArg toAdd hg).symm
  have h2 := Int.natAbs_le_of_dvd_ne_zero h1 hd0
  simp only [Int.natAbs_natCast, k] at h2
  omega

variable {G : Type*} [Group G]

/- Let a free group of finite rank be embedded in `G` as a normal subgroup, and let `z` be a central
element such that this subgroup and `z` generate a subgroup of finite index, with representatives
`t`, that contains the `m`-th power of every element. Suppose that a homomorphism `χ` to the
integers kills the free subgroup and no nontrivial power of `z`. Then `G` is conjugacy
separable. -/
private theorem isConjugacySeparable_of_embedding {n : ℕ} {j : FreeGroup (Fin n) →* G}
    (hj : Function.Injective j) (hn : ∀ g w, ∃ v, j v = g * j w * g⁻¹) {z : G}
    (hz : ∀ g, Commute z g) {χ : G →* Multiplicative ℤ} (hχ : ∀ w, χ (j w) = 1)
    (hχz : ∀ e : ℤ, χ (z ^ e) = 1 → z ^ e = 1) {I : Type*} [Finite I] (t : I → G)
    (ht : ∀ g, ∃ w i, ∃ e : ℤ, g = j w * t i * z ^ e) {m : ℕ} (hm : 0 < m)
    (hpow : ∀ g, ∃ v, ∃ e : ℤ, g ^ m = j v * z ^ e) : IsConjugacySeparable G := by
  have hz' : ∀ (e : ℤ) g, Commute (z ^ e) g := fun e g => (hz g).zpow_left e
  have aut : ∀ g, ∃ α : MulAut (FreeGroup (Fin n)), ∀ w, j (α w) = g * j w * g⁻¹ := fun g =>
    exists_aut hj (hn g) fun w => by simpa using hn g⁻¹ w
  intro x y h
  have hxy : χ x = χ y := map_eq_of_forall_finiteIndex χ h
  -- conjugacy modulo the subgroups of finite index of the free subgroup
  have h1 : ∀ C : Subgroup (FreeGroup (Fin n)), C.Normal → C.FiniteIndex →
      (∀ (α : MulAut (FreeGroup (Fin n))), ∀ w ∈ C, α w ∈ C) →
        ∃ g, ∃ c ∈ C, g * x * g⁻¹ = j c * y := by
    intro C _ _ hC
    let M : Subgroup G := {
      carrier := {g | ∃ c ∈ C, ∃ e : ℤ, g = j c * z ^ e}
      one_mem' := ⟨1, one_mem C, 0, by simp⟩
      mul_mem' := by
        rintro _ _ ⟨c, hc, e, rfl⟩ ⟨c', hc', e', rfl⟩
        refine ⟨c * c', mul_mem hc hc', e + e', ?_⟩
        rw [map_mul, zpow_add, mul_assoc, ← mul_assoc (z ^ e), (hz' e _).eq]
        simp only [mul_assoc]
      inv_mem' := by
        rintro _ ⟨c, hc, e, rfl⟩
        exact ⟨c⁻¹, inv_mem hc, -e, by rw [mul_inv_rev, ← zpow_neg, (hz' _ _).eq, map_inv]⟩ }
    have hM : M.Normal := ⟨by
      rintro _ ⟨c, hc, e, rfl⟩ g
      obtain ⟨α, hα⟩ := aut g
      refine ⟨α c, hC α c hc, e, ?_⟩
      rw [hα, ← mul_assoc, mul_assoc _ (z ^ e), (hz' e _).eq, ← mul_assoc]⟩
    have : Finite (G ⧸ M) := by
      refine Finite.of_surjective (fun q : (FreeGroup (Fin n) ⧸ C) × I =>
        ((j q.1.out * t q.2 : G) : G ⧸ M)) fun q => ?_
      induction q using QuotientGroup.induction_on with
      | H g =>
        obtain ⟨w, i, e, rfl⟩ := ht g
        refine ⟨((w : FreeGroup (Fin n) ⧸ C), i), QuotientGroup.eq.mpr ?_⟩
        have hc : (w : FreeGroup (Fin n) ⧸ C).out⁻¹ * w ∈ C := QuotientGroup.eq.mp
          (Quotient.out_eq' _)
        have h2 := hM.conj_mem _ (show j ((w : FreeGroup (Fin n) ⧸ C).out⁻¹ * w) ∈ M from
          ⟨_, hc, 0, by simp⟩) (t i)⁻¹
        have h3 := mul_mem h2 (show z ^ e ∈ M from ⟨1, one_mem C, e, by simp⟩)
        simpa [mul_assoc] using h3
    obtain ⟨g, c, hc, e, he⟩ := h M hM Subgroup.finiteIndex_of_finite_quotient
    have h2 := congrArg χ he
    simp only [map_mul, map_inv, hχ, one_mul, mul_comm (χ g), mul_inv_cancel_right, hxy,
      mul_inv_cancel] at h2
    rw [hχz e h2.symm, mul_one, mul_inv_eq_iff_eq_mul] at he
    exact ⟨g, c, hc, he⟩
  -- one representative serves for all of them
  obtain ⟨i, hi⟩ : ∃ i, ∀ N : Subgroup (FreeGroup (Fin n)), N.FiniteIndex →
      ∃ w, ∃ c ∈ N, j w * (t i * x * (t i)⁻¹) * (j w)⁻¹ = j c * y := by
    by_contra! hc
    choose N hN h2 using hc
    have : (⨅ i, N i).FiniteIndex := Subgroup.finiteIndex_iInf hN
    obtain ⟨C, hCn, hCf, hCN, hC⟩ := exists_core (⨅ i, N i)
    obtain ⟨g, c, hc, he⟩ := h1 C hCn hCf hC
    obtain ⟨w, i, e, rfl⟩ := ht g
    refine h2 i w c (Subgroup.mem_iInf.mp (hCN hc) i) ?_
    rw [← he, mul_inv_rev, mul_assoc _ (z ^ e), (hz' e x).eq]
    group
  have hc : IsConj x (t i * x * (t i)⁻¹) := isConj_iff.mpr ⟨t i, rfl⟩
  refine hc.trans ?_
  have hxy' : χ (t i * x * (t i)⁻¹) = χ y := by
    rw [map_mul, map_mul, map_inv, mul_comm (χ _), mul_inv_cancel_right, hxy]
  generalize t i * x * (t i)⁻¹ = x at hi hxy' ⊢
  -- the powers are conjugate
  obtain ⟨α, hα⟩ := aut y
  obtain ⟨v, e, hv⟩ := hpow y
  obtain ⟨u, hu⟩ : ∃ u, x ^ m = j u * z ^ e := by
    obtain ⟨u, e', hu⟩ := hpow x
    refine ⟨u, ?_⟩
    have h2 := congrArg (· ^ m) hxy'
    simp only [← map_pow, hu, hv, map_mul, hχ, one_mul] at h2
    have h3 := hχz (e' - e) (by rw [zpow_sub, map_mul, map_inv, h2, mul_inv_cancel])
    rw [hu, ← sub_add_cancel e' e, zpow_add, h3, one_mul]
  obtain ⟨w₀, hw₀⟩ := isConj_iff.mp (FreeGroup.isConjugacySeparable (Fin n) u v fun N _ _ => by
    obtain ⟨C, _, _, hCN, hC⟩ := exists_core N
    obtain ⟨w, c, hc, he⟩ := hi C inferInstance
    obtain ⟨c', hc', he'⟩ := exists_pow_eq hα (hC α) hc m
    rw [← he, conj_pow, hu, hv, ← mul_assoc, ← mul_assoc, mul_assoc _ (z ^ e), (hz' e _).eq,
      ← mul_assoc, mul_left_inj, ← map_mul, ← map_inv, ← map_mul, ← map_mul, hj.eq_iff] at he'
    exact ⟨w, hCN (by rw [he', mul_inv_cancel_right]; exact hc')⟩)
  refine (isConj_iff.mpr ⟨j w₀, rfl⟩ : IsConj x (j w₀ * x * (j w₀)⁻¹)).trans ?_
  have hx : (j w₀ * x * (j w₀)⁻¹) ^ m = y ^ m := by
    rw [conj_pow, hu, hv, ← hw₀, map_mul, map_mul, map_inv, ← mul_assoc, mul_assoc _ (z ^ e),
      (hz' e _).eq, ← mul_assoc]
  replace hi : ∀ N : Subgroup (FreeGroup (Fin n)), N.FiniteIndex →
      ∃ w, ∃ c ∈ N, j w * (j w₀ * x * (j w₀)⁻¹) * (j w)⁻¹ = j c * y := fun N hN => by
    obtain ⟨w, c, hc, he⟩ := hi N hN
    exact ⟨w * w₀⁻¹, c, hc, by rw [← he, map_mul, map_inv]; group⟩
  generalize j w₀ * x * (j w₀)⁻¹ = x at hi hx ⊢
  by_cases hv1 : v = 1
  · have ha : α ^ m = 1 := MulEquiv.ext fun w => hj (by
      rw [map_pow_apply hα, hv, hv1, map_one, one_mul, (hz' e _).eq, mul_inv_cancel_right]; rfl)
    obtain ⟨w, hw⟩ := exists_conj_eq_of_finite_order m hm hj hα ha hi
    exact isConj_iff.mpr ⟨j w, hw⟩
  · obtain ⟨w, c, -, he⟩ := hi ⊤ inferInstance
    obtain rfl := eq_mul_of_conj_eq hα he
    set b := w⁻¹ * c * α w
    have hcy : Commute y (j v) := by
      have h2 : Commute y (j v * z ^ e) := hv ▸ (Commute.pow_self y m).symm
      simpa using h2.mul_right (hz' e y).inv_left.symm
    have hcx : Commute (j b * y) (j v) := by
      have h2 : Commute (j b * y) (j v * z ^ e) := hv ▸ hx ▸ (Commute.pow_self _ m).symm
      simpa using h2.mul_right (hz' e _).inv_left.symm
    have hcb : Commute b v := hj (by
      simpa using (hcx.mul_left hcy.inv_left).eq)
    obtain ⟨a, k, l, hb, hl⟩ := IsFreeGroup.commute_iff_exists_zpow.mp hcb
    have hl0 : l ≠ 0 := fun h0 => hv1 (by rw [hl, h0, zpow_zero])
    have hαa : α a = a := (zpow_left_inj hl0).mp (by
      rw [← map_zpow, ← hl]
      exact hj (by rw [hα, hcy.eq, mul_inv_cancel_right]))
    have hby : Commute (j b) y := by
      have h2 : j (α b) = j b := by rw [hb, map_zpow, hαa]
      rw [hα, mul_inv_eq_iff_eq_mul] at h2
      exact h2.symm
    rw [hby.mul_pow, mul_eq_right, ← map_pow, ← map_one j, hj.eq_iff] at hx
    have hb1 : b = 1 := (pow_left_inj hm.ne').mp (hx.trans (one_pow m).symm)
    rw [hb1, map_one, one_mul]

/- If a power of an automorphism of a free group is inner, it is the conjugation by an element that
the automorphism fixes. -/
private theorem exists_fixed_conj {ι : Type*} {φ : MulAut (FreeGroup ι)} {m : ℕ} {c : FreeGroup ι}
    (hc : φ ^ m = MulAut.conj c) : ∃ c, φ ^ m = MulAut.conj c ∧ φ c = c := by
  rcases subsingleton_or_nontrivial ι with hι | hι
  · have h1 : ∀ (i : ι) (w : FreeGroup ι), Commute (FreeGroup.of i) w := fun i w => by
      induction w using FreeGroup.induction_on with
      | one => exact Commute.one_right _
      | of k => rw [Subsingleton.elim k i]
      | inv_of k h => exact h.inv_right
      | mul v w hv hw => exact hv.mul_right hw
    have h2 : ∀ v w : FreeGroup ι, Commute v w := fun v w => by
      induction v using FreeGroup.induction_on with
      | one => exact Commute.one_left _
      | of k => exact h1 k w
      | inv_of k h => exact h.inv_left
      | mul v v' hv hv' => exact hv.mul_left hv'
    refine ⟨1, hc.trans (MulEquiv.ext fun w => ?_), map_one φ⟩
    rw [MulAut.conj_apply, (h2 c w).eq, mul_inv_cancel_right, map_one, MulAut.one_apply]
  · refine ⟨c, hc, ?_⟩
    have h1 : c⁻¹ * φ c ∈ Subgroup.center (FreeGroup ι) := Subgroup.mem_center_iff.mpr fun w => by
      have h2 : (φ * φ ^ m) (φ⁻¹ w) = (φ ^ m * φ) (φ⁻¹ w) := by rw [(Commute.self_pow φ m).eq]
      simp only [hc, MulAut.mul_apply, MulAut.conj_apply, map_mul, map_inv,
        MulAut.apply_inv_self] at h2
      have h3 : φ c * w = c * w * c⁻¹ * φ c := by rw [← h2]; group
      rw [mul_assoc, h3]
      group
    rw [FreeGroup.center_eq_bot_of_nontrivial, Subgroup.mem_bot, inv_mul_eq_one] at h1
    exact h1.symm

open SemidirectProduct in
private theorem isConjugacySeparable_semidirectProduct {ι : Type*} [Finite ι]
    (φ : MulAut (FreeGroup ι)) {m : ℕ} (hm : 0 < m) {c : FreeGroup ι}
    (hc : φ ^ m = MulAut.conj c) : IsConjugacySeparable
      (FreeGroup ι ⋊[zpowersHom (MulAut (FreeGroup ι)) φ] Multiplicative ℤ) := by
  obtain ⟨c, hc, hφc⟩ := exists_fixed_conj hc
  have := Fintype.ofFinite ι
  let e := FreeGroup.freeGroupCongr (Fintype.equivFin ι).symm
  let G := FreeGroup ι ⋊[zpowersHom (MulAut (FreeGroup ι)) φ] Multiplicative ℤ
  let z : G := inl c⁻¹ * inr (ofAdd (m : ℤ))
  have act : ∀ (k : ℤ) (w : FreeGroup ι), (inr (ofAdd k) : G) * inl w = inl ((φ ^ k) w) *
      inr (ofAdd k) := fun k w => by
    rw [← mul_inv_eq_iff_eq_mul, ← map_inv, ← inl_aut]; rfl
  have hφk : ∀ k : ℤ, (φ ^ k) c = c := fun k => by
    let S : Subgroup (MulAut (FreeGroup ι)) := MulAction.stabilizer _ c
    exact S.zpow_mem (show φ ∈ S from hφc) k
  have hz : ∀ g, Commute z g := fun g => by
    have h1 : ∀ w, Commute z (inl w) := fun w => by
      have : φ ^ (m : ℤ) = MulAut.conj c := by rw [zpow_natCast, hc]
      rw [Commute, SemiconjBy, mul_assoc, act, this, ← mul_assoc, ← map_mul, ← mul_assoc, ← map_mul]
      congr 2
      rw [MulAut.conj_apply]
      group
    have h2 : ∀ k : ℤ, Commute z (inr (ofAdd k)) := fun k => by
      rw [Commute, SemiconjBy, mul_assoc, ← map_mul inr, ← mul_assoc, act,
        show (φ ^ k) c⁻¹ = c⁻¹ by rw [map_inv, hφk], mul_assoc, ← map_mul inr, mul_comm (ofAdd k)]
    rw [← inl_left_mul_inr_right g]
    exact (h1 _).mul_right (h2 (toAdd g.right))
  have hzk : ∀ k : ℤ, (inr (ofAdd (m * k)) : G) = inl (c ^ k) * z ^ k := fun k => by
    have h1 : (inr (ofAdd (m : ℤ)) : G) = inl c * z := by
      rw [← mul_assoc, ← map_mul, mul_inv_cancel, map_one, one_mul]
    rw [show ofAdd ((m : ℤ) * k) = ofAdd (m : ℤ) ^ k by rw [← ofAdd_zsmul, smul_eq_mul, mul_comm],
      map_zpow, h1, ((hz _).symm).mul_zpow, map_zpow]
  refine isConjugacySeparable_of_embedding (j := inl.comp e.toMonoidHom)
    (inl_injective.comp e.injective) (fun g w => ?_) hz (χ := rightHom) (fun w => rfl)
    (fun k hk => ?_) (fun i : Fin m => inr (ofAdd (i : ℤ))) (fun g => ?_) hm fun g => ?_
  · refine ⟨e.symm (g * inl (e w) * g⁻¹).left, ?_⟩
    refine (congrArg inl (e.apply_symm_apply _)).trans (SemidirectProduct.ext rfl ?_)
    simp
  · have h1 : rightHom z = ofAdd (m : ℤ) :=
      (map_mul rightHom _ _).trans (by rw [rightHom_inl, rightHom_inr, one_mul])
    rw [map_zpow, h1, ← ofAdd_zsmul, ofAdd_eq_one, smul_eq_mul] at hk
    rw [(mul_eq_zero.mp hk).resolve_right (by exact_mod_cast hm.ne'), zpow_zero]
  · have hm0 : (0 : ℤ) < m := by exact_mod_cast hm
    let k := toAdd g.right
    have h1 := Int.emod_nonneg k hm0.ne'
    have h2 := Int.emod_lt_of_pos k hm0
    refine ⟨e.symm (g.left * c ^ (k / m)), ⟨(k % m).toNat, by omega⟩, k / m, ?_⟩
    have h3 : (inl (e (e.symm (g.left * c ^ (k / m)))) : G) = inl g.left * inl (c ^ (k / m)) := by
      rw [e.apply_symm_apply, map_mul]
    change g = inl (e _) * inr (ofAdd (((k % m).toNat : ℕ) : ℤ)) * z ^ (k / m)
    rw [h3, Int.toNat_of_nonneg h1, mul_assoc, ((hz _).zpow_left _).symm.eq,
      mul_assoc (inl g.left), ← mul_assoc (inl (c ^ (k / m))), ← hzk, ← map_mul, ← ofAdd_add,
      Int.mul_ediv_add_emod]
    exact (inl_left_mul_inr_right g).symm
  · let k := toAdd g.right
    refine ⟨e.symm ((g ^ m).left * c ^ k), k, ?_⟩
    change _ = inl (e _) * z ^ k
    rw [e.apply_symm_apply, map_mul, mul_assoc, ← hzk, show ofAdd ((m : ℤ) * k) = (g ^ m).right by
      rw [show (g ^ m).right = g.right ^ m from map_pow rightHom g m]
      exact toAdd.injective (by simp [k])]
    exact (inl_left_mul_inr_right _).symm

private theorem isConjugacySeparable_of_finiteIndex {G : Type*} [Group G] (F : Subgroup G)
    [F.Normal] [F.FiniteIndex] [IsFreeGroup F] [Group.FG F] : IsConjugacySeparable G := by
  obtain ⟨n, ⟨e⟩⟩ := exists_basis F
  refine isConjugacySeparable_of_embedding (j := F.subtype.comp e.toMonoidHom)
    (Subtype.val_injective.comp e.injective) (fun g w => ?_) (z := 1) (fun g => Commute.one_left g)
    (χ := 1) (fun w => rfl) (fun k _ => one_zpow k) (fun q : G ⧸ F => q.out) (fun g => ?_)
    (Nat.pos_of_ne_zero F.index_ne_zero_of_finite) fun g => ?_
  · refine ⟨e.symm ⟨_, ‹F.Normal›.conj_mem _ (e w).2 g⟩, ?_⟩
    exact congrArg Subtype.val (e.apply_symm_apply _)
  · have hg : g * (g : G ⧸ F).out⁻¹ ∈ F := by
      have h1 := inv_mem (‹F.Normal›.conj_mem _ (QuotientGroup.eq.mp (Quotient.out_eq'
        (g : G ⧸ F))) (g : G ⧸ F).out)
      simpa [mul_assoc] using ‹F.Normal›.conj_mem _ (inv_mem h1) 1
    refine ⟨e.symm ⟨_, hg⟩, g, 0, ?_⟩
    rw [zpow_zero, mul_one]
    change g = (e (e.symm _)).val * _
    rw [e.apply_symm_apply, inv_mul_cancel_right]
  · refine ⟨e.symm ⟨_, F.pow_index_mem g⟩, 0, ?_⟩
    rw [zpow_zero, mul_one]
    exact (congrArg Subtype.val (e.apply_symm_apply ⟨g ^ F.index, F.pow_index_mem g⟩)).symm

end Extension

/-- **The mapping torus of an automorphism of a free group of finite rank is conjugacy separable if
a positive power of the automorphism is inner.** Let $\varphi$ be an automorphism of a free group
$F$ of finite rank such that $\varphi^m$ is an inner automorphism for some integer $m > 0$, and let
$G = F \rtimes_\varphi \mathbb{Z}$ be the semidirect product in which the generator $1$ of
$\mathbb{Z}$ acts on $F$ as $\varphi$. If the images of two elements of $G$ are conjugate in $G/N$
for every normal subgroup $N$ of finite index in $G$, then the two elements are conjugate in $G$. -/
public theorem FreeGroup.isConjugacySeparable_semidirectProduct_of_pow_eq_conj {ι : Type*}
    [Finite ι] (φ : MulAut (FreeGroup ι)) {m : ℕ} (hm : 0 < m) {c : FreeGroup ι}
    (hc : φ ^ m = MulAut.conj c) : IsConjugacySeparable
      (FreeGroup ι ⋊[zpowersHom (MulAut (FreeGroup ι)) φ] Multiplicative ℤ) :=
  isConjugacySeparable_semidirectProduct φ hm hc

/-- **Finite extensions of free groups of finite rank are conjugacy separable.** Let $G$ be a group
with a normal subgroup $F$ of finite index that is a free group of finite rank. If the images of two
elements of $G$ are conjugate in $G/N$ for every normal subgroup $N$ of finite index in $G$, then
the two elements are conjugate in $G$.

Source: J. L. Dyer, Separating conjugates in free-by-finite groups, J. London Math. Soc. (2) 20
(1979); formalized here. -/
public theorem Subgroup.isConjugacySeparable_of_isFreeGroup {G : Type*} [Group G] (F : Subgroup G)
    [F.Normal] [F.FiniteIndex] [IsFreeGroup F] [Group.FG F] : IsConjugacySeparable G :=
  isConjugacySeparable_of_finiteIndex F
