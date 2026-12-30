/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Logics.FirstOrder.NonAbelianVarietyElementaryTheoryKourovka4Problem63.Support
public import Mathlib.Order.Filter.AtTopBot.Basic

/-!
# Detecting intersecting supports by commutation

Each site has a fiber of countably many coordinates. An additive family prescribes exponents
for the eventual values on those fibers. The cutoff is local to a fiber: this permits both
single-coordinate tests and simultaneous tests on the initial segments of *all* fibers.
-/

@[expose] public section

namespace Cslib.GroupInterpretation

open Filter

variable {G : Type} [Group G]

/-- Every test commuting with `x` also commutes with `t`. -/
def Double (x t : G) : Prop := ∀ z, Commute z x → Commute z t

/-- A noncentral common double-centralizer element survives any two blockers. -/
def Overlap (x y : G) : Prop := ∀ u v : G, ∃ t : G,
  (¬ ∀ z, Commute z t) ∧ Double x t ∧ Double y t ∧ Commute u t ∧ Commute v t

namespace Coeff

variable {B A I : Type} [Group B] [AddGroup A] (c : Coeff B) (f : A →+ (I → ℤ))

/-- The value on each fiber eventually agrees with the specified power. -/
def Tracks (x : I × ℕ → B) (p : A) : Prop :=
  ∀ i, ∀ᶠ n in atTop, x (i, n) = c.a ^ f p i

/-- The subgroup allowing a separate finite perturbation at each site. -/
def power : Subgroup (I × ℕ → B) where
  carrier := {x | ∃ p, c.Tracks f x p}
  one_mem' := ⟨0, fun i ↦ Eventually.of_forall fun n ↦ by simp⟩
  mul_mem' := by
    rintro x y ⟨p, hp⟩ ⟨q, hq⟩
    refine ⟨p + q, fun i ↦ ((hp i).and (hq i)).mono fun n hn ↦ ?_⟩
    simp [hn.1, hn.2, zpow_add]
  inv_mem' := by
    rintro x ⟨p, hp⟩
    refine ⟨-p, fun i ↦ (hp i).mono fun n hn ↦ ?_⟩
    simp [hn, zpow_neg]

/-- An unperturbed element with the specified exponents. -/
def realize (p : A) : c.power f :=
  ⟨fun j ↦ c.a ^ f p j.1, p, fun _ ↦ Eventually.of_forall fun _ ↦ rfl⟩

theorem tracks_realize (p : A) : c.Tracks f (c.realize f p).val p :=
  fun _ ↦ Eventually.of_forall fun _ ↦ rfl

private theorem small (x : I × ℕ → B) (h : ∀ i, ∀ᶠ n in atTop, x (i, n) = 1) :
    x ∈ c.power f := ⟨0, fun i ↦ (h i).mono fun n hn ↦ by simp [hn]⟩

open scoped Classical in
private noncomputable def spike (j : I × ℕ) (b : B) : c.power f :=
  ⟨Pi.mulSingle j b, c.small f _ fun i ↦ (eventually_gt_atTop j.2).mono fun n hn ↦
    Pi.mulSingle_eq_of_ne (show (i, n) ≠ j from fun e ↦ hn.ne (congrArg Prod.snd e.symm)) _⟩

variable {c f}

private theorem pointwise {x y : c.power f} :
    Commute x y ↔ ∀ j, Commute (x.val j) (y.val j) :=
  ⟨fun h j ↦ congrArg (fun z : c.power f ↦ z.val j) h.eq, fun h ↦ Subtype.ext (funext h)⟩

private theorem at_spike {x : c.power f} {j : I × ℕ} {b : B} :
    Commute x (c.spike f j b) ↔ Commute (x.val j) b := by
  classical
  rw [pointwise]
  constructor
  · intro h
    simpa [spike] using h j
  · intro h k
    by_cases hk : k = j
    · subst k
      simpa [spike] using h
    · simp [spike, Pi.mulSingle_eq_of_ne hk]

private theorem central_at {x t : c.power f} (h : Double x t) {j : I × ℕ}
    (hx : x.val j ∈ Subgroup.center B) : t.val j ∈ Subgroup.center B := by
  refine Subgroup.mem_center_iff.mpr fun b ↦ ?_
  have hb : Commute (c.spike f j b) x :=
    (at_spike.mpr (show Commute b (x.val j) from Subgroup.mem_center_iff.mp hx b).symm).symm
  exact (at_spike.mp (h _ hb).symm).symm.eq

private theorem shared {x y : c.power f} {p q : A} (hx : c.Tracks f x.val p)
    (hy : c.Tracks f y.val q) {i : I} (hp : c.a ^ f p i ∉ Subgroup.center B)
    (hq : c.a ^ f q i ∉ Subgroup.center B) : Overlap x y := by
  intro u v
  obtain ⟨r, hr⟩ := u.property
  obtain ⟨s, hs⟩ := v.property
  obtain ⟨n, ⟨ex, ey⟩, eu, ev⟩ := (((hx i).and (hy i)).and ((hr i).and (hs i))).exists
  let j := (i, n)
  refine ⟨c.spike f j (c.a ^ (f p i * f q i)), ?_, ?_, ?_, ?_, ?_⟩
  · intro h
    apply c.common _ _ hp hq
    refine Subgroup.mem_center_iff.mpr fun b ↦ ?_
    have hb := at_spike.mp (h (c.spike f j b))
    simpa [spike] using hb.eq
  · intro z hz
    rw [at_spike, zpow_mul]
    rw [← ex]
    exact (pointwise.mp hz j).zpow_right _
  · intro z hz
    rw [at_spike, mul_comm (f p i), zpow_mul]
    rw [← ey]
    exact (pointwise.mp hz j).zpow_right _
  · rw [at_spike, show u.val j = _ from eu]
    exact (Commute.refl _).zpow_zpow _ _
  · rw [at_spike, show v.val j = _ from ev]
    exact (Commute.refl _).zpow_zpow _ _

/-- Overlap detects exactly the sites where both prescribed powers are noncentral. -/
theorem overlap_iff {x y : c.power f} {p q : A} (hx : c.Tracks f x.val p)
    (hy : c.Tracks f y.val q) : Overlap x y ↔
      ∃ i, c.a ^ f p i ∉ Subgroup.center B ∧ c.a ^ f q i ∉ Subgroup.center B := by
  classical
  refine ⟨fun ho ↦ ?_, fun ⟨_, hp, hq⟩ ↦ shared hx hy hp hq⟩
  by_contra h
  let bad (j : I × ℕ) := x.val j ∉ Subgroup.center B ∧ y.val j ∉ Subgroup.center B
  have clear (i : I) : ∀ᶠ n in atTop, ¬ bad (i, n) := by
    refine ((hx i).and (hy i)).mono fun n hn hd ↦ h ⟨i, ?_, ?_⟩
    · rw [← hn.1]; exact hd.1
    · rw [← hn.2]; exact hd.2
  let block (b : B) : c.power f := ⟨fun j ↦ if bad j then b else 1,
    c.small f _ fun i ↦ (clear i).mono fun _ hn ↦ ite_eq_right hn⟩
  obtain ⟨t, ht, dx, dy, hb, hc⟩ := ho (block c.b) (block c.c)
  apply ht
  intro z
  refine pointwise.mpr fun j ↦ Subgroup.mem_center_iff.mp ?_ _
  by_cases hbad : bad j
  · apply c.detect
    · simpa [block, hbad] using pointwise.mp hb j
    · simpa [block, hbad] using pointwise.mp hc j
  · by_cases h₁ : x.val j ∈ Subgroup.center B
    · exact central_at dx h₁
    · exact central_at dy (by_contra fun h₂ ↦ hbad ⟨h₁, h₂⟩)

end Coeff

end Cslib.GroupInterpretation
