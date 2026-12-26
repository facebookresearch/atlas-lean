/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.PeriodicStabilizer.Reduction
public import Mathlib.Algebra.Group.Action.Opposite

/-!
# Colors on a marked sphere

A turn acts on the incoming color on the right to give the outgoing color.
Partners have the same color. When a face is cut at two factored turns,
the intermediate colors must agree. When an edge is removed, the partner
condition lets the remaining darts retain their colors.
-/

@[expose] public noncomputable section

namespace MathlibExt.GroupTheory.PeriodicStabilizer

open Equiv Equiv.Perm MetaMathlibExt MulOpposite

variable {D G C L : Type*} [Group G] [MulAction Gᵐᵒᵖ C]
  {F J : Perm D} {s : Finset D} {t : D → Bool} {p : D → C} {v : D → L} {w : D → G}
  {a b : D}

/-- A bipartite sphere with an offending set of marked vertices and a
right action transporting colors around each face. Vertex values are
specified on every dart, including darts outside the selected component. -/
structure Diagram (s : Finset D) (F J : Perm D) (t : D → Bool) (p : D → C)
    (v : D → L) (w : D → G) : Prop extends BipartiteSphere s F J t where
  /-- Partner darts carry the same color. -/
  matchColor : ∀ x ∈ s, p (J x) = p x
  /-- The label at the next dart takes the current color to its color. -/
  step : ∀ x ∈ s, op (w (F x)) • p x = p (F x)
  /-- A vertex step preserves the value. -/
  value : ∀ x, v (F (J x)) = v x
  /-- There is one mark, or there are two with different values. -/
  bad : Offending s (SameCycle.setoid (F * J)) (marked (F * J) w) v

/-- Values agree at any two darts of a vertex of a diagram. -/
theorem Diagram.eq_value (h : Diagram s F J t p v w) (hc : (F * J).SameCycle a b) :
    v a = v b :=
  have hle : SameCycle.setoid (F * J) ≤ Setoid.ker v :=
    sameCycle_setoid_le_iff.mpr fun x => (h.value x).symm
  hle hc

/-- The incoming color at an active dart advances by its own label. -/
theorem Diagram.incoming (h : Diagram s F J t p v w) (ha : a ∈ s) :
    op (w a) • p (F.symm a) = p a := by
  simpa using h.step (F.symm a) ((h.face _).mp (by simpa))

variable [DecidableEq D]

/-- Replace the labels at two cut sites, giving the first priority if they
coincide. -/
def replacePair (a b : D) (x y : G) (w : D → G) (d : D) :=
  if d = a then x else if d = b then y else w d

variable [Finite D]

/-- In a finite diagram, at distinct sites of the same type and value on one face,
exchange the initial factors of two labels. If the colors between the factors
coincide, some component of the cut is an offending diagram with the old colors.
-/
theorem Diagram.cut (h : Diagram s F J t p v w) (ha : a ∈ s) (hb : b ∈ s) (ne : a ≠ b)
    (hc : F.SameCycle a b) (ht : t a = t b) (hv : v a = v b)
    {x y z u : G} (ea : w a = x * y) (eb : w b = z * u)
    (mid : op x • p (F.symm a) = op z • p (F.symm b)) :
    ∃ q ⊆ s, Diagram q (swap a b * F) J t p v (replacePair a b (z * y) (x * u) w) := by
  let l := replacePair a b x z (fun _ => 1)
  let r := replacePair a b y u w
  have e : (fun d => l d * r d) = w := by
    ext d
    simp only [l, r, replacePair]
    split_ifs <;> simp_all only [one_mul]
  have k : (fun d => l (swap a b d) * r d) = replacePair a b (z * y) (x * u) w := by
    ext d
    by_cases da : d = a
    · simp [l, r, da, replacePair, ne.symm]
    by_cases db : d = b
    · simp [l, r, db, replacePair, ne.symm]
    simp [l, r, replacePair, swap_apply_of_ne_of_ne da db, da, db]
  obtain ⟨q, sub, _, sp, bad⟩ := h.toBipartiteSphere.cut_labels ha hb ne hc ht hv
    (fun h' => h.eq_value h') l r (e.symm ▸ h.bad)
  rw [k] at bad
  refine ⟨q, sub, sp, fun d hd => h.matchColor d (sub hd), ?_, ?_, bad⟩
  · intro d hd
    rw [Perm.mul_apply]
    by_cases da : F d = a
    · rw [da, swap_apply_left]
      have step := h.incoming hb
      rw [eb, op_mul, mul_smul, ← mid, ← da, F.symm_apply_apply] at step
      simpa [replacePair, ne.symm, mul_smul] using step
    by_cases db : F d = b
    · rw [db, swap_apply_right]
      have step := h.incoming ha
      rw [ea, op_mul, mul_smul, mid, ← db, F.symm_apply_apply] at step
      simpa [replacePair, mul_smul] using step
    rw [swap_apply_of_ne_of_ne da db]
    simpa [replacePair, da, db] using h.step d (sub hd)
  intro x
  rw [Perm.mul_apply, apply_swap_eq_self hv, h.value]

/-- When selected partner darts of a finite diagram lie on distinct faces,
deleting the pair and multiplying adjacent turns gives an offending diagram on all
other selected darts. -/
theorem Diagram.remove (h : Diagram s F J t p v w) (ha : a ∈ s) (hj : J a = b)
    (hc : ¬F.SameCycle a b) :
    Diagram ((s.erase a).erase b) (bypass F a b) J t p v
      (combine b (F a) (combine a (F b) w)) := by
  have hb : b ∈ s := hj ▸ (h.partner _).mpr ha
  have hk : J b = a := hj ▸ h.paired _ ha
  have hab : a ≠ b := fun e => hc (e.sameCycle _)
  have na : F a ≠ a := fun e => h.faceType a ha (congrArg t e)
  have nb : F b ≠ b := fun e => h.faceType b hb (congrArg t e)
  have nab : F a ≠ b := fun e => hc (e ▸ (SameCycle.refl F a).apply_right)
  have nba : a ≠ F b := fun e => hc (e.symm ▸ (SameCycle.refl F b).apply_left)
  have eq : p b = p a := hj ▸ h.matchColor _ ha
  refine ⟨h.toBipartiteSphere.remove ha hj hc, fun x hx =>
    h.matchColor x (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hx)), ?_, ?_,
    h.bad.remove h.toBipartiteSphere ha hj hc⟩
  · intro d hd
    obtain ⟨db, hd⟩ := Finset.mem_erase.mp hd
    obtain ⟨da, hd⟩ := Finset.mem_erase.mp hd
    have step := h.step d hd
    have xa := F.injective.ne da
    have xb := F.injective.ne db
    have fab := F.injective.ne hab
    rw [bypass, Perm.mul_apply, Perm.mul_apply]
    by_cases ea : F d = a
    · rw [ea] at step ⊢
      rw [swap_apply_left, swap_apply_of_ne_of_ne nb fab.symm]
      simp [combine, nb, fab.symm, nba.symm, mul_smul, step, ← eq, h.step b hb]
    by_cases eb : F d = b
    · rw [eb] at step ⊢
      rw [swap_apply_of_ne_of_ne hab.symm nb.symm, swap_apply_left]
      simp [combine, nab, hab.symm, nb.symm, na, fab, mul_smul, step, eq, h.step a ha]
    rw [swap_apply_of_ne_of_ne ea xb, swap_apply_of_ne_of_ne eb xa]
    simpa [combine, ea, eb, xa, xb] using step
  have va : v a = v (F b) := (by rw [← hj, h.value])
  have vb : v b = v (F a) := (by rw [← hk, h.value])
  intro d
  rw [bypass, Perm.mul_apply, apply_swap_eq_self vb, Perm.mul_apply, apply_swap_eq_self va, h.value]

end MathlibExt.GroupTheory.PeriodicStabilizer
