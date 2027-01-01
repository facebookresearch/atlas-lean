/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.BinaryBranchShift.LoopSections
import Mathlib.GroupTheory.Coset.Basic

/-!
# Diagrams mapped into a coset graph

Positions represent right cosets of a subgroup `H` and may repeat. Realization means
that each edge label carries the assigned coset at its source to the assigned coset at
its target. When an element of `H` flips the root, either copy of a position can be
realized in either projected stabilizer.
-/

@[expose] public section

namespace MathlibExt.GroupTheory.BinaryBranchShift

open Letter

/-- The right coset represented by `p` is carried to that of `q` by `g`. -/
def Edge (H : Subgroup Γ) (p g q : Γ) : Prop := p * g * q⁻¹ ∈ H

/-- A subgroup contains a root flip. -/
def Flips (H : Subgroup Γ) : Prop := ∃ h ∈ H, root h false = true

/-- A section position above `p`, chosen to start at bit `j` and finish at bit `i`. -/
def Position (H : Subgroup Γ) (j : Bool) (p : Γ) (i : Bool) (q : Γ) : Prop :=
  ∃ h ∈ H, root (h * p) j = i ∧ sec (h * p) j = q

variable {H : Subgroup Γ} {p q r x y : Γ}

/-- Concatenate two right coset steps. -/
theorem Edge.mul (h : Edge H p x q) (k : Edge H q y r) : Edge H p (x * y) r := by
  unfold Edge at *
  simpa [mul_assoc] using H.mul_mem h k

/-- Reverse a right coset step. -/
theorem Edge.inv (h : Edge H p x q) : Edge H q x⁻¹ p := by
  unfold Edge at *
  simpa [mul_assoc] using H.inv_mem h

/-- The identity gives a loop at each representative. -/
theorem edge_refl (H : Subgroup Γ) (p : Γ) : Edge H p 1 p := by simp [Edge]

/-- One can follow any group element from a given representative. -/
theorem edge_right (H : Subgroup Γ) (p x : Γ) : Edge H p x (p * x) := by simp [Edge]

/-- A loop can be transported along an edge by conjugating its label. -/
theorem Edge.transport (h : Edge H p x q) (k : Edge H q y q) :
    Edge H p (x * y * x⁻¹) p := (h.mul k).mul h.inv

/-- When the subgroup contains a flip, there is a section position for every representative and
pair of start and finish bits. -/
theorem Flips.position (h : Flips H) (j : Bool) (p : Γ) (i : Bool) :
    ∃ q, Position H j p i q := by
  by_cases he : root p j = i
  · exact ⟨_, 1, H.one_mem, by simpa using he, rfl⟩
  obtain ⟨x, hx, hf⟩ := h
  refine ⟨_, x, hx, ?_, rfl⟩
  rw [root_mul, root_flip hf, root_not]
  cases ht : root p j <;> cases i <;> simp_all

/-- Lifting a step uses its section at the intermediate starting bit. -/
theorem Edge.lift {j i : Bool} {u v : Γ} (h : Edge H p x q)
    (hu : Position H j p i u) (hv : Position H j q (root x i) v) :
    Edge (child H j) u (sec x i) v := by
  obtain ⟨a, ha, he, rfl⟩ := hu
  obtain ⟨b, hb, hf, rfl⟩ := hv
  have hr : root (a * p * x) j = root (b * q) j := by rw [root_mul, he, hf]
  refine ⟨a * p * x * (b * q)⁻¹, ?_, ?_, ?_⟩
  · simpa [mul_assoc] using H.mul_mem (H.mul_mem ha h) (H.inv_mem hb)
  · have ht : root (a * p * x * (b * q)⁻¹) j = j := by
      rw [root_mul, hr, root_cancel]
    cases j
    · exact ht
    · rw [root_bit] at ht
      simpa using ht
  · rw [sec_mul, hr, sec_cancel, sec_mul, he]

/-- A swap gives the same section position on the opposite sheet. -/
theorem Position.swap {j i : Bool} (h : Position H j p i q) :
    Position H j (p * gen a) (!i) q := by
  obtain ⟨x, hx, hr, rfl⟩ := h
  refine ⟨x, hx, ?_, ?_⟩ <;> rw [← mul_assoc] <;>
    simp only [root_mul, root_gen, pass, sec_mul, sec_gen, part, gen_idle, mul_one] at hr ⊢;
    rw [hr]

/-- A directed loop turns into its next directed letter on sheet one. -/
theorem Position.loop {j : Bool} {t : Letter} (h : Position H j p true q)
    (ht : t.live = true) (he : Edge H p (gen t) p) :
    Edge (child H j) q (gen (t.part true)) q := by
  have hr : root (gen t) true = true := by
    cases t <;> simp_all [Letter.live, pass]
  rw [← sec_gen]
  exact he.lift h (hr.symm ▸ h)

namespace Diagram

variable {V E : Type} {G : Diagram V E} {f : V → Γ}

/-- All edges are realized at the indicated coset representatives. -/
def Realized (G : Diagram V E) (H : Subgroup Γ) (f : V → Γ) : Prop :=
  ∀ e, Edge H (f (G.src e)) (gen (G.lab e)) (f (G.dst e))

/-- Each step in a realized graph gives a coset step. -/
theorem Realized.step (h : G.Realized H f) {u v : V} {x : Letter} (s : G.Step u x v) :
    Edge H (f u) (gen x) (f v) := by
  cases s with
  | fwd e => exact h e
  | rev e => simpa using (h e).inv

/-- Any walk gives a coset step for its product. -/
theorem Realized.read (h : G.Realized H f) {u v : V} {w : List Letter} (s : G.Read u w v) :
    Edge H (f u) (eval w) (f v) := by
  induction s with
  | nil => exact edge_refl _ _
  | cons hs _ ih => rw [eval_cons]; exact (h.step hs).mul ih

/-- A diagram connected from the base has a realization in its loop subgroup at the base. -/
theorem Spans.realized {u : V} (hs : G.Spans u) : ∃ f, G.Realized (G.loops u) f := by
  choose w hw using hs
  refine ⟨fun v => eval (w v), fun e => ?_⟩
  exact ⟨_, (hw (G.src e)).append (.cons (.fwd e) (hw (G.dst e)).reverse),
    by simp [mul_assoc]⟩

/-- An active realized diagram forces the subgroup to contain a root flip. -/
theorem Realized.flips (h : G.Realized H f) (ha : G.Active) : Flips H := by
  by_contra he
  apply ha
  refine ⟨fun v => root (f v) false, fun e => ?_⟩
  have hz : ∀ g ∈ H, root g false = false := by
    intro g hg
    exact Bool.eq_false_of_not_eq_true (fun ht => he ⟨g, hg, ht⟩)
  have ht := hz _ (h e)
  rw [root_mul, root_mul, root_inv, root_gen, root_bit (f (G.dst e))] at ht
  have aux : ∀ (x : Letter) (p q : Bool), (q ^^ x.pass p) = false →
      (x.bit (true, false, false) ^^ (p ^^ q)) = false := by
    intro x
    cases x <;> decide
  exact aux _ _ _ ht

/-- An active diagram realized in `H` lifts to a diagram realized in either projected
stabilizer. -/
theorem Realized.lift (h : G.Realized H f) (ha : G.Active) (j : Bool) :
    ∃ g, G.lift.Realized (child H j) g := by
  choose pos hp using fun v i => (h.flips ha).position j (f v) i
  refine ⟨fun p => pos p.1 p.2, ?_⟩
  rintro ⟨e, i⟩
  have ht := (h e).lift (hp _ i) (hp _ _)
  rw [sec_gen, root_gen] at ht
  exact ht

/-- A loop that holds at a chosen position can replace an edge there. -/
theorem Realized.replace (h : G.Realized H f) (e : E) (u : V) {x : Letter}
    (hx : Edge H (f u) (gen x) (f u)) : (G.replace e u x).Realized H f := by
  intro i
  by_cases he : i = e
  · simpa [Diagram.replace, he] using hx
  · simpa [Diagram.replace, he] using h i

private theorem same_coset {g h : Γ} :
    (QuotientGroup.mk g⁻¹ : Γ ⧸ H) = QuotientGroup.mk h⁻¹ ↔ Edge H g 1 h := by
  simp [QuotientGroup.eq, Edge]

private lemma matched_of_separated (h : G.Realized H f)
    (hs : ∀ v w, Edge H (f v) 1 (f w) → v = w) : G.Matched := by
  classical
  have hstep (u : V) : ∃ v, ∀ w, Edge H (f u) (gen a) (f w) → v = w := by
    by_cases hq : ∃ v, Edge H (f u) (gen a) (f v)
    · obtain ⟨v, hv⟩ := hq
      refine ⟨v, fun w hw => hs _ _ ?_⟩
      simpa only [inv_mul_cancel] using hv.inv.mul hw
    · exact ⟨u, fun w hw => (hq ⟨w, hw⟩).elim⟩
  choose r hr using hstep
  refine ⟨r, fun e => ⟨fun he => hs _ _ ?_, fun he => ?_⟩⟩
  · simpa [he] using h e
  · exact ⟨hr _ _ (by simpa [he] using h e), hr _ _ (by simpa [he] using (h e).inv)⟩

/-- For a full diagram realized in `H`, there is a map on vertices giving a matched, full
diagram realized in `H` with unchanged edge indices, labels, and cost. -/
theorem Realized.normalize (h : G.Realized H f) (hf : G.Full) :
    ∃ (U : Type) (q : V → U) (g : U → Γ),
      let J : Diagram U E := ⟨q ∘ G.src, q ∘ G.dst, G.lab⟩
      J.Realized H g ∧ J.Matched ∧ J.Full ∧ J.cost = G.cost := by
  let c (v : V) := (QuotientGroup.mk (f v)⁻¹ : Γ ⧸ H)
  let U := Set.range c
  let q : V → U := Set.rangeFactorization c
  have hq : Function.Surjective q := Set.rangeFactorization_surjective
  let r : U → V := Function.surjInv hq
  have hr : ∀ u, q (r u) = u := Function.surjInv_eq hq
  let g : U → Γ := f ∘ r
  let J : Diagram U E := ⟨q ∘ G.src, q ∘ G.dst, G.lab⟩
  have same (v : V) : Edge H (g (q v)) 1 (f v) :=
    same_coset.mp (congrArg Subtype.val (hr (q v)))
  have hj : J.Realized H g := by
    intro e
    have ht := ((same (G.src e)).mul (h e)).mul (same (G.dst e)).inv
    rw [one_mul, inv_one, mul_one] at ht
    exact ht
  refine ⟨U, q, g, hj, matched_of_separated hj ?_, ?_, rfl⟩
  · intro v w he
    exact (hr v).symm.trans ((show q (r v) = q (r w) from
      Subtype.ext (same_coset.mpr he)).trans (hr w))
  · intro χ k hk
    obtain ⟨he, he'⟩ := hf χ (k ∘ q) hk
    refine ⟨he, fun u v => ?_⟩
    simpa only [Function.comp_apply, hr] using he' (r u) (r v)

end Diagram
end MathlibExt.GroupTheory.BinaryBranchShift
