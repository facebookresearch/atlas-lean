/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Homology.ShortComplex.Ab
public import Mathlib.Algebra.Group.Subgroup.Lattice
public import Mathlib.GroupTheory.QuotientGroup.Defs
public meta import Lean.Elab.Tactic.Omega

/-!
# Exactness by successive corrections in a complete filtration

Let the primitive group and the cycle group have decreasing integer-indexed filtrations.
Suppose each cycle in filtration degree s differs from the differential of an element
in degree s - 1 by a cycle in degree s + 1. Completeness of the primitive group and
separatedness of the cycle group then give a primitive in degree s - 1. Exhaustiveness
of the cycle filtration yields exactness.
-/

@[expose] public section

set_option autoImplicit false

universe u v w

namespace AddSubgroup

variable {X : Type u} [AddCommGroup X]

/-- The transition between consecutive quotients of the nonnegative filtration tail. -/
def quotientFiltrationStep (F : ℤ → AddSubgroup X) (hF : Antitone F) (n : ℕ) :
    (X ⧸ F ((n + 1 : ℕ) : ℤ)) →+ X ⧸ F (n : ℤ) :=
  QuotientAddGroup.map (F ((n + 1 : ℕ) : ℤ)) (F (n : ℤ)) (AddMonoidHom.id X) (by
    intro x hx
    change x ∈ F (n : ℤ)
    exact hF (by omega) hx)

/-- The canonical map from X to the inverse limit of the filtration quotients along the
cofinal nonnegative tail is surjective. A compatible family is specified by its adjacent
transition equations. -/
def IsCompleteFiltration (F : ℤ → AddSubgroup X) (hF : Antitone F) : Prop :=
  ∀ q : (n : ℕ) → X ⧸ F (n : ℤ),
    (∀ n : ℕ, quotientFiltrationStep F hF n (q (n + 1)) = q n) →
    ∃ x : X, ∀ n : ℕ, (x : X ⧸ F (n : ℤ)) = q n

/-- Successive representatives whose differences lie in the corresponding filtration
steps give a compatible family of cosets with a limit representative. -/
theorem IsCompleteFiltration.exists_limit_of_adjacent_sub_mem
    {F : ℤ → AddSubgroup X} {hF : Antitone F} (hcomplete : IsCompleteFiltration F hF)
    (v : ℕ → X) (hv : ∀ n : ℕ, v (n + 1) - v n ∈ F (n : ℤ)) :
    ∃ x : X, ∀ n : ℕ, x - v n ∈ F (n : ℤ) := by
  let q : (n : ℕ) → X ⧸ F (n : ℤ) := fun n => (v n : X ⧸ F (n : ℤ))
  have hq (n : ℕ) : quotientFiltrationStep F hF n (q (n + 1)) = q n := by
    change (v (n + 1) : X ⧸ F (n : ℤ)) = (v n : X ⧸ F (n : ℤ))
    exact QuotientAddGroup.eq_iff_sub_mem.mpr (hv n)
  obtain ⟨x, hx⟩ := hcomplete q hq
  refine ⟨x, fun n => ?_⟩
  exact QuotientAddGroup.eq_iff_sub_mem.mp (hx n)

private theorem le_intCast_toNat (k : ℤ) : k ≤ (k.toNat : ℤ) := by
  by_cases hk : 0 ≤ k
  · exact le_of_eq (Int.toNat_of_nonneg hk).symm
  · have hk' : k ≤ 0 := le_of_lt (lt_of_not_ge hk)
    simpa only [Int.toNat_of_nonpos hk', Nat.cast_zero] using hk'

/-- Successive filtered corrections solve the exact lifting problem. Completeness is used
for the primitive group X and separatedness for the group Y containing the cycle. -/
theorem exists_preimage_mem_of_complete_filtered_corrections
    {Y : Type v} [AddCommGroup Y] {Z : Type w} [AddCommGroup Z]
    (F : ℤ → AddSubgroup X) (G : ℤ → AddSubgroup Y)
    (hF : Antitone F) (hG : Antitone G)
    (d : X →+ Y) (e : Y →+ Z) (he : ∀ x : X, e (d x) = 0)
    (hd : ∀ (s : ℤ) {x : X}, x ∈ F s → d x ∈ G s)
    (hcomplete : IsCompleteFiltration F hF)
    (hseparated : (⨅ k : ℤ, G k) = ⊥)
    (hcorrect : ∀ (k : ℤ) (y : Y), y ∈ G k → e y = 0 →
      ∃ x ∈ F (k - 1), y - d x ∈ G (k + 1))
    (s : ℤ) (z : Y) (hz : z ∈ G s) (hcycle : e z = 0) :
    ∃ x ∈ F (s - 1), d x = z := by
  let Approx (n : ℕ) := { x : X // x ∈ F (s - 1) ∧ z - d x ∈ G (s + (n : ℤ)) }
  have next_exists (n : ℕ) (a : Approx n) :
      ∃ x ∈ F (s + (n : ℤ) - 1), (z - d a.val) - d x ∈ G (s + (n : ℤ) + 1) :=
    hcorrect (s + (n : ℤ)) (z - d a.val) a.property.2 (by
      simp only [map_sub, hcycle, he, sub_zero])
  let correction (n : ℕ) (a : Approx n) : X := Classical.choose (next_exists n a)
  have correction_spec (n : ℕ) (a : Approx n) :
      correction n a ∈ F (s + (n : ℤ) - 1) ∧
        (z - d a.val) - d (correction n a) ∈ G (s + (n : ℤ) + 1) :=
    Classical.choose_spec (next_exists n a)
  let step (n : ℕ) (a : Approx n) : Approx (n + 1) :=
    ⟨a.val + correction n a, (F (s - 1)).add_mem a.property.1
      (hF (by omega) (correction_spec n a).1), by
        rw [map_add, ← sub_sub]
        simpa only [Nat.cast_succ, add_assoc] using (correction_spec n a).2⟩
  let approx : (n : ℕ) → Approx n :=
    Nat.rec (motive := Approx)
      ⟨0, (F (s - 1)).zero_mem, by
        simpa only [map_zero, sub_zero, Nat.cast_zero, add_zero] using hz⟩ step
  have hpartial (n : ℕ) :
      (approx (n + 1)).val - (approx n).val ∈ F (s + (n : ℤ) - 1) := by
    change (approx n).val + correction n (approx n) - (approx n).val ∈ _
    simpa only [add_sub_cancel_left] using (correction_spec n (approx n)).1
  let N : ℕ := (1 - s).toNat
  have hN : 1 ≤ s + (N : ℤ) := by
    have h : 1 - s ≤ (N : ℤ) := le_intCast_toNat (1 - s)
    omega
  let v (n : ℕ) : X := (approx (N + n)).val
  have hv (n : ℕ) : v (n + 1) - v n ∈ F (n : ℤ) := by
    have hdeg : (n : ℤ) ≤ s + ((N + n : ℕ) : ℤ) - 1 := by
      rw [Nat.cast_add]
      omega
    have h := hF hdeg (hpartial (N + n))
    have hassoc : (approx (N + n + 1)).val = (approx (N + (n + 1))).val :=
      congrArg (fun j : ℕ => (approx j).val) (Nat.add_assoc N n 1)
    change (approx (N + (n + 1))).val - (approx (N + n)).val ∈ F (n : ℤ)
    rw [← hassoc]
    exact h
  obtain ⟨x, hx⟩ := IsCompleteFiltration.exists_limit_of_adjacent_sub_mem hcomplete v hv
  have hres (n : ℕ) : z - d x ∈ G (n : ℤ) := by
    have hdeg : (n : ℤ) ≤ s + ((N + n : ℕ) : ℤ) := by
      rw [Nat.cast_add]
      omega
    have hc : z - d (v n) ∈ G (n : ℤ) := hG hdeg (approx (N + n)).property.2
    have hdiff : d x - d (v n) ∈ G (n : ℤ) := by
      simpa only [map_sub] using hd (n : ℤ) (hx n)
    simpa only [sub_sub_sub_cancel_right] using (G (n : ℤ)).sub_mem hc hdiff
  have hall : z - d x ∈ ⨅ k : ℤ, G k :=
    AddSubgroup.mem_iInf.2 fun k => hG (le_intCast_toNat k) (hres k.toNat)
  rw [hseparated, AddSubgroup.mem_bot] at hall
  let n : ℕ := (s - 1).toNat
  have hxv : x - v n ∈ F (s - 1) := hF (le_intCast_toNat (s - 1)) (hx n)
  have hvn : v n ∈ F (s - 1) := (approx (N + n)).property.1
  have hxF : x ∈ F (s - 1) := by
    simpa only [sub_add_cancel] using (F (s - 1)).add_mem hxv hvn
  exact ⟨x, hxF, (sub_eq_zero.mp hall).symm⟩

end AddSubgroup

namespace CategoryTheory.ShortComplex

/-- An exhaustive, separated, complete decreasing filtration gives exactness of a short
complex of abelian groups when each filtered cycle can be corrected one step further. -/
theorem ab_exact_of_complete_filtered_corrections (S : ShortComplex AddCommGrpCat.{u})
    (F : ℤ → AddSubgroup S.X₁) (G : ℤ → AddSubgroup S.X₂)
    (hF : Antitone F) (hG : Antitone G)
    (hd : ∀ (s : ℤ) {x : S.X₁}, x ∈ F s → S.f.hom x ∈ G s)
    (hcomplete : AddSubgroup.IsCompleteFiltration F hF)
    (hseparated : (⨅ k : ℤ, G k) = ⊥)
    (hexhaustive : ∀ z : S.X₂, ∃ s : ℤ, z ∈ G s)
    (hcorrect : ∀ (s : ℤ) (z : S.X₂), z ∈ G s → S.g.hom z = 0 →
      ∃ x ∈ F (s - 1), z - S.f.hom x ∈ G (s + 1)) :
    S.Exact := by
  apply S.ab_exact_iff.2
  intro z hz
  obtain ⟨s, hs⟩ := hexhaustive z
  have hzero (x : S.X₁) : S.g.hom (S.f.hom x) = 0 :=
    ConcreteCategory.congr_hom S.zero x
  obtain ⟨x, _, hx⟩ :=
    AddSubgroup.exists_preimage_mem_of_complete_filtered_corrections
      F G hF hG S.f.hom S.g.hom hzero hd hcomplete hseparated hcorrect s z hs hz
  exact ⟨x, hx⟩

end CategoryTheory.ShortComplex
