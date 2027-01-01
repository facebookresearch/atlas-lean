/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.Homology.HomotopyCategory.Acyclic

/-!
# Acyclicity of a triangular direct sum

In an abelian category with enough injectives, take an unbounded cochain complex
whose terms are direct sums indexed by the natural numbers. Suppose its differential
preserves the filtration by initial segments and induces acyclic complexes on its
successive quotients. A cocycle with values in an injective object can be integrated
one summand at a time, using the coproduct to assemble the resulting primitives.
-/

@[expose] public noncomputable section

namespace CategoryTheory

open Limits Preadditive

variable {C : Type*} [Category* C] [Abelian C]

/-- In an abelian category with enough injectives, a short complex is exact if all
maps from its middle object to injectives annihilating the first arrow factor
through the second. This tests `ShortComplex.exact_iff_mono_fromOpcycles` on
`Injective.ι` of the opcycles. -/
lemma ShortComplex.exact_of_descToInjective [EnoughInjectives C] (S : ShortComplex C)
    (h : ∀ (J : C) [Injective J] (f : S.X₂ ⟶ J), S.f ≫ f = 0 →
      ∃ g : S.X₃ ⟶ J, S.g ≫ g = f) : S.Exact := by
  obtain ⟨g, hg⟩ := h _ (S.pOpcycles ≫ Injective.ι _) (by simp)
  rw [S.exact_iff_mono_fromOpcycles]
  have he : S.fromOpcycles ≫ g = Injective.ι S.opcycles := by
    rw [← cancel_epi S.pOpcycles, S.p_fromOpcycles_assoc, hg]
  exact mono_of_mono_fac he

namespace TriangularSum

variable (K : CochainComplex C ℤ) (P : ℕ → CochainComplex C ℤ)
  (j : ∀ n i, (P n).X i ⟶ K.X i)

/-- On maps vanishing on the earlier summands, precomposition by the differential
from summand `n` sees just the differential of `P n`. -/
def IsTriangular : Prop :=
  ∀ n i (A : C) (f : K.X (i + 1) ⟶ A), (∀ m, m < n → j m (i + 1) ≫ f = 0) →
    j n i ≫ K.d i (i + 1) ≫ f = (P n).d i (i + 1) ≫ j n (i + 1) ≫ f

variable (sum : ∀ i, IsColimit (Cofan.mk (K.X i) (fun n => j n i) :
      Cofan (fun n => (P n).X i)))
  (tri : IsTriangular K P j) (ac : ∀ n, (P n).Acyclic)
  (i : ℤ) {J : C} [Injective J] (z : K.X (i + 1) ⟶ J) (hz : K.d i (i + 1) ≫ z = 0)

private def Partial (n : ℕ) (w : K.X (i + 1 + 1) ⟶ J) : Prop :=
  ∀ m, m < n → j m (i + 1) ≫ (z - K.d (i + 1) (i + 1 + 1) ≫ w) = 0

include sum tri ac hz in
private lemma advance (n : ℕ) (w : K.X (i + 1 + 1) ⟶ J) (hw : Partial K P j i z n w) :
    ∃ u : K.X (i + 1 + 1) ⟶ J, Partial K P j i z (n + 1) u ∧
      ∀ m, m < n → j m (i + 1 + 1) ≫ u = j m (i + 1 + 1) ≫ w := by
  let r := z - K.d (i + 1) (i + 1 + 1) ≫ w
  have hr : (P n).d i (i + 1) ≫ j n (i + 1) ≫ r = 0 := by
    rw [← tri n i _ r hw]
    simp [r, comp_sub, hz]
  have he := ((P n).exactAt_iff' i (i + 1) (i + 1 + 1) (by simp) (by simp)).mp
    (ac n (i + 1))
  let b : (P n).X (i + 1 + 1) ⟶ J := he.descToInjective (j n (i + 1) ≫ r) hr
  let v : K.X (i + 1 + 1) ⟶ J := Cofan.IsColimit.desc (sum (i + 1 + 1))
    (Pi.single (M := fun m => (P m).X (i + 1 + 1) ⟶ J) n b)
  have hv (m : ℕ) (hm : m < n) : j m (i + 1 + 1) ≫ v = 0 := by
    exact (Cofan.IsColimit.fac (sum (i + 1 + 1)) _ m).trans (Pi.single_eq_of_ne hm.ne _)
  have hn : j n (i + 1 + 1) ≫ v = b :=
    (Cofan.IsColimit.fac (sum (i + 1 + 1)) _ n).trans (Pi.single_eq_same _ _)
  refine ⟨w + v, ?_, fun m hm => by rw [comp_add, hv m hm, add_zero]⟩
  intro m hm
  rw [comp_add, ← sub_sub, comp_sub, tri m _ _ v (fun a ha => hv a (by omega))]
  rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hm) with rfl | lt
  · rw [hn, show (P _).d _ _ ≫ b = _ from he.comp_descToInjective _ hr, sub_self]
  · rw [hw m lt, hv m lt, comp_zero, sub_zero]

include sum tri ac hz in
private lemma integrate :
    ∃ w : K.X (i + 1 + 1) ⟶ J, K.d (i + 1) (i + 1 + 1) ≫ w = z := by
  let W (n : ℕ) := { w // Partial K P j i z n w }
  let next (n : ℕ) (w : W n) : W (n + 1) :=
    ⟨_, (advance K P j sum tri ac i z hz n w.val w.property).choose_spec.1⟩
  let w : ∀ n, W n := Nat.rec (motive := W) ⟨0, fun _ h => (Nat.not_lt_zero _ h).elim⟩ next
  let u : K.X (i + 1 + 1) ⟶ J := Cofan.IsColimit.desc (sum (i + 1 + 1))
    (fun m => j m (i + 1 + 1) ≫ (w (m + 1)).val)
  have agree (m n : ℕ) (h : m < n) :
      j m (i + 1 + 1) ≫ u = j m (i + 1 + 1) ≫ (w n).val := by
    induction n, h using Nat.le_induction with
    | base => exact Cofan.IsColimit.fac (sum (i + 1 + 1)) _ m
    | succ n hn ih =>
      exact ih.trans ((advance K P j sum tri ac i z hz n (w n).val
        (w n).property).choose_spec.2 m hn).symm
  refine ⟨u, ?_⟩
  apply Cofan.IsColimit.hom_ext (sum (i + 1))
  intro n
  have hv (m : ℕ) (hm : m < n + 1) :
      j m (i + 1 + 1) ≫ (u - (w (n + 1)).val) = 0 := by
    rw [comp_sub, agree m _ hm, sub_self]
  have ha := tri n (i + 1) _ _ (fun m hm => hv m (by omega))
  rw [hv n (by omega), comp_zero, comp_sub, comp_sub, sub_eq_zero] at ha
  have hb := (w (n + 1)).property n (by omega)
  rw [comp_sub, sub_eq_zero] at hb
  exact ha.trans hb.symm

include sum tri ac in
/-- In an abelian category with enough injectives, an integer cochain complex
whose terms are coproducts of the terms of `P n` is acyclic if its differential
is triangular with these diagonal complexes and each `P n` is acyclic. -/
theorem acyclic [EnoughInjectives C] : K.Acyclic := by
  intro t
  obtain ⟨k, rfl⟩ : ∃ k : ℤ, k + 1 = t := ⟨t - 1, by simp⟩
  rw [K.exactAt_iff' k (k + 1) (k + 1 + 1) (by simp) (by simp)]
  apply ShortComplex.exact_of_descToInjective
  intro A hA f hf
  exact integrate K P j sum tri ac k f hf

end TriangularSum

end CategoryTheory
