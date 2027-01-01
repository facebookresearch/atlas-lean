/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.HeinekenSupersolubleFitting.RemakForm

/-!
# Every surjection onto the concrete quotient has one dominant direct factor
-/

@[expose] public section

namespace HeinekenWitness.Remak

open Key (PQ toPQ)
open Subgroup hiding commutator

variable {ι : Type*} [Finite ι] [DecidableEq ι]
/-- Embed a quotient factor into a single coordinate of the direct power. -/
abbrev embed (i : ι) : PQ →* (ι → PQ) := MonoidHom.mulSingle (fun _ : ι => PQ) i
/-- Restrict a homomorphism out of the direct power to its `i`th coordinate subgroup. -/
abbrev part (f : (ι → PQ) →* PQ) (i : ι) : PQ →* PQ := f.comp (embed i)

private def pair (u : PQ) : PQ →* Multiplicative F where
  toFun v := Multiplicative.ofAdd (det u v)
  map_one' := by change b₀ u * (ab 1).toAdd.2 - t₀ u * (ab 1).toAdd.1 = 0; rw [map_one]; simp
  map_mul' v w := by
    change det u (v * w) = det u v + det u w
    simp only [det, b₀, t₀, map_mul]; change _ * (_ + _) - _ * (_ + _) = _; ring

private lemma swap_zero {u v : PQ} (h : det u v = 0) : det v u = 0 := by
    unfold det at *; linear_combination -h

private theorem all_singles (f : (ι → PQ) →* PQ) (u : PQ) (h : ∀ i v, det u (part f i v) = 0) :
    ∀ x, det u (f x) = 0 := by
  have he : (pair u).comp f = 1 := MonoidHom.pi_ext (fun i v => h i v)
  exact fun x => congrArg Multiplicative.toAdd (DFunLike.congr_fun he x)

/-- Every surjection from a finite direct power of `PQ` to `PQ` is surjective on some coordinate
subgroup. -/
theorem dominant (f : (ι → PQ) →* PQ) (hf : Function.Surjective f) :
    ∃ i, Function.Surjective (part f i) := by
  by_contra! hn
  have h (i j : ι) (u v : PQ) : det (part f i u) (part f j v) = 0 := by
    by_cases hij : i = j
    · subst j; by_contra hδ
      exact hn i (MonoidHom.range_eq_top.mp (generate_of_det _ ⟨u, rfl⟩ ⟨v, rfl⟩ hδ))
    · apply det_comm
      change Commute (f (Pi.mulSingle i u)) (f (Pi.mulSingle j v))
      exact (Pi.mulSingle_commute hij u v).map f
  have h₂ (i : ι) (u : PQ) (x : ι → PQ) := all_singles f _ (h i · u ·) x
  have h₃ (x y : ι → PQ) := all_singles f (f x) (fun i u => swap_zero (h₂ i u x)) y
  obtain ⟨x, hx⟩ := hf (toPQ b)
  obtain ⟨y, hy⟩ := hf (toPQ c)
  have he := h₃ x y
  rw [hx, hy] at he
  exact (by decide : (2 : F) ≠ 0) he

omit [Finite ι] in
/-- If one coordinate restriction surjects onto `PQ`, every other coordinate has central image. -/
theorem off_central (f : (ι → PQ) →* PQ) {i j : ι} (h :
    Function.Surjective (part f i)) (hij : i ≠ j) :
    (part f j).range ≤ center PQ := by
  rintro _ ⟨v, rfl⟩
  refine mem_center_iff.mpr (fun y => ?_)
  obtain ⟨u, rfl⟩ := h y
  exact ((Pi.mulSingle_commute hij u v).map f).eq

/-- The central quotient `PQ` is still nonabelian. -/
theorem not_all_central : ¬ (⊤ : Subgroup PQ) ≤ center PQ := by
  intro h
  have he := det_comm ((mem_center_iff.mp (h (mem_top (toPQ c)))
    (toPQ b)) : Commute _ _)
  exact (by decide : (2 : F) ≠ 0) he

end HeinekenWitness.Remak
