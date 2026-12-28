/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.DGCoherentPosetIndex.Intervals
import Mathlib.Tactic.Abel

/-!
# Retraction onto the linearized poset

In a comparable interval the empty word or the direct edge represents the generator
of degree-zero cohomology. The kernel of augmentation contracts in every interval.
-/

@[expose] public noncomputable section

namespace MathlibExt.CategoryTheory.DGCoherentPosetIndex

open DGCoherentIndexModels

variable {J k : Type*} [Field k] [PartialOrder J] {a b : J} {m : ℕ} {p : ℤ}

private theorem interior_lt (g : Generator J a b m) {x : J} (hx : x ∈ interior g) : x < b := by
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hx
  simpa only [g.last] using g.strict
    (show i.castSucc.succ < Fin.last (m + 1) from Nat.succ_lt_succ i.isLt)

private theorem parse (w : Word J a b) : (a = b ∧ encode w = []) ∨
    (a < b ∧ ∃ l, encode w = l ++ [.inr b] ∧ ∀ v ∈ l, Sum.elim id id v < b) := by
  induction w with
  | nil => exact .inl ⟨rfl, rfl⟩
  | @cons a b c m g t ih =>
    have hfree (v : J ⊕ J) (hv : v ∈ (interior g).map Sum.inl) : Sum.elim id id v < b := by
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hv
      exact interior_lt g hx
    rcases ih with ⟨rfl, ht⟩ | ⟨hlt, l, ht, hl⟩
    · exact .inr ⟨endpoints_lt g, _, by simp [encode, ht, segment], hfree⟩
    · refine .inr ⟨(endpoints_lt g).trans hlt, segment g ++ l, by simp [encode, ht], ?_⟩
      intro v hv
      rcases List.mem_append.mp hv with hv | hv
      · rcases List.mem_append.mp hv with hi | hi
        · exact (hfree v hi).trans hlt
        · obtain rfl := List.mem_singleton.mp hi
          exact hlt
      · exact hl v hv

open scoped Classical in
/-- The empty string on the diagonal, and the direct edge on a strict interval. -/
def representative (a b : J) : Strings k J := if a = b then 1 else atom [.inr b]

private def edgeOfLT (h : a < b) : Generator J a b 0 where
  vertices := Fin.cons a (fun _ ↦ b)
  strict := Fin.strictMono_iff_lt_succ.mpr fun i ↦ by
    obtain rfl := Subsingleton.elim i 0
    exact h
  first := rfl
  last := rfl

/-- A comparable pair has a canonical cycle of degree zero. -/
theorem representative_mem (h : a ≤ b) : representative (k := k) a b ∈ space k a b 0 := by
  rcases h.eq_or_lt with rfl | h
  · simpa only [representative, eq_self, ite_true] using
      (show (1 : Strings k J) ∈ space k a a 0 from monomial_mem (k := k) (.nil a) rfl)
  · simpa [representative, h.ne, segment, interior] using segment_mem (k := k) (edgeOfLT h)

omit [PartialOrder J] in
/-- The representative has augmentation one. -/
theorem augmentation_representative (a b : J) :
    augmentation (representative (k := k) a b) = 1 := by
  classical
  by_cases h : a = b <;> simp [representative, h, augmentation, atom, MonoidAlgebra.lift_single]

/-- The homotopy identity on homogeneous words, including identities and edges. -/
theorem contraction_space {x : Strings k J} (hx : x ∈ space k a b p) :
    boundary (cone b x) + cone b (boundary x) = x - augmentation x • representative a b := by
  classical
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨⟨w, rfl⟩, rfl⟩ := hx
    rcases parse w with ⟨rfl, hw⟩ | ⟨hab, l, hl, hv⟩
    · simp only [monomial, hw, atom, FreeMonoid.ofList_nil, map_one]
      simp [representative]
    · simpa only [monomial, hl, representative, ite_eq_right hab.ne] using
        contraction (k := k) b l (fun v h ↦ (hv v h).ne)
  | zero => simp
  | add x y _ _ hx hy => simp only [map_add, add_smul]; rw [add_add_add_comm, hx, hy]; abel
  | smul r x _ hx => simp only [map_smul, ← smul_add, hx, smul_sub, smul_assoc]

/-- A homogeneous cycle is a boundary exactly when its augmentation vanishes. -/
theorem augmentation_exact {x : Strings k J} (hx : x ∈ space k a b p) (hcycle : boundary x = 0) :
    augmentation x = 0 ↔ ∃ y ∈ space k a b (p - 1), boundary y = x := by
  constructor
  · intro h
    exact ⟨cone b x, cone_mem hx, by simpa [hcycle, h] using contraction_space hx⟩
  · rintro ⟨y, _, rfl⟩
    exact augmentation_boundary y

end MathlibExt.CategoryTheory.DGCoherentPosetIndex
