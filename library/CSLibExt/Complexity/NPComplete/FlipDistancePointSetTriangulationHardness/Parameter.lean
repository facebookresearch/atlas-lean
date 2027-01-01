/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.FlipDistancePointSetTriangulationHardness.MarkTest
import Mathlib.Tactic.FinCases

/-!
# Selecting the first clean coefficient triple

The three nested indices can be read from one ordinal by quotient and remainder.
Characterize the least passing ordinal by testing every smaller ordinal. This yields
a total polynomial-time selector, since the grid argument guarantees success.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.FlipDistancePointSetTriangulation.Hardness.Code

variable {X : Type} {c : X → Word} {n : X → ℕ}

private theorem first (hn : Counts c n) (p : ∀ x, Fin (n x) → Prop)
    (hp : Checks (push c n) (fun u => p u.1 u.2)) (h : ∀ x, ∃ i, p x i) :
    ∃ i : ∀ x, Fin (n x), Counts c (fun x => (i x).val) ∧ ∀ x, p x (i x) := by
  classical
  let s (x) := Finset.univ.filter (p x)
  have hs (x) : (s x).Nonempty := by simpa [s,Finset.Nonempty] using h x
  let i (x) := (s x).min' (hs x)
  have pi (x) : p x (i x) := (Finset.mem_filter.mp ((s x).min'_mem _)).2
  have least (x) (j : Fin (n x)) (hj : p x j) : i x ≤ j :=
    (s x).min'_le j (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hj⟩)
  refine ⟨i,recover hn i ?_,pi⟩
  let m (u : Σ x, Fin (n x)) := n u.1
  have hq : Checks (push c n) (fun u => ∀ j : Fin (m u), p u.1 j → u.2 ≤ j) := by
    apply allFin (hn.up n)
    have e := (index (push c n) m).unary.pack ((outer c n).up m)
    have k := hp.pull (u := fun v : Σ u, Fin (m u) => ⟨v.1.1,v.2⟩) e
    exact k.imp (((index c n).up m).le (index _ _))
  apply (hp.both hq).congr
  rintro ⟨x,j⟩
  exact ⟨fun w => le_antisymm (w.2 _ (pi x)) (least x _ w.1),
    fun e => by change j = i x at e; subst j; exact ⟨pi x,least x⟩⟩

private def cube (n : ℕ) := radius n * (radius n * radius n)

private def grid (n : ℕ) : Coeff n ≃ Fin (cube n) :=
  (Fin.consEquiv (fun _ : Fin 3 => Fin (radius n))).symm.trans
    ((Equiv.prodCongr (Equiv.refl _) ((finTwoArrowEquiv _).trans finProdFinEquiv)).trans
      finProdFinEquiv)

private theorem unpack (hn : Counts c n) {i : ∀ x, Fin (cube (n x))}
    (hi : Counts c (fun x => (i x).val)) :
    Params (n := n) c (fun x => (grid _).symm (i x)) := by
  have r := hn.radius
  have z := hi.mod (r.mul r)
  intro j
  fin_cases j
  · exact hi.div (r.mul r)
  · exact z.div r
  · exact z.mod r

/-- Given the source size as a count, all three coefficients of some clean configuration
are computable as counts. The construction takes the first successful ordinal in `grid`. -/
theorem parameters (hn : Counts c n) :
    ∃ t : ∀ x, Coeff (n x), Params c t ∧ ∀ x, Clean (t x) := by
  let m := cube ∘ n
  have h : Counts c m := hn.radius.mul (hn.radius.mul hn.radius)
  have k := unpack (i := fun u => u.2) (hn.up m) (index c m)
  obtain ⟨i,hi,ht⟩ := first h (fun x j => Clean ((grid (n x)).symm j)) (k.clean (hn.up m))
    (fun x => (grid (n x)).symm.surjective.exists.mp (clean_exists _))
  exact ⟨_,unpack (i := i) hn hi,ht⟩

end MetaMathlibExt.Complexity.NPComplete.FlipDistancePointSetTriangulation.Hardness.Code
