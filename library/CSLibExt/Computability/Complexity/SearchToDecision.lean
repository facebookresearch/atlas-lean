/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Computability.Complexity.SearchProblems
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import CSLibExt.Computability.Complexity.BoolClosure

@[expose] public section

namespace Cslib.Complexity

open Cslib.SearchProblemsWanted MetaMathlibExt.BitstringEncoding MetaMathlibExt.ComplexityTheory
open PolynomialEncoding.StreamScan MetaMathlibExt.Complexity.KeyTheorems.PHCollapse

-- In the search solver's encoding, dropping the first bit extracts the solution;
-- absence of a solution maps to the empty word.
private theorem polyDefaultWitness : IsPolyTime (fun o : Option (List Bool) => o.getD []) := by
  let step (seen b : Bool) : Bool × List Bool := (true, if seen then [b] else [])
  have keep (bits : List Bool) : scan step (fun _ => []) true bits = bits := by
    induction bits with
    | nil => rfl
    | cons b bs ih => simpa [scan, step] using congrArg (b :: ·) ih
  apply polyEncoded (polyScan step (fun _ => []) false)
  intro o
  cases o with
  | none => rfl
  | some w => exact keep (bitEncode w)

/-- **Finding certificates under the assumption that P equals NP.** Fix a polynomial $p$ and
a polynomial-time verifier for a binary language $L$: an input $x$ belongs to $L$ exactly when
it has an accepting certificate of length $p(|x|)$. If $\mathsf P=\mathsf{NP}$, some total
polynomial-time function returns such a certificate on every yes input. Its output on a no
input is unrestricted.

Source: S. Arora and B. Barak, [*Computational Complexity: A Modern
Approach*](https://theory.cs.princeton.edu/complexity/book.pdf), web draft of 8 January 2007,
§2.5, Theorem 2.19, pp. 55–56 (exact-length certificates). -/
theorem exists_certificate_finder_of_p_eq_np (h : P = NP) (L : DecisionProblem)
    (p : Polynomial ℕ) (V : List Bool × List Bool → Bool) (hV : IsPolyTime V)
    (hL : ∀ x, L x = true ↔ ∃ w : List Bool, w.length = p.eval x.length ∧ V (x, w) = true) :
    ∃ B : List Bool → List Bool, IsPolyTime B ∧ ∀ x, L x = true →
      (B x).length = p.eval x.length ∧ V (x, B x) = true := by
  let R : SearchRel := fun x w =>
    (decide (w.length ≤ p.eval x.length) && decide (p.eval x.length ≤ w.length)) && V (x, w)
  have spec (x w : List Bool) : R x w = true ↔ w.length = p.eval x.length ∧ V (x, w) = true := by
    simp only [R, Bool.and_eq_true, decide_eq_true_eq]
    rw [← le_antisymm_iff]
  have hR : R ∈ FNP := by
    refine ⟨⟨p, fun x w hw => ((spec x w).mp hw).1.le⟩, ?_⟩
    have size := (polySize p).map_fst
    have hle : IsPolyTime
        (fun t : List Bool × List Bool => decide (t.2.length ≤ p.eval t.1.length)) := by
      simpa [Function.comp_def] using size.comp polyLengthLe
    have hge : IsPolyTime
        (fun t : List Bool × List Bool => decide (p.eval t.1.length ≤ t.2.length)) := by
      simpa [Function.comp_def] using (size.comp isPolyTime_swap).comp polyLengthLe
    exact polyCombinePair (polyCombinePair hle hge) hV
  obtain ⟨_, solve, hsolve, hcorrect⟩ : R ∈ FP := fp_eq_fnp_iff_p_eq_np.mpr h ▸ hR
  refine ⟨fun x => (solve x).getD [], hsolve.comp polyDefaultWitness, fun x hx => ?_⟩
  obtain ⟨w, hw⟩ := (hL x).mp hx
  have hs := hcorrect x
  cases he : solve x with
  | some y =>
    rw [he] at hs
    simpa [he] using (spec x y).mp hs
  | none => rw [he] at hs; exact Bool.noConfusion ((hs w).symm.trans ((spec x w).mpr hw))

end Cslib.Complexity
