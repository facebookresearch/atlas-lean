/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.Abel

namespace InformationTheory

open Matrix
universe u

/-- **Systematic encoding reduces to a parity solve on the gap coordinates.**
Over a field, consider a parity check with finite coordinate sets and block rows $(A,B,T)$
and $(C,D,E)$. Split the transmitted word into a message $s$, gap parity $p$, and remaining
parity $q$. If $T$ and $F=D-ET^{-1}B$ are nonsingular, there is exactly one completion:
$p=-F^{-1}(C-ET^{-1}A)s$ and $q=-T^{-1}(As+Bp)$. This applies in particular when $T$ is
unit lower triangular, as in approximate-triangular LDPC encoding.

Source: D. J. C. MacKay, *Information Theory, Inference, and Learning Algorithms*, Cambridge
University Press (2003). Elimination of the remaining parities, the gap solve and uniqueness
of the resulting block-code completion under the two invertibility hypotheses are proved here.
The statement and proof here are this formalization’s own. -/
public theorem triangular_gap_encoder {K S G R : Type u} [Field K] [Fintype S] [Fintype G]
    [Fintype R] [DecidableEq G] [DecidableEq R] (A : Matrix R S K) (B : Matrix R G K)
    (T : Matrix R R K) (C : Matrix G S K) (D : Matrix G G K) (E : Matrix G R K)
    (hT : IsUnit T.det) (s : S → K) :
    let F := D - E * T⁻¹ * B
    IsUnit F.det → ∀ (p : G → K) (q : R → K),
      (A *ᵥ s + B *ᵥ p + T *ᵥ q = 0 ∧ C *ᵥ s + D *ᵥ p + E *ᵥ q = 0) ↔
        (p = -(F⁻¹ *ᵥ ((C - E * T⁻¹ * A) *ᵥ s)) ∧ q = -(T⁻¹ *ᵥ (A *ᵥ s + B *ᵥ p))) := by
  intro F hF p q
  have inv {ι : Type u} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι K) (hm : IsUnit M.det)
      (x y : ι → K) : x + M *ᵥ y = 0 ↔ y = -(M⁻¹ *ᵥ x) := by
    constructor
    · intro e; have z := congrArg (fun v => M⁻¹ *ᵥ v) e
      simp only [mulVec_add,mulVec_mulVec,nonsing_inv_mul _ hm,one_mulVec,mulVec_zero] at z
      exact eq_neg_of_add_eq_zero_right z
    · intro e; rw [e,mulVec_neg,mulVec_mulVec,mul_nonsing_inv _ hm,one_mulVec,add_neg_cancel]
  have elim (e : q = -(T⁻¹ *ᵥ (A *ᵥ s + B *ᵥ p))) : C *ᵥ s + D *ᵥ p + E *ᵥ q =
      (C-E*T⁻¹*A) *ᵥ s + F *ᵥ p := by
    rw [e]; dsimp only [F]; simp only [sub_mulVec,mulVec_neg,mulVec_add,← mulVec_mulVec]; abel
  constructor
  · rintro ⟨h₁,h₂⟩; have e := (inv T hT _ _).mp h₁
    exact ⟨(inv F hF _ _).mp ((elim e).symm.trans h₂),e⟩
  · rintro ⟨h₁,h₂⟩; exact ⟨(inv T hT _ _).mpr h₂,(elim h₂).trans ((inv F hF _ _).mpr h₁)⟩

end InformationTheory
