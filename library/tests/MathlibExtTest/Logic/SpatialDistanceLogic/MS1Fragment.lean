/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Logic.SpatialDistanceLogic.MS1Fragment
import Mathlib.Data.NNRat.Lemmas
import Mathlib.Tactic.NormNum

/-!
# MS₁ fragment checks

1. In every model, the denotation of $\exists^{\le b}_{> 0} s$ is the set of points $x$ for which
   some point $y$ in the denotation of $s$ has $0 < d(x, y) \le b$.
2. The term $\exists^{\le 2}_{> 0} \neg p$ and the formula $p \sqsubseteq \exists^{\le 1}_{> 0} q$
   belong to the fragment.
3. A nominal is not a term of the fragment, nor is the term $\exists^{< 1} p$, whose distance
   operator is not one of the fragment's.
-/

open SpatialDistanceLogic

namespace MathlibExtTest.Logic.SpatialDistanceLogic.MS1Fragment

variable {V N X : Type}

-- 1. The denotation of the operator `∃^{≤b}_{>0}`.
example (M : Model V N X) (b : ℚ≥0) (hb : 0 < b) (s : Term V N) (x : X) :
    x ∈ (s.somewhereWithin b hb).denote M ↔
      ∃ y ∈ s.denote M, (0 : ℝ) < M.space.dist x y ∧
        (M.space.dist x y : ℝ) ≤ ((b : ℚ) : ℝ) := by
  have hb' : (0 : ℝ) < ((b : ℚ) : ℝ) := by exact_mod_cast hb
  simp only [Term.somewhereWithin, Term.union, Term.denote, Set.mem_compl_iff, Set.mem_inter_iff,
    Set.mem_ofPred_eq, DistanceTest.Holds, NNRat.cast_zero, Rat.cast_zero, not_and, not_not]
  constructor
  · intro h
    by_cases h₁ : ∃ y ∈ s.denote M, (0 : ℝ) < M.space.dist x y ∧
        (M.space.dist x y : ℝ) < ((b : ℚ) : ℝ)
    · obtain ⟨y, hy, h0, hlt⟩ := h₁
      exact ⟨y, hy, h0, hlt.le⟩
    · obtain ⟨y, hy, heq⟩ := h h₁
      exact ⟨y, hy, heq ▸ hb', heq.le⟩
  · rintro ⟨y, hy, h0, hle⟩ h₁
    rcases hle.lt_or_eq with hlt | heq
    · exact absurd ⟨y, hy, h0, hlt⟩ h₁
    · exact ⟨y, hy, heq⟩

-- 2. Members of the fragment.
example (p : V) : (Term.somewhereWithin (N := N) 2 (by norm_num) (.compl (.var p))).IsMS₁Nat :=
  .somewhereWithin 2 (by norm_num) (.compl (.var p))

example (p q : V) :
    (Formula.subset (Term.var (N := N) p)
      (Term.somewhereWithin 1 (by norm_num) (.var q))).IsMS₁Nat :=
  .subset (.var p) (.somewhereWithin 1 le_rfl (.var q))

-- 3. Non-members of the fragment.
example (i : N) : ¬ (Term.nominal (V := V) i).IsMS₁Nat := by
  rintro ⟨⟩

example (p : V) : ¬ (Term.somewhere (N := N) (.less 1) (.var p)).IsMS₁Nat := by
  rintro ⟨⟩

end MathlibExtTest.Logic.SpatialDistanceLogic.MS1Fragment
