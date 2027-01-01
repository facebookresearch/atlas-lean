/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Convex.LinearProgrammingFiniteIndices
public import Mathlib.Order.Filter.Extr

/-!
# Duality for linear programs with mixed signs and constraint senses

Equality rows have unrestricted dual multipliers; unrestricted primal variables give dual
column equalities. The remaining rows are upper bounds and the remaining variables nonnegative.
-/

@[expose] public section

namespace MathlibExt.Analysis.Convex.LPDuality

open Matrix Finset

variable {R C : Type*} [Fintype R] [Fintype C]

/-- **Mixed primal feasible region.** A vector $x$ has nonnegative entries on $J$ and is free
elsewhere. The rows of $Ax$ satisfy upper bounds $b_i$ on $I$ and equalities off $I$.

Source: Bernhard von Stengel, [*Game Theory Basics*](http://www.maths.lse.ac.uk/Personal/stengel/8Sept2016.pdf),
lecture notes of 8 September 2016, §7.5, pp. 190–191, (7.18)–(7.19). -/
def mixedPrimal (I : Set R) (J : Set C) (A : Matrix R C ℝ) (b : R → ℝ) : Set (C → ℝ) :=
  {x | (∀ j ∈ J, 0 ≤ x j) ∧ (∀ i ∈ I, (A *ᵥ x) i ≤ b i) ∧ ∀ i ∉ I, (A *ᵥ x) i = b i}

/-- **Mixed dual feasible region.** A multiplier $y$ has nonnegative entries on $I$ and is free
elsewhere. The columns satisfy $(A^\top y)_j\ge c_j$ on $J$ and equality off $J$.

Source: Bernhard von Stengel, [*Game Theory Basics*](http://www.maths.lse.ac.uk/Personal/stengel/8Sept2016.pdf),
lecture notes of 8 September 2016, §7.5, pp. 190–191, (7.20)–(7.21). -/
def mixedDual (I : Set R) (J : Set C) (A : Matrix R C ℝ) (c : C → ℝ) : Set (R → ℝ) :=
  {y | (∀ i ∈ I, 0 ≤ y i) ∧ (∀ j ∈ J, c j ≤ (Aᵀ *ᵥ y) j) ∧ ∀ j ∉ J, c j = (Aᵀ *ᵥ y) j}

section Split

variable {T : Type*}

-- The change of variables and its feasibility and objective identities are proved here.
-- A second copy contributes a negative sign only on unrestricted coordinates; its coefficient
-- is zero elsewhere. Using the same construction on both axes makes transposition symmetric.
open Classical in
private noncomputable def signCopy (S : Set T) : T ⊕ T → ℝ := Sum.elim (fun _ => 1)
  (fun t => if t ∈ S then 0 else -1)

private def idx : T ⊕ T → T := Sum.elim id id

private noncomputable def expand (S : Set T) (v : T → ℝ) (t : T ⊕ T) : ℝ :=
  signCopy S t * v (idx t)

private noncomputable def collapse (S : Set T) (w : T ⊕ T → ℝ) (t : T) : ℝ :=
  w (.inl t) + signCopy S (.inr t) * w (.inr t)

private def parts (x : T → ℝ) : T ⊕ T → ℝ :=
  Sum.elim (fun t => max (x t) 0) (fun t => max (-x t) 0)

private lemma parts_nonneg (x : T → ℝ) (t) : 0 ≤ parts x t := by
  cases t <;> exact le_max_right _ _

private lemma collapse_parts {S : Set T} {x : T → ℝ} (hx : ∀ t ∈ S, 0 ≤ x t) :
    collapse S (parts x) = x := by
  funext t
  by_cases ht : t ∈ S
  · simp [collapse, signCopy, parts, ht, hx t ht]
  · simpa [collapse, signCopy, parts, ht, sub_eq_add_neg] using
      max_zero_sub_max_neg_zero_eq_self (x t)

private lemma collapse_nonneg_on (S : Set T) {w : T ⊕ T → ℝ} (hw : ∀ t, 0 ≤ w t) :
    ∀ t ∈ S, 0 ≤ collapse S w t := by
  intro t ht
  simpa [collapse, signCopy, ht] using hw (.inl t)

private lemma expand_le_iff (S : Set T) (u v : T → ℝ) :
    expand S u ≤ expand S v ↔ (∀ t ∈ S, u t ≤ v t) ∧ ∀ t ∉ S, u t = v t := by
  constructor
  · intro h
    have hle (t : T) : u t ≤ v t := by simpa [expand, idx, signCopy] using h (.inl t)
    refine ⟨fun t _ => hle t, fun t ht => le_antisymm (hle t) ?_⟩
    simpa [expand, idx, signCopy, ht] using h (.inr t)
  · rintro ⟨hle, he⟩ (t | t) <;> by_cases ht : t ∈ S
    · simpa [expand, idx, signCopy] using hle t ht
    · simp [expand, idx, signCopy, he t ht]
    · simp [expand, idx, signCopy, ht]
    · simp [expand, idx, signCopy, ht, he t ht]

private lemma expand_dot [Fintype T] (S : Set T) (v : T → ℝ) (w : T ⊕ T → ℝ) :
    expand S v ⬝ᵥ w = v ⬝ᵥ collapse S w := by
  simp only [dotProduct, Fintype.sum_sum_type, ← sum_add_distrib]
  apply sum_congr rfl
  intro t _
  simp [expand, collapse, idx, signCopy, mul_add, mul_comm]

private noncomputable def splitA (I : Set R) (J : Set C) (A : Matrix R C ℝ) :
    Matrix (R ⊕ R) (C ⊕ C) ℝ := of fun i => signCopy I i • expand J (A (idx i))

omit [Fintype R] [Fintype C] in
private lemma splitA_transpose (I : Set R) (J : Set C) (A : Matrix R C ℝ) :
    (splitA I J A)ᵀ = splitA J I Aᵀ := by
  ext i j
  simp [splitA, expand, mul_left_comm]

section Primal

omit [Fintype R]

private lemma splitA_mulVec (I : Set R) (J : Set C) (A : Matrix R C ℝ) (w : C ⊕ C → ℝ) :
    splitA I J A *ᵥ w = expand I (A *ᵥ collapse J w) := by
  funext i
  change (signCopy I i • expand J (A (idx i))) ⬝ᵥ w = _
  rw [smul_dotProduct, expand_dot]
  rfl

private lemma primal_encode {I : Set R} {J : Set C} {A : Matrix R C ℝ} {b : R → ℝ} {x}
    (hx : x ∈ mixedPrimal I J A b) : splitA I J A *ᵥ parts x ≤ expand I b := by
  rw [splitA_mulVec, collapse_parts hx.1, expand_le_iff]
  exact hx.2

private lemma primal_decode {I : Set R} {J : Set C} {A : Matrix R C ℝ} {b : R → ℝ} {w}
    (hw : ∀ j, 0 ≤ w j) (h : splitA I J A *ᵥ w ≤ expand I b) :
    collapse J w ∈ mixedPrimal I J A b := by
  rw [splitA_mulVec, expand_le_iff] at h
  exact ⟨collapse_nonneg_on J hw, h⟩

end Primal

omit [Fintype C]

private lemma dual_encode {I : Set R} {J : Set C} {A : Matrix R C ℝ} {c : C → ℝ} {y}
    (hy : y ∈ mixedDual I J A c) : expand J c ≤ (splitA I J A)ᵀ *ᵥ parts y := by
  rw [splitA_transpose, splitA_mulVec, collapse_parts hy.1, expand_le_iff]
  exact hy.2

private lemma dual_decode {I : Set R} {J : Set C} {A : Matrix R C ℝ} {c : C → ℝ} {v}
    (hv : ∀ i, 0 ≤ v i) (h : expand J c ≤ (splitA I J A)ᵀ *ᵥ v) :
    collapse I v ∈ mixedDual I J A c := by
  rw [splitA_transpose, splitA_mulVec, expand_le_iff] at h
  exact ⟨collapse_nonneg_on I hv, h⟩

end Split

variable {I : Set R} {J : Set C} {A : Matrix R C ℝ} {b : R → ℝ} {c : C → ℝ}

/-- **Weak LP duality in mixed form.** Let $A$ be a real matrix with finitely many rows and
columns, $b$ a real vector indexed by its rows and $c$ one indexed by its columns, and fix any
set $I$ of inequality rows and any set $J$ of nonnegative columns. For any feasible primal
vector $x$ and dual multiplier $y$, the primal maximization objective $c^\top x$ is at most the
dual minimization objective $b^\top y$.

Source: Bernhard von Stengel, [*Game Theory Basics*](http://www.maths.lse.ac.uk/Personal/stengel/8Sept2016.pdf),
lecture notes of 8 September 2016, §7.5, Theorem 7.5(a), pp. 190–191, (7.18)–(7.21). -/
theorem mixed_weak_duality {x : C → ℝ} {y : R → ℝ} (hx : x ∈ mixedPrimal I J A b)
    (hy : y ∈ mixedDual I J A c) : c ⬝ᵥ x ≤ b ⬝ᵥ y := by
  have h := weak_linear_programming_duality_of_fintype (splitA I J A) (expand I b) (expand J c)
    (parts_nonneg x) (primal_encode hx) (parts_nonneg y) (dual_encode hy)
  simpa only [expand_dot, collapse_parts hx.1, collapse_parts hy.1] using h

/-- **Strong LP duality in mixed form.** Let $A$ be a real matrix with finitely many rows and
columns, with real vectors $b$ and $c$ indexed by its rows and columns. If the mixed primal
feasible set is nonempty and the primal objective $c^\top x$ is bounded above on it, the primal
maximum and dual minimum are attained and equal: there are feasible optimizers $x,y$ with
$c^\top x=b^\top y$. Equality rows and free primal variables are allowed independently.
In particular the dual feasible set is then nonempty. The case where both mixed feasible sets are
nonempty is a special case, since by weak duality any dual feasible $y$ bounds the primal
objective by $b^\top y$.

Source: Bernhard von Stengel, [*Game Theory Basics*](http://www.maths.lse.ac.uk/Personal/stengel/8Sept2016.pdf),
lecture notes of 8 September 2016, §7.5, Theorem 7.5(b), pp. 190–191, (7.18)–(7.21), which is
the special case where both feasible sets are nonempty. -/
theorem mixed_strong_duality (hP : (mixedPrimal I J A b).Nonempty)
    (hB : BddAbove (dotProduct c '' mixedPrimal I J A b)) :
    ∃ x ∈ mixedPrimal I J A b, ∃ y ∈ mixedDual I J A c, c ⬝ᵥ x = b ⬝ᵥ y ∧
      IsMaxOn (dotProduct c) (mixedPrimal I J A b) x ∧
      IsMinOn (dotProduct b) (mixedDual I J A c) y := by
  obtain ⟨x₀, hx₀⟩ := hP
  obtain ⟨B, hBd⟩ := hB
  have hbdd (w : C ⊕ C → ℝ) (hw : ∀ j, 0 ≤ w j) (h : splitA I J A *ᵥ w ≤ expand I b) :
      expand J c ⬝ᵥ w ≤ B := by
    rw [expand_dot]
    exact hBd ⟨_, primal_decode hw h, rfl⟩
  obtain ⟨w, v, hw, hAw, hv, hAtv, he⟩ := strong_linear_programming_duality_of_fintype
    (splitA I J A) (expand I b) (expand J c) ⟨parts x₀, parts_nonneg x₀, primal_encode hx₀⟩
    ⟨_, hbdd⟩
  have hx := primal_decode hw hAw
  have hy := dual_decode hv hAtv
  rw [expand_dot, expand_dot] at he
  exact ⟨_, hx, _, hy, he,
    isMaxOn_iff.mpr (fun _ hx' => (mixed_weak_duality hx' hy).trans_eq he.symm),
    isMinOn_iff.mpr (fun _ hy' => he.symm.le.trans (mixed_weak_duality hx hy'))⟩

end MathlibExt.Analysis.Convex.LPDuality
