/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.TypeCotypeContinuumSubspacesAMR138Problem0008.HadamardMixing
import MathlibExt.Analysis.Fourier.BooleanCubeInfluence
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic

/-!
# Traces along binary branches

The incoming representation of an edge is needed on the target only if that edge is shared.
Different outgoing columns make the first unshared edge have zero trace.
-/

@[expose] public section

namespace MathlibExt.Analysis.TypeCotypeContinuumSubspacesAMR138Problem0008Wanted.SignBlocks

noncomputable section

/-- Edge choices in order of increasing level. -/
abbrev Branch := ℕ → Bool

/-- A finite set of probes on each branch at each level, together with scalar tests of their
images. The identity has trace one, the trace vanishes at disagreement, and the change through
any shared edge is bounded by a summable sequence times the operator norm. -/
structure Traces (X : Type) [NormedAddCommGroup X] [NormedSpace ℝ X] where
  Y : Branch → Submodule ℝ X
  closed : ∀ a, IsClosed (Y a : Set X)
  z : ∀ a n, Word (n + 1) → Y a
  f : ∀ (n : ℕ), Bool → Word (n + 1) → (X →L[ℝ] ℝ)
  η : ℕ → ℝ
  pos : ∀ n, 0 ≤ η n
  summable : Summable η
  identity : ∀ a n, ∑ i, f n (a n) i (z a n i) = 1
  split : ∀ (a b : Branch) (n : ℕ), a n ≠ b n → ∀ i x, x ∈ Y b → f n (a n) i x = 0
  step : ∀ (a b : Branch) (n : ℕ), a n = b n → ∀ T : Y a →L[ℝ] Y b,
    |(∑ i, f (n + 1) (a (n + 1)) i (T (z a (n + 1) i))) -
      ∑ i, f n (a n) i (T (z a n i))| ≤ η n * ‖T‖

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] {b : ℝ}

open Finset
open scoped BigOperators

private abbrev Column := Option (Bool × Bool)

private def coeff (r : Slot) : Column → ℤ
  | none => if r.1.val < 2 then 1 else -1
  | some (a, b) => (if b && (r.1.val % 2 == 1) then -1 else 1) *
      (if a && r.2 then -1 else 1)

private def H (r : Slot) (u : Column) : ℝ := coeff r u

private lemma gram (u v : Column) :
    (∑ r, H r u * H r v) = if u = v then 8 else 0 := by
  have hg : ∀ x y : Column, ∑ r, coeff r x * coeff r y = if x = y then 8 else 0 := by
    decide +kernel
  unfold H
  exact_mod_cast hg u v

private lemma unit_entry (r : Slot) (u : Column) : |H r u| = 1 := by
  have he : ∀ r u, |coeff r u| = 1 := by decide +kernel
  unfold H
  exact_mod_cast he r u

private def colVec (F : Frame X) (n : ℕ) (u : Column) (i : Word n) :=
  ∑ r : Slot, H r u • F.vec (n, r) i

private def colForm (F : Frame X) (n : ℕ) (u : Column) (i : Word n) : X →L[ℝ] ℝ :=
  ∑ r : Slot, H r u • F.coord (n, r) i

private lemma col_pair (F : Frame X) (n : ℕ) (u v : Column) (i j : Word n) :
    colForm F n u i (colVec F n v j) = if u = v ∧ i = j then 8 else 0 := by
  unfold colForm colVec
  rw [sum_apply]
  have he (r : Slot) :
      F.coord (n, r) i (∑ s : Slot, H s v • F.vec (n, s) j) =
        H r v * (if i = j then 1 else 0) := by
    rw [map_sum, sum_eq_single r]
    · rw [map_smul, smul_eq_mul, F.same]
    · intro s _ hs
      rw [map_smul, F.other _ _ (by simp [hs.symm]), smul_zero]
    · simp
  simp only [smul_apply, smul_eq_mul, he, ← mul_assoc, ← sum_mul, gram]
  split_ifs <;> simp_all

private lemma col_other (F : Frame X) {n m : ℕ} (h : n ≠ m) (u v : Column)
    (i : Word n) (j : Word m) : colForm F n u i (colVec F m v j) = 0 := by
  have he (r s : Slot) := F.other (n, r) (m, s) (by simp [h]) i j
  simp [colForm, colVec, map_sum, map_smul, he]

private def edge (F : Frame X) (n : ℕ) (a : Bool) (i : Word (n + 1)) :=
  colVec F n (some (a, i (Fin.last n))) (Fin.init i) + colVec F (n + 1) none i

private def outgoing (F : Frame X) (n : ℕ) (a : Bool) (i : Word (n + 1)) :=
  colForm F n (some (a, i (Fin.last n))) (Fin.init i)

private def incoming (F : Frame X) (n : ℕ) (i : Word (n + 1)) :=
  colForm F (n + 1) none i

private lemma out_pair (F : Frame X) (n : ℕ) (a b : Bool) (i j : Word (n + 1)) :
    outgoing F n a i (edge F n b j) = if a = b ∧ i = j then 8 else 0 := by
  have he : i (Fin.last n) = j (Fin.last n) ∧ Fin.init i = Fin.init j ↔ i = j := by
    constructor
    · rintro ⟨h, h'⟩
      calc
        i = Fin.snoc (Fin.init i) (i (Fin.last n)) := (Fin.snoc_init_self i).symm
        _ = j := by rw [h, h', Fin.snoc_init_self]
    · rintro rfl; exact ⟨rfl, rfl⟩
  rw [outgoing, edge, map_add, col_pair, col_other _ (Nat.ne_of_lt (Nat.lt_succ_self n))]
  simp only [Option.some.injEq, Prod.mk.injEq, and_assoc, he, add_zero]

private lemma out_other (F : Frame X) {n m : ℕ} (h : n ≠ m) (a b : Bool)
    (i : Word (n + 1)) (j : Word (m + 1)) : outgoing F n a i (edge F m b j) = 0 := by
  rw [outgoing, edge, map_add, col_other _ h, zero_add]
  by_cases he : n = m + 1
  · subst n; simp [col_pair]
  · exact col_other _ he _ _ _ _

private lemma in_pair (F : Frame X) (n : ℕ) (b : Bool) (i j : Word (n + 1)) :
    incoming F n i (edge F n b j) = if i = j then 8 else 0 := by
  simp [incoming, edge, col_other F (Nat.succ_ne_self n), col_pair]

private lemma in_other (F : Frame X) {n m : ℕ} (h : n ≠ m) (b : Bool)
    (i : Word (n + 1)) (j : Word (m + 1)) : incoming F n i (edge F m b j) = 0 := by
  rw [incoming, edge, map_add, col_other _ (show n + 1 ≠ m + 1 by omega), add_zero]
  by_cases he : n + 1 = m
  · subst m; simp [col_pair]
  · exact col_other _ he _ _ _ _

private def space (F : Frame X) (a : Branch) :=
  (Submodule.span ℝ {x | ∃ n i, x = edge F n (a n) i}).topologicalClosure

private def probe (F : Frame X) (a : Branch) (n : ℕ) (i : Word (n + 1)) : space F a :=
  ⟨edge F n (a n) i, Submodule.le_topologicalClosure _
    (Submodule.subset_span ⟨n, i, rfl⟩)⟩

private lemma kill (F : Frame X) (a : Branch) (g : X →L[ℝ] ℝ)
    (hg : ∀ n i, g (edge F n (a n) i) = 0) (x : X) (hx : x ∈ space F a) : g x = 0 := by
  have h : space F a ≤ LinearMap.ker g.toLinearMap := by
    refine Submodule.topologicalClosure_minimal _ (Submodule.span_le.mpr ?_) g.isClosed_ker
    rintro _ ⟨n, i, rfl⟩
    exact hg n i
  exact h hx

private lemma out_split (F : Frame X) (a b : Branch) (n : ℕ) (h : a n ≠ b n)
    (i : Word (n + 1)) (x : X) (hx : x ∈ space F b) : outgoing F n (a n) i x = 0 := by
  refine kill F b _ ?_ x hx
  intro m j
  by_cases hm : n = m
  · subst m; simp [out_pair, h]
  exact out_other F hm _ _ _ _

private lemma out_shared (F : Frame X) (a b : Branch) (n : ℕ) (h : a n = b n)
    (i : Word (n + 1)) (x : X) (hx : x ∈ space F b) :
    outgoing F n (a n) i x = incoming F n i x := by
  apply sub_eq_zero.mp
  refine kill F b (outgoing F n (a n) i - incoming F n i) ?_ x hx
  intro m j
  rw [sub_apply]
  by_cases hm : n = m
  · subst m; simp [out_pair, in_pair, h]
  rw [out_other F hm, in_other F hm, sub_zero]

private lemma space_le (F : Frame X) (a : Branch) : space F a ≤ F.carrier := by
  apply Submodule.topologicalClosure_mono
  apply Submodule.span_le.mpr
  rintro _ ⟨n, i, rfl⟩
  apply Submodule.add_mem <;> apply Submodule.sum_mem <;> intro r _ <;>
    apply Submodule.smul_mem <;> exact Submodule.subset_span ⟨_, _, rfl⟩

private def diffVec (F : Frame X) (n : ℕ) (r : Slot) (a b : Bool) (i : Word (n + 1)) : X :=
  (∑ j : Bool, H r (some (b, j)) • edge F (n + 1) b (Fin.snoc i j)) -
    (2 * H r none) • edge F n a i

private def diffProbe (F : Frame X) (n : ℕ) (r : Slot) (a : Branch) (i : Word (n + 1)) :
    space F a :=
  (∑ j : Bool, H r (some (a (n + 1), j)) • probe F a (n + 1) (Fin.snoc i j)) -
    (2 * H r none) • probe F a n i

private lemma diffProbe_val (F : Frame X) (n : ℕ) (r : Slot) (a : Branch) (i : Word (n + 1)) :
    (diffProbe F n r a i : X) = diffVec F n r (a n) (a (n + 1)) i := by
  simp [diffProbe, diffVec, probe]

private def TestBound (F : Frame X) (η : ℕ → ℝ) : Prop :=
  ∀ (n : ℕ) (r : Slot) (a b : Bool) (v : Word (n + 1) → X) (K : ℝ), 0 ≤ K →
    (∀ i, v i ∈ F.carrier) →
    (∀ w : Word (n + 1) → ℝ, ‖∑ i, w i • v i‖ ≤ K * ‖∑ i, w i • diffVec F n r a b i‖) →
      |∑ i, F.coord (n + 1, r) i (v i)| ≤ 2 ^ (n + 1) * η n * K

private lemma snoc_sum {n : ℕ} {Y : Type} [AddCommMonoid Y] (g : Word (n + 1) → Y) :
    ∑ i, g i = ∑ i : Word n, ∑ j : Bool, g (Fin.snoc i j) := by
  rw [← (Fin.snocEquiv (fun _ : Fin (n + 1) => Bool)).sum_comp g, Fintype.sum_prod_type_right]
  rfl

private lemma trace_eq (F : Frame X) (n : ℕ) (a b : Branch) (h : a n = b n)
    (T : space F a →L[ℝ] space F b) :
    (∑ i, outgoing F (n + 1) (a (n + 1)) i (T (probe F a (n + 1) i))) -
      2 * (∑ i, outgoing F n (a n) i (T (probe F a n i))) =
      ∑ r : Slot, ∑ i : Word (n + 1), F.coord (n + 1, r) i (T (diffProbe F n r a i)) := by
  rw [snoc_sum (n := n + 1), mul_sum, ← sum_sub_distrib]
  conv_rhs => rw [sum_comm]
  apply sum_congr rfl
  intro i _
  rw [out_shared F a b n h i _ (T (probe F a n i)).property]
  have hout (j : Bool) : outgoing F (n + 1) (a (n + 1)) (Fin.snoc i j) =
      colForm F (n + 1) (some (a (n + 1), j)) i := by simp [outgoing]
  simp only [hout, incoming, colForm, sum_apply, smul_apply, smul_eq_mul]
  rw [sum_comm, mul_sum, ← sum_sub_distrib]
  apply sum_congr rfl
  intro r _
  simp only [diffProbe, map_sub, map_sum, map_smul, Submodule.coe_sub, Submodule.coe_sum,
    Submodule.coe_smul_of_tower, smul_eq_mul, mul_assoc]

private def testForm (F : Frame X) (n : ℕ) (a : Bool) (i : Word (n + 1)) :=
  (8 * (2 : ℝ) ^ (n + 1))⁻¹ • outgoing F n a i

private lemma trace_bound (F : Frame X) (η : ℕ → ℝ) (hη : ∀ n, 0 ≤ η n) (hF : TestBound F η)
    (a b : Branch) (n : ℕ) (h : a n = b n) (T : space F a →L[ℝ] space F b) :
    |(∑ i, testForm F (n + 1) (a (n + 1)) i (T (probe F a (n + 1) i))) -
      ∑ i, testForm F n (a n) i (T (probe F a n i))| ≤ η n * ‖T‖ := by
  have hb (r : Slot) : |∑ i : Word (n + 1), F.coord (n + 1, r) i (T (diffProbe F n r a i))| ≤
      2 ^ (n + 1) * η n * ‖T‖ := by
    refine hF n r (a n) (a (n + 1)) (fun i => (T (diffProbe F n r a i) : X)) ‖T‖
      T.opNorm_nonneg (fun i => space_le F b (T (diffProbe F n r a i)).property) ?_
    intro w
    have hh := T.le_opNorm (∑ i, w i • diffProbe F n r a i)
    rw [← Submodule.norm_coe, ← Submodule.norm_coe (∑ i, w i • diffProbe F n r a i)] at hh
    simpa only [map_sum, map_smul, Submodule.coe_sum, Submodule.coe_smul_of_tower,
      diffProbe_val] using hh
  have bound := (abs_sum_le_sum_abs _ univ).trans (sum_le_sum fun r _ => hb r)
  rw [sum_const, nsmul_eq_mul, card_univ, show Fintype.card Slot = 8 by decide,
    ← trace_eq F n a b h T] at bound
  push_cast at bound
  simp only [testForm, smul_apply, smul_eq_mul, ← mul_sum]
  let x := ∑ i, outgoing F (n + 1) (a (n + 1)) i (T (probe F a (n + 1) i))
  let y := ∑ i, outgoing F n (a n) i (T (probe F a n i))
  change |(8 * (2 : ℝ) ^ (n + 1 + 1))⁻¹ * x - (8 * (2 : ℝ) ^ (n + 1))⁻¹ * y| ≤ _
  change |x - 2 * y| ≤ _ at bound
  rw [pow_succ (2 : ℝ) (n + 1), show (8 * ((2 : ℝ) ^ (n + 1) * 2))⁻¹ * x -
      (8 * (2 : ℝ) ^ (n + 1))⁻¹ * y = (x - 2 * y) / (16 * 2 ^ (n + 1)) by field_simp; ring,
    abs_div, abs_of_pos (by positivity : (0 : ℝ) < 16 * 2 ^ (n + 1)), div_le_iff₀ (by positivity)]
  linarith only [bound, show 0 ≤ (2 : ℝ) ^ (n + 1) * η n * ‖T‖ by have := hη n; positivity]

private lemma traces_of_bound (F : Frame X) (η : ℕ → ℝ) (hη : ∀ n, 0 ≤ η n) (h : Summable η)
    (hF : TestBound F η) : Nonempty (Traces X) := by
  refine ⟨⟨space F, fun _ => Submodule.isClosed_topologicalClosure _, probe F, testForm F, η,
    hη, h, ?_, ?_, trace_bound F η hη hF⟩⟩
  · intro a n
    have he (i : Word (n + 1)) : outgoing F n (a n) i (probe F a n i) = 8 := by
      simp [probe, out_pair]
    simp only [testForm, smul_apply, smul_eq_mul, he, sum_const, nsmul_eq_mul, card_univ,
      Word, Fintype.card_fun, Fintype.card_fin, Fintype.card_bool]
    push_cast
    field_simp
  · intro a b n h i x hx
    simp [testForm, out_split F a b n h i x hx]

-- Only three kinds of overlaps occur. The middle term omits the slot under test.
private def Nearby (F : Frame X) (n : ℕ) (r : Slot) (w : Word (n + 1) → ℝ) (D : ℝ) : Prop :=
  (∀ s : Slot, s ≠ r → ‖∑ i : Word (n + 1), w i • F.vec (n + 1, s) i‖ ≤ D) ∧
  (∀ (s : Slot) (j : Bool), ‖∑ i : Word (n + 1), w i • F.vec (n + 2, s) (Fin.snoc i j)‖ ≤ D) ∧
  (∀ (s : Slot) (j : Bool), ‖∑ i : Word n, w (Fin.snoc i j) • F.vec (n, s) i‖ ≤ D)

private def middle (r s : Slot) (b : Bool) :=
  (∑ j : Bool, H r (some (b, j)) * H s (some (b, j))) - 2 * H r none * H s none

private lemma middle_self (r : Slot) (b : Bool) : middle r r b = 0 := by
  have h (u) : H r u * H r u = 1 := by
    rw [← sq, ← sq_abs, unit_entry, one_pow]
  simp only [middle, Fintype.sum_bool, h, mul_assoc]
  ring

private lemma middle_le (r s : Slot) (b : Bool) : |middle r s b| ≤ 4 := by
  unfold middle
  rw [Fintype.sum_bool]
  refine (abs_sub _ _).trans ((add_le_add (abs_add_le _ _) le_rfl).trans ?_)
  norm_num [abs_mul, unit_entry]

private lemma change_sum (F : Frame X) (n : ℕ) (r : Slot) (a b : Bool)
    (w : Word (n + 1) → ℝ) :
    ∑ i, w i • diffVec F n r a b i =
      (∑ s, middle r s b • ∑ i : Word (n + 1), w i • F.vec (n + 1, s) i) +
      (∑ j : Bool, ∑ s : Slot, (H r (some (b, j)) * H s none) •
        ∑ i : Word (n + 1), w i • F.vec (n + 2, s) (Fin.snoc i j)) -
      ∑ j : Bool, ∑ s : Slot, (2 * H r none * H s (some (a, j))) •
        ∑ i : Word n, w (Fin.snoc i j) • F.vec (n, s) i := by
  have hlast : (∑ j : Bool, ∑ s : Slot, (2 * H r none * H s (some (a, j))) •
        ∑ i : Word n, w (Fin.snoc i j) • F.vec (n, s) i) =
      ∑ i : Word (n + 1), w i • (2 * H r none) •
        colVec F n (some (a, i (Fin.last n))) (Fin.init i) := by
    rw [snoc_sum (n := n), sum_comm (s := (univ : Finset (Word n)))]
    apply sum_congr rfl
    intro j _
    simp only [colVec, Fin.snoc_last, Fin.init_snoc, smul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by module
  rw [hlast]
  have h₁ (i : Word (n + 1)) : w i • diffVec F n r a b i =
      (∑ s : Slot, middle r s b • w i • F.vec (n + 1, s) i) +
      (∑ j : Bool, ∑ s : Slot, (H r (some (b, j)) * H s none) •
        w i • F.vec (n + 2, s) (Fin.snoc i j)) -
      w i • (2 * H r none) • colVec F n (some (a, i (Fin.last n))) (Fin.init i) := by
    simp only [diffVec, edge, Fin.snoc_last, Fin.init_snoc, colVec, smul_add, smul_sub, smul_sum,
      sum_add_distrib]
    rw [sum_comm (s := (univ : Finset Bool)) (t := (univ : Finset Slot)),
      show ∀ x y z t : X, x + y - (z + t) = (x - t) + y - z by intros; abel,
      ← sum_sub_distrib]
    congr 2
    · apply sum_congr rfl
      intro s _
      simp only [middle, Fintype.sum_bool]
      module
    · exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by module
  simp_rw [h₁]
  rw [sum_sub_distrib, sum_add_distrib]
  congr 2
  · rw [sum_comm]; simp only [smul_sum]
  · rw [sum_comm]
    apply sum_congr rfl
    intro j _
    rw [sum_comm]; simp only [smul_sum]

private lemma diff_bound (F : Frame X) (n : ℕ) (r : Slot) (a b : Bool)
    (w : Word (n + 1) → ℝ) (D : ℝ) (hD : 0 ≤ D) (h : Nearby F n r w D) :
    ‖∑ i, w i • diffVec F n r a b i‖ ≤ 80 * D := by
  rw [change_sum]
  have card : Fintype.card Slot = 8 := by decide
  refine (norm_sub_le _ _).trans ((add_le_add (norm_add_le _ _) le_rfl).trans ?_)
  have hm (s : Slot) :
      ‖middle r s b • ∑ i : Word (n + 1), w i • F.vec (n + 1, s) i‖ ≤ 4 * D := by
    by_cases hs : s = r
    · subst s; rw [middle_self, zero_smul, norm_zero]; positivity
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul (middle_le _ _ _) (h.1 s hs) (norm_nonneg _) (by norm_num)
  have hc (j : Bool) (s : Slot) : ‖(H r (some (b, j)) * H s none) •
      ∑ i : Word (n + 1), w i • F.vec (n + 2, s) (Fin.snoc i j)‖ ≤ D := by
    simpa only [norm_smul, Real.norm_eq_abs, abs_mul, unit_entry, one_mul] using h.2.1 s j
  have hp (j : Bool) (s : Slot) : ‖(2 * H r none * H s (some (a, j))) •
      ∑ i : Word n, w (Fin.snoc i j) • F.vec (n, s) i‖ ≤ 2 * D := by
    rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_mul, unit_entry, unit_entry, mul_one, mul_one,
      abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    exact mul_le_mul_of_nonneg_left (h.2.2 s j) (by norm_num)
  refine (add_le_add (add_le_add (norm_sum_le_of_le univ fun s _ => hm s)
    (norm_sum_le_of_le univ fun j _ => norm_sum_le_of_le univ fun s _ => hc j s))
    (norm_sum_le_of_le univ fun j _ => norm_sum_le_of_le univ fun s _ => hp j s)).trans ?_
  simp only [sum_const, card_univ, nsmul_eq_mul, card, Fintype.card_bool]
  push_cast
  linarith

private lemma diagonal {J I : Type} [Fintype I] [Fintype J] [DecidableEq J]
    (w : I → J → ℝ) (B : ℝ)
    (hw : ∀ i j, ∑ t, w t i * w t j = if i = j then B else 0)
    (f : J → X →L[ℝ] ℝ) (v : J → X) :
    B * (∑ i, f i (v i)) = ∑ t, ∑ i, w t i * f i (∑ j, w t j • v j) := by
  simp only [map_sum, map_smul, smul_eq_mul, mul_sum, ← mul_assoc]
  conv_rhs => rw [sum_comm]
  apply sum_congr rfl
  intro i _
  rw [sum_comm]
  simp_rw [← sum_mul, hw]
  simp

private lemma estimate {I : Type} [Fintype I] (F : Frame X) (n : ℕ) (r : Slot) (a b : Bool)
    (v : Word (n + 1) → X) (K : ℝ) (hK : 0 ≤ K) (hv : ∀ i, v i ∈ F.carrier)
    (hT : ∀ w : Word (n + 1) → ℝ, ‖∑ i, w i • v i‖ ≤ K * ‖∑ i, w i • diffVec F n r a b i‖)
    (w : I → Word (n + 1) → ℝ) (B D : ℝ) (A : I → ℝ) (hB : 0 < B) (hD : 0 ≤ D)
    (hA : ∀ t, 0 ≤ A t)
    (hw : ∀ i j, ∑ t, w t i * w t j = if i = j then B else 0)
    (hdual : ∀ t x, x ∈ F.carrier → |∑ i, w t i * F.coord (n + 1, r) i x| ≤ D * ‖x‖)
    (hne : ∀ t, Nearby F n r (w t) (A t)) :
    B * |∑ i : Word (n + 1), F.coord (n + 1, r) i (v i)| ≤ D * (K * (80 * ∑ t, A t)) := by
  rw [← abs_of_pos hB, ← abs_mul, diagonal w B hw (F.coord (n + 1, r)) v]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  simp only [mul_sum]
  apply sum_le_sum
  intro t _
  refine (hdual t _ (Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (hv i))).trans ?_
  exact mul_le_mul_of_nonneg_left ((hT (w t)).trans (mul_le_mul_of_nonneg_left
    (diff_bound F n r a b (w t) (A t) (hA t) (hne t)) hK)) hD

private lemma sign_gram {m : ℕ} (i j : Fin m) :
    ∑ ε : Fin m → Bool, BooleanCube.cubeVal (ε i) * BooleanCube.cubeVal (ε j) =
      if i = j then (2 : ℝ) ^ m else 0 := by
  simpa using BooleanCube.sum_cubeChi_mul_cubeChi_eq_ite ({i} : Finset (Fin m)) {j}

private def color (s : Site) : ℕ := 8 * (s.1 % 2) + 2 * s.2.1.val + s.2.2.toNat

private def active (s : Site) (i : Fin s.1) : Prop :=
  i.val % 16 = color s ∧ i.val + 1 < s.1

private instance activeDec (s : Site) : DecidablePred (active s) := fun i => by
  unfold active
  infer_instance

private abbrev Rows (s : Site) := {i : Fin s.1 // active s i} → Bool
private abbrev Cols (s : Site) := {i : Fin s.1 // ¬ active s i} → Bool

private def mRows (s : Site) := Fintype.card (Rows s)
private def lCols (s : Site) := Fintype.card (Cols s)

private def grid (s : Site) : Word s.1 ≃ Fin (mRows s) × Fin (lCols s) :=
  (Equiv.piEquivPiSubtypeProd (active s) (fun _ => Bool)).trans
    (Equiv.prodCongr (Fintype.equivFin (Rows s)) (Fintype.equivFin (Cols s)))

private lemma row_size (n : ℕ) (r : Slot) : 2 ^ (n / 16) ≤ mRows (n + 1, r) := by
  let s : Site := (n + 1, r)
  have hcol : color s < 16 := by
    dsimp [color, s]
    have := Bool.toNat_le r.2
    omega
  let f : Fin (n / 16) → {i : Fin s.1 // active s i} := fun i =>
    ⟨⟨16 * i.val + color s, by change 16 * i.val + color s < n + 1; omega⟩, by
      change (16 * i.val + color s) % 16 = color s ∧ 16 * i.val + color s + 1 < n + 1
      omega⟩
  have hinj : Function.Injective f := by
    intro i j he
    have hh : 16 * i.val + color s = 16 * j.val + color s := congrArg (fun p => p.val.val) he
    exact Fin.ext (by omega)
  have hcard := Fintype.card_le_of_injective f hinj
  rw [Fintype.card_fin] at hcard
  change _ ≤ Fintype.card ({i : Fin s.1 // active s i} → Bool)
  rw [Fintype.card_fun, Fintype.card_bool]
  exact Nat.pow_le_pow_right (by decide) hcard

private def LowAt (b : ℝ) (s : Site) (v : Word s.1 → X) :=
  LowBlock b (fun i j => v ((grid s).symm (i, j)))

private lemma place_low (b : ℝ)
    (h : ∀ (K : Finset (X →L[ℝ] ℝ)) (m l : ℕ) [NeZero m] [NeZero l],
      ∃ v : Fin m → Fin l → nullSpace K, LowBlock b v) :
    ∃ F : Frame X, F.Bounded ∧ ∀ s, LowAt b s (F.vec s) := by
  apply place
  intro s K
  have : NeZero (mRows s) := ⟨Fintype.card_ne_zero⟩
  have : NeZero (lCols s) := ⟨Fintype.card_ne_zero⟩
  obtain ⟨v, hv⟩ := h K (mRows s) (lCols s)
  let e (k : Word s.1) : X := v (grid s k).1 (grid s k).2
  refine ⟨e, fun i => (v _ _).property, ?_, ?_⟩
  · rw [Fintype.linearIndependent_iff]
    intro w hw k
    let a := fun i j => w ((grid s).symm (i, j))
    have he : ∑ i, ∑ j, a i j • v i j = 0 := by
      apply Subtype.ext
      rw [← (grid s).symm.sum_comp (fun i => w i • e i), Fintype.sum_prod_type] at hw
      simpa [a, e] using hw
    have h₁ := hv.1 a (fun _ => (grid s k).2)
    rw [he, norm_zero, mul_zero] at h₁
    have hm : 0 < (mRows s : ℝ) := Nat.cast_pos.mpr (NeZero.pos _)
    have h₂ : (∑ i, |a i (grid s k).2|) ≤ 0 := by
      apply le_of_mul_le_mul_left _ (Real.rpow_pos_of_pos hm b)
      rwa [mul_zero]
    have h₃ := (single_le_sum (f := fun i => |a i (grid s k).2|)
      (fun _ _ => abs_nonneg _) (mem_univ (grid s k).1)).trans h₂
    simpa [a] using h₃
  · unfold LowAt
    simp only [e, Equiv.apply_symm_apply]
    constructor
    · intro a j
      simpa only [← Submodule.norm_coe, Submodule.coe_sum, Submodule.coe_smul_of_tower] using
        hv.1 a j
    · intro i a ha
      simpa only [← Submodule.norm_coe, Submodule.coe_sum, Submodule.coe_smul_of_tower] using
        hv.2 i a ha

private def slice (s : Site) (j : Fin (lCols s)) (ε : Fin (mRows s) → Bool)
    (i : Word s.1) : ℝ := if (grid s i).2 = j then BooleanCube.cubeVal (ε (grid s i).1) else 0

private lemma slice_gram (s : Site) (i k : Word s.1) :
    (∑ t : Fin (lCols s) × (Fin (mRows s) → Bool), slice s t.1 t.2 i * slice s t.1 t.2 k) =
      if i = k then (2 : ℝ) ^ mRows s else 0 := by
  rw [Fintype.sum_prod_type, sum_eq_single (grid s i).2]
  · by_cases h : (grid s k).2 = (grid s i).2
    · simp only [slice, h, ↓reduceIte, sign_gram]
      have he : (grid s i).1 = (grid s k).1 ↔ i = k :=
        ⟨fun h' => (grid s).injective (Prod.ext h' h.symm), fun h' => by rw [h']⟩
      simp only [he]
    · have h' : i ≠ k := fun h' => h (by rw [h'])
      simp [slice, h, h']
  · intro j _ hj
    simp [slice, Ne.symm hj]
  · simp

private lemma slice_dual (F : Frame X) (hF : F.Bounded) (s : Site) (h : LowAt b s (F.vec s))
    (j : Fin (lCols s)) (ε : Fin (mRows s) → Bool) (x : X) (hx : x ∈ F.carrier) :
    |∑ i : Word s.1, slice s j ε i * F.coord s i x| ≤
      (8 * mRows s / (mRows s : ℝ) ^ b) * ‖x‖ := by
  let a := fun i l => F.coord s ((grid s).symm (i, l)) x
  have he := h.1 a (fun _ => j)
  have hp := hF s x hx
  rw [← (grid s).symm.sum_comp (fun i => F.coord s i x • F.vec s i), Fintype.sum_prod_type] at hp
  have hm : 0 < (mRows s : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  rw [← (grid s).symm.sum_comp (fun i => slice s j ε i * F.coord s i x), Fintype.sum_prod_type]
  simp only [slice, Equiv.apply_symm_apply, ite_mul, zero_mul, sum_ite_eq', mem_univ, ↓reduceIte]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have hv (i) : |BooleanCube.cubeVal (ε i) * F.coord s ((grid s).symm (i, j)) x| =
      |a i j| := by cases ε i <;> simp [a]
  simp_rw [hv]
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity), mul_comm]
  refine he.trans ?_
  exact (mul_le_mul_of_nonneg_left hp (by positivity : 0 ≤ 2 * (mRows s : ℝ))).trans_eq (by ring)

private lemma within_row {I : Type} [Fintype I] (s : Site) (v : Word s.1 → X) (h : LowAt b s v)
    (e : I ↪ Word s.1) (w : I → ℝ) (M : ℝ) (hM : 0 < M) (hw : ∑ i, w i ^ 2 ≤ M)
    (hr : ∀ i j, w i ≠ 0 → w j ≠ 0 → (grid s (e i)).1 = (grid s (e j)).1) :
    ‖∑ i, w i • v (e i)‖ ≤ 8 * Real.sqrt M := by
  classical
  by_cases hz : ∀ i, w i = 0
  · simp only [hz, zero_smul, sum_const_zero, norm_zero]; positivity
  obtain ⟨i, hi⟩ := not_forall.mp hz
  let J := {j : I // w j ≠ 0}
  let t := (grid s (e i)).1
  let k (j : J) := (grid s (e j.val)).2
  have hk : Function.Injective k := by
    intro u z he
    exact Subtype.ext (e.injective
      ((grid s).injective (Prod.ext (hr _ _ u.property z.property) he)))
  let a (j : J) := w j.val
  let y := Function.extend k a (fun _ => 0)
  have hy (j : J) : y (k j) = w j.val := hk.extend_apply a _ j
  have hy₀ (l) (hl : l ∉ Set.range k) : y l = 0 := Function.extend_apply' _ _ _ hl
  have h₁ : ∑ l, (y l) ^ 2 ≤ M := by
    have h₁' : ∑ j : J, (w j.val) ^ 2 = ∑ l, (y l) ^ 2 :=
      Fintype.sum_of_injective k hk _ _ (fun l hl => by simp [hy₀ l hl]) (fun j => by rw [hy])
    rw [← h₁']
    apply le_trans (le_of_eq ?_) hw
    exact Fintype.sum_of_injective Subtype.val Subtype.val_injective _ _ (fun j hj => by
      have hh : w j = 0 := by by_contra he; exact hj ⟨⟨j, he⟩, rfl⟩
      simp [hh]) (fun _ => rfl)
  have h₂ : (∑ j, w j • v (e j)) = ∑ l, y l • v ((grid s).symm (t, l)) := by
    calc
      _ = ∑ j : J, w j.val • v (e j.val) := by
        symm
        exact Fintype.sum_of_injective Subtype.val Subtype.val_injective _ _ (fun j hj => by
          have hh : w j = 0 := by by_contra he; exact hj ⟨⟨j, he⟩, rfl⟩
          simp [hh]) (fun _ => rfl)
      _ = _ := by
        apply Fintype.sum_of_injective k hk _ _ (fun l hl => by simp [hy₀ l hl])
        intro j
        have hh : (t, k j) = grid s (e j.val) := Prod.ext (hr _ _ hi j.property) rfl
        rw [hy, hh, Equiv.symm_apply_apply]
  let R := Real.sqrt M
  have hR : 0 < R := Real.sqrt_pos.mpr hM
  have h₃ : ∑ l, (y l / R) ^ 2 ≤ 1 := by
    simp_rw [div_pow]
    rw [← sum_div, div_le_one (by positivity), show R ^ 2 = M from Real.sq_sqrt hM.le]
    exact h₁
  have h₄ := h.2 t (fun l => y l / R) h₃
  simp_rw [div_eq_inv_mul, mul_smul, ← smul_sum] at h₄
  rw [norm_smul, Real.norm_of_nonneg (by positivity), inv_mul_le_iff₀ hR] at h₄
  rw [h₂, mul_comm (8 : ℝ)]
  exact h₄

private lemma diff_color {n : ℕ} {r t : Slot} (hr : t ≠ r) : color (n, t) ≠ color (n, r) := by
  intro h
  apply hr
  dsimp [color] at h
  have := Bool.toNat_le t.2
  have := Bool.toNat_le r.2
  apply Prod.ext
  · exact Fin.ext (by omega)
  · have he : t.2.toNat = r.2.toNat := by omega
    cases h₁ : t.2 <;> cases h₂ : r.2 <;> simp_all

private lemma next_color (n : ℕ) (r t : Slot) : color (n, r) ≠ color (n + 1, t) := by
  dsimp [color]
  have := Bool.toNat_le t.2
  have := Bool.toNat_le r.2
  omega

private lemma row_eq (s : Site) (i j : Word s.1)
    (h : ∀ p, active s p → i p = j p) : (grid s i).1 = (grid s j).1 := by
  exact congrArg (Fintype.equivFin (Rows s)) (show (fun p : {p // active s p} => i p.val) =
    (fun p => j p.val) from funext fun p => h _ p.property)

private lemma fixed_col (s : Site) (j : Fin (lCols s)) (ε : Fin (mRows s) → Bool)
    (x y : Word s.1) (hx : slice s j ε x ≠ 0) (hy : slice s j ε y ≠ 0)
    (p : Fin s.1) (hp : ¬active s p) : x p = y p := by
  have h₁ : (grid s x).2 = j := by by_contra h; simp [slice, h] at hx
  have h₂ : (grid s y).2 = j := by by_contra h; simp [slice, h] at hy
  have he := (Fintype.equivFin (Cols s)).injective (h₁.trans h₂.symm)
  exact congrFun he ⟨p, hp⟩

private lemma slice_sq (s : Site) (j : Fin (lCols s)) (ε : Fin (mRows s) → Bool) :
    ∑ i, (slice s j ε i) ^ 2 = (mRows s : ℝ) := by
  have h (v : Bool) : BooleanCube.cubeVal v ^ 2 = 1 := by rw [sq, BooleanCube.cubeVal_mul_self]
  rw [← (grid s).symm.sum_comp (fun i => (slice s j ε i) ^ 2), Fintype.sum_prod_type]
  simp [slice, ite_pow, h]

private def appendBit (n : ℕ) (j : Bool) : Word n ↪ Word (n + 1) :=
  ⟨fun i => Fin.snoc i j, fun i k h => by simpa using congrArg Fin.init h⟩

private lemma nearby_low (F : Frame X) (h : ∀ s, LowAt b s (F.vec s))
    (n : ℕ) (r : Slot) (j : Fin (lCols (n + 1, r))) (ε : Fin (mRows (n + 1, r)) → Bool) :
    Nearby F n r (slice (n + 1, r) j ε) (8 * Real.sqrt (mRows (n + 1, r))) := by
  let s : Site := (n + 1, r)
  have hp : (0 : ℝ) < mRows s := Nat.cast_pos.mpr Fintype.card_pos
  have hs := slice_sq s j ε
  refine ⟨?_, ?_, ?_⟩
  · intro t ht
    refine within_row (n + 1, t) _ (h _) (Function.Embedding.refl _) _ _ hp hs.le ?_
    intro x y hx hy
    apply row_eq
    intro p hact
    exact fixed_col s j ε x y hx hy p fun h' => diff_color ht (hact.1.symm.trans h'.1)
  · intro t a
    refine within_row (n + 2, t) _ (h _) (appendBit (n + 1) a) _ _ hp hs.le ?_
    intro x y hx hy
    apply row_eq
    intro p hact
    have hp' : p.val < n + 1 := by have := hact.2; dsimp at this; omega
    let k : Fin (n + 1) := ⟨p.val, hp'⟩
    have hk : ¬active s k := fun h' => next_color (n + 1) r t (h'.1.symm.trans hact.1)
    change (Fin.snoc x a : Word (n + 2)) k.castSucc = (Fin.snoc y a : Word (n + 2)) k.castSucc
    rw [Fin.snoc_castSucc, Fin.snoc_castSucc]
    exact fixed_col s j ε x y hx hy k hk
  · intro t a
    refine within_row (n, t) _ (h _) (Function.Embedding.refl _) _ _ hp ?_ ?_
    · rw [← hs]
      let f (i : Word (n + 1)) := (slice s j ε i) ^ 2
      have hh := sum_le_univ_sum_of_nonneg (s := univ.image (appendBit n a))
        (f := f) fun i => sq_nonneg _
      rw [sum_image (appendBit n a).injective.injOn] at hh
      exact hh
    · intro x y hx hy
      apply row_eq
      intro p hact
      have hk : ¬active s p.castSucc := fun h' => next_color n t r (hact.1.symm.trans h'.1)
      change x p = y p
      simpa only [Fin.snoc_castSucc] using
        fixed_col s j ε (Fin.snoc x a) (Fin.snoc y a) hx hy p.castSucc hk

private lemma summable_low (hb : 1 / 2 < b) :
    Summable fun n : ℕ => 5120 * ((2 : ℝ) ^ (n / 16)) ^ (1 / 2 - b) := by
  let q := (2 : ℝ) ^ ((1 / 2 - b) / 16)
  have hq : q < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have hq' : 0 ≤ q := by unfold q; positivity
  refine Summable.of_nonneg_of_le (fun n => by positivity) ?_
    ((summable_geometric_of_lt_one hq' hq).mul_left (5120 * (2 : ℝ) ^ (b - 1 / 2)))
  intro n
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  unfold q
  rw [← Real.rpow_natCast_mul (by norm_num), ← Real.rpow_mul_natCast (by norm_num),
    ← Real.rpow_add (by norm_num)]
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  have hn : (n : ℝ) ≤ 16 * (↑(n / 16) : ℝ) + 16 := by
    exact_mod_cast (by omega : n ≤ 16 * (n / 16) + 16)
  linarith only [mul_le_mul_of_nonneg_right hn (sub_nonneg.mpr hb.le)]

private lemma low_bound (F : Frame X) (hF : F.Bounded) (hb : 1 / 2 < b)
    (h : ∀ s, LowAt b s (F.vec s)) :
    TestBound F (fun n => 5120 * ((2 : ℝ) ^ (n / 16)) ^ (1 / 2 - b)) := by
  intro n r a c v K hK hv hT
  let s : Site := (n + 1, r)
  let M := (mRows s : ℝ)
  let L := (lCols s : ℝ)
  let B := (2 : ℝ) ^ mRows s
  let I := Fin (lCols s) × (Fin (mRows s) → Bool)
  have hM : 0 < M := Nat.cast_pos.mpr Fintype.card_pos
  have hB : 0 < B := by unfold B; positivity
  have hL : 0 < L := Nat.cast_pos.mpr Fintype.card_pos
  have hcard : M * L = (2 : ℝ) ^ (n + 1) := by
    have hc := Fintype.card_congr (grid s)
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, Fintype.card_fun,
      Fintype.card_bool, Fintype.card_fin] at hc
    unfold M L
    exact_mod_cast hc.symm
  have hI : (Fintype.card I : ℝ) = L * B := by
    simp [I, L, B]
  have ht := estimate F n r a c v K hK hv hT (fun t : I => slice s t.1 t.2)
    B (8 * M / M ^ b) (fun _ => 8 * Real.sqrt M) hB (by positivity) (fun _ => by positivity)
    (slice_gram s) (fun t => slice_dual F hF s (h s) t.1 t.2)
    (fun t => nearby_low F h n r t.1 t.2)
  rw [sum_const, card_univ, nsmul_eq_mul, hI] at ht
  have hMs : (2 : ℝ) ^ (n / 16) ≤ M := by unfold M; exact_mod_cast row_size n r
  have hpow := Real.rpow_le_rpow_of_nonpos (by positivity) hMs (show 1 / 2 - b ≤ 0 by linarith)
  apply le_of_mul_le_mul_left _ hB
  refine ht.trans ?_
  rw [← hcard]
  calc
    _ = B * (M * L * (5120 * M ^ (1 / 2 - b)) * K) := by
      rw [Real.rpow_sub hM, Real.sqrt_eq_rpow]; ring
    _ ≤ _ := by dsimp only; gcongr

/-- Low-type blocks of every positive shape in each finite intersection of kernels yield
summably varying traces when `1/2 < b`. -/
theorem low_traces (hb : 1 / 2 < b)
    (h : ∀ (K : Finset (X →L[ℝ] ℝ)) (m l : ℕ) [NeZero m] [NeZero l],
      ∃ v : Fin m → Fin l → nullSpace K, LowBlock b v) : Nonempty (Traces X) := by
  obtain ⟨F, hF, hv⟩ := place_low b h
  exact traces_of_bound F _ (fun _ => by positivity) (summable_low hb) (low_bound F hF hb hv)

-- For the high-cotype construction, first rotate the finite blocks. Only the
-- row signs are random here: column signs have already been fixed in `U`.
open BooleanCube (cubeVal)

private def rotate (U : Mixing) (s : Site) (f : Fin (Fintype.card (Word s.1)) → X)
    (τ : Fin (Fintype.card (Word s.1)) → Bool) (j : Word s.1) :=
  ∑ i, U.row s ((Fintype.equivFin (Word s.1)).symm i) j • cubeVal (τ i) • f i

private lemma rotate_sum {J : Type} [Fintype J] (U : Mixing) (s : Site)
    (f : Fin (Fintype.card (Word s.1)) → X) (τ) (w : J → ℝ) (e : J → Word s.1) :
    (∑ j, w j • rotate U s f τ (e j)) = ∑ i, cubeVal (τ i) •
      (∑ j, w j * U.row s ((Fintype.equivFin (Word s.1)).symm i) (e j)) • f i := by
  simp only [rotate, smul_sum, sum_smul]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by module

private def Controls (U : Mixing) (s : Site) (v : Word s.1 → X) : Prop :=
  ∀ (a : Word s.1 → ℝ) (i : Word s.1),
    |∑ j, U.row s i j * a j| ≤ 2 * ‖∑ j, a j • v j‖

private lemma controls_rotate (U : Mixing) (s : Site) (f : Fin (Fintype.card (Word s.1)) → X)
    (hf : HighBlock b f) (τ) : Controls U s (rotate U s f τ) := by
  intro a i
  let e := Fintype.equivFin (Word s.1)
  let u (k : Fin (Fintype.card (Word s.1))) := ∑ j, a j * U.row s (e.symm k) j
  have ht := hf.1 (fun k => cubeVal (τ k) * u k) (e i)
  have hh : |cubeVal (τ (e i)) * u (e i)| = |∑ j, U.row s i j * a j| := by
    cases τ (e i) <;> simp [u, mul_comm]
  rw [hh] at ht
  rw [rotate_sum U s f τ a (fun x => x)]
  simp only [smul_smul]
  exact ht

private lemma controls_independent (U : Mixing) (s : Site) (v : Word s.1 → X)
    (h : Controls U s v) : LinearIndependent ℝ v := by
  rw [Fintype.linearIndependent_iff]
  intro a ha j
  have hz (i) : ∑ k, U.row s i k * a k = 0 := by
    have ht := h a i
    rw [ha, norm_zero, mul_zero] at ht
    exact abs_nonpos_iff.mp ht
  have he : (∑ i, U.row s i j * ∑ k, U.row s i k * a k) = a j := by
    simp only [mul_sum, ← mul_assoc]
    rw [sum_comm]
    simp_rw [← sum_mul, U.orth]
    simp
  simpa [hz] using he.symm

private def price (b : ℝ) (n : ℕ) :=
  81920 * ((n : ℝ) + 1) * ((2 : ℝ) ^ n) ^ (b - 1 / 2)

private lemma price_pos (b : ℝ) (n : ℕ) : 0 < price b n := by unfold price; positivity

private lemma price_sum (hb : b < 1 / 2) : Summable (price b) := by
  let q := (2 : ℝ) ^ (b - 1 / 2)
  have hq : q < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have hn : 0 ≤ q := by unfold q; positivity
  have hq' : ‖q‖ < 1 := by rwa [Real.norm_of_nonneg hn]
  have h := (summable_pow_mul_geometric_of_norm_lt_one 1 hq').add
    (summable_geometric_of_lt_one hn hq)
  refine (h.mul_left 81920).congr fun n => ?_
  simp only [price, pow_one, ← add_one_mul, mul_assoc]
  rw [← Real.rpow_natCast_mul (by norm_num), mul_comm (n : ℝ) (b - 1 / 2),
    Real.rpow_mul_natCast (by norm_num)]

private lemma weighted_mean {k : ℕ} (f : Fin k → X) (hf : HighBlock b f)
    (g : Fin k → ℝ) (M : ℝ) (hM : 0 < M) (hg : ∀ i, |g i| ≤ M) :
    (𝔼 τ : Fin k → Bool, ‖∑ i, cubeVal (τ i) • g i • f i‖) ≤ M * (128 * (k : ℝ) ^ b) := by
  have he : (fun i => g i • f i) = fun i => M • (g i / M) • f i := by
    funext i; rw [smul_smul, mul_div_cancel₀ _ hM.ne']
  have hw (i) : |g i / M| ≤ 1 := by rw [abs_div, abs_of_pos hM]; exact (div_le_one hM).mpr (hg i)
  rw [← rad_eq (fun i => g i • f i), he, rad_scale, abs_of_pos hM]
  exact mul_le_mul_of_nonneg_left ((rad_contract f _ hw).trans hf.2) hM.le

private lemma mean_rotated {J : Type} [Fintype J] (U : Mixing) (s : Site)
    (f : Fin (Fintype.card (Word s.1)) → X) (hf : HighBlock b f)
    (hb : 0 < b) (hb' : b < 1 / 2) (n : ℕ) (hs : s.1 ≤ n + 1)
    (w : J → ℝ) (e : J → Word s.1)
    (h : ∀ k, |∑ j, w j * U.row s k (e j)| ≤ 320 * (n + 1 : ℝ) / Real.sqrt (2 ^ n)) :
    (𝔼 τ, ‖∑ j, w j • rotate U s f τ (e j)‖) ≤ price b n := by
  let M := 320 * (n + 1 : ℝ) / Real.sqrt (2 ^ n)
  let g (k : Fin (Fintype.card (Word s.1))) :=
    ∑ j, w j * U.row s ((Fintype.equivFin (Word s.1)).symm k) (e j)
  have hM : 0 < M := by unfold M; positivity
  have ht := weighted_mean f hf g M hM (fun k => h ((Fintype.equivFin (Word s.1)).symm k))
  have hcard : (Fintype.card (Word s.1) : ℝ) ^ b ≤ 2 * ((2 : ℝ) ^ n) ^ b := by
    rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
    push_cast
    apply le_trans (Real.rpow_le_rpow (by positivity) (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2)
      hs) hb.le)
    rw [pow_succ, Real.mul_rpow (by positivity) (by norm_num), mul_comm]
    exact mul_le_mul_of_nonneg_right (Real.rpow_le_self_of_one_le (by norm_num) (by linarith))
      (by positivity)
  simp_rw [rotate_sum]
  refine ht.trans ?_
  calc
    _ ≤ M * (128 * (2 * ((2 : ℝ) ^ n) ^ b)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hcard (by norm_num)) hM.le
    _ = _ := by unfold M price; rw [Real.rpow_sub (by positivity), Real.sqrt_eq_rpow]; ring

private def scale (b : ℝ) (n : ℕ) := 2 ^ n * price b n

private lemma scale_pos (b : ℝ) (n : ℕ) : 0 < scale b n :=
  mul_pos (by positivity) (price_pos b n)

private def cost {J : Type} [Fintype J] {n m : ℕ} (U : Mixing) (r : Slot)
    (v : Word m → X) (p : J → Word n) (e : J → Word m) :=
  ∑ i : Word n, ‖∑ j, U.row (n, r) i (p j) • v (e j)‖

private lemma cost_nonneg {J : Type} [Fintype J] {n m : ℕ} (U : Mixing) (r : Slot)
    (v : Word m → X) (p : J → Word n) (e : J → Word m) : 0 ≤ cost U r v p e :=
  sum_nonneg fun _ _ => norm_nonneg _

private lemma cost_mean {J : Type} [Fintype J] {n m : ℕ} (U : Mixing) (r t : Slot)
    (f : Fin (Fintype.card (Word m)) → X) (hf : HighBlock b f)
    (hb : 0 < b) (hb' : b < 1 / 2) (hs : m ≤ n + 1) (p : J → Word n) (e : J → Word m)
    (h : ∀ i k, |∑ j, U.row (n, r) i (p j) * U.row (m, t) k (e j)| ≤
      320 * (n + 1 : ℝ) / Real.sqrt (2 ^ n)) :
    (𝔼 τ, cost U r (rotate U (m, t) f τ) p e) ≤ scale b n := by
  unfold cost scale
  rw [expect_sum_comm]
  refine (sum_le_sum (g := fun _ => price b n) fun i _ =>
    mean_rotated U (m, t) f hf hb hb' n hs _ _ (h i)).trans_eq ?_
  simp [Word]

-- Normalize all the costs by the dimension and price at the source, not the destination.
private def prevCost (U : Mixing) (b : ℝ) (r : Slot) (a : Bool) : ∀ n, (Word n → X) → ℝ
  | 0, _ => 0
  | n + 1, v => cost U r v (id : Word n → Word n) (appendBit n a) / scale b n

private def fee (U : Mixing) (b : ℝ) (n : ℕ) (t : Slot) (v : Word n → X) : Slot × Column → ℝ
  | (r, none) => if r = t then 0 else cost U r v (id : Word n → Word n) id / scale b n
  | (r, some (false, a)) => cost U r v (appendBit n a) id / scale b (n + 1)
  | (r, some (true, a)) => prevCost U b r a n v

private lemma fee_nonneg (U : Mixing) (b : ℝ) (n : ℕ) (t : Slot) (v : Word n → X)
    (z : Slot × Column) : 0 ≤ fee U b n t v z := by
  rcases z with ⟨r, _ | ⟨_ | _, a⟩⟩
  · rw [fee]; split
    · exact le_rfl
    exact div_nonneg (cost_nonneg ..) (scale_pos _ _).le
  · rw [fee]; exact div_nonneg (cost_nonneg ..) (scale_pos _ _).le
  · cases n with
    | zero => simp [fee, prevCost]
    | succ n => rw [fee, prevCost]; exact div_nonneg (cost_nonneg ..) (scale_pos _ _).le

private lemma fee_mean (U : Mixing) (n : ℕ) (t : Slot) (f : Fin (Fintype.card (Word n)) → X)
    (hf : HighBlock b f) (hb : 0 < b) (hb' : b < 1 / 2) (z : Slot × Column) :
    (𝔼 τ, fee U b n t (rotate U (n, t) f τ) z) ≤ 1 := by
  have hh (k : ℕ) : 160 * (k + 1 : ℝ) / Real.sqrt (2 ^ k) ≤
      320 * (k + 1 : ℝ) / Real.sqrt (2 ^ k) := by gcongr; norm_num
  rcases z with ⟨r, _ | ⟨_ | _, a⟩⟩
  · by_cases he : r = t
    · simp [fee, he]
    simp only [fee, he, ↓reduceIte, ← expect_div]
    exact (div_le_one (scale_pos b n)).mpr (cost_mean U r t f hf hb hb' (by omega) _ _
      fun i k => (U.level n r t he i k).trans (hh n))
  · simp only [fee, ← expect_div]
    rw [div_le_one (scale_pos b (n + 1))]
    apply cost_mean U r t f hf hb hb' (by omega)
    intro i k
    simp only [appendBit, id_eq]
    simp_rw [mul_comm (U.row (n + 1, r) i _)]
    refine (U.next n t r a k i).trans ?_
    have hs : Real.sqrt ((2 : ℝ) ^ (n + 1)) ≤ 2 * Real.sqrt (2 ^ n) := by
      rw [pow_succ, mul_comm, Real.sqrt_mul (by norm_num)]
      gcongr
      exact Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    push_cast
    linarith only [mul_le_mul_of_nonneg_left hs (by positivity : 0 ≤ 160 * (n + 1 : ℝ)),
      Real.sqrt_nonneg ((2 : ℝ) ^ n)]
  · cases n with
    | zero => simp [fee, prevCost]
    | succ n =>
      simp only [fee, prevCost, ← expect_div]
      exact (div_le_one (scale_pos b n)).mpr (cost_mean U r t f hf hb hb' le_rfl _ _
        fun i k => (U.next n r t a i k).trans (hh n))

private lemma fee_choice (U : Mixing) (n : ℕ) (t : Slot) (f : Fin (Fintype.card (Word n)) → X)
    (hf : HighBlock b f) (hb : 0 < b) (hb' : b < 1 / 2) :
    ∃ τ, ∀ z, fee U b n t (rotate U (n, t) f τ) z ≤ 40 := by
  have h : (𝔼 τ, ∑ z, fee U b n t (rotate U (n, t) f τ) z) ≤ 40 := by
    rw [expect_sum_comm]
    refine (sum_le_sum fun z _ => fee_mean U n t f hf hb hb' z).trans_eq ?_
    rw [sum_const, card_univ, show Fintype.card (Slot × Column) = 40 by decide]
    norm_num
  obtain ⟨τ, -, hτ⟩ := exists_le_of_expect_le univ_nonempty h
  exact ⟨τ, fun z => (single_le_sum (fun k _ => fee_nonneg U b n t _ k) (mem_univ z)).trans hτ⟩

private def HighAt (U : Mixing) (b : ℝ) (s : Site) (v : Word s.1 → X) : Prop :=
  Controls U s v ∧ ∀ z, fee U b s.1 s.2 v z ≤ 40

private lemma place_high (U : Mixing) (hb : 0 < b) (hb' : b < 1 / 2)
    (h : ∀ (K : Finset (X →L[ℝ] ℝ)) (m : ℕ) [NeZero m],
      ∃ v : Fin m → nullSpace K, HighBlock b v) :
    ∃ F : Frame X, F.Bounded ∧ ∀ s, HighAt U b s (F.vec s) := by
  apply place
  rintro ⟨n, t⟩ K
  have : NeZero (Fintype.card (Word n)) := ⟨Fintype.card_ne_zero⟩
  obtain ⟨g, hg⟩ := h K (Fintype.card (Word n))
  let f := fun i => (g i : X)
  have hf : HighBlock b f := by
    constructor
    · intro a i
      simpa only [f, ← Submodule.norm_coe, Submodule.coe_sum, Submodule.coe_smul_of_tower] using
        hg.1 a i
    · have he : rademacherAverage g = rademacherAverage f := by
        rw [rad_eq, rad_eq]
        exact expect_congr rfl fun ε _ => by
          rw [← Submodule.norm_coe, Submodule.coe_sum]
          rfl
      exact he ▸ hg.2
  obtain ⟨τ, hτ⟩ := fee_choice U n t f hf hb hb'
  have hc := controls_rotate U (n, t) f hf τ
  refine ⟨rotate U (n, t) f τ, ?_, controls_independent U _ _ hc, hc, hτ⟩
  intro j
  exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _
    (Submodule.smul_mem _ _ (g i).property)

private lemma nearby_high (U : Mixing) (F : Frame X) (h : ∀ s, HighAt U b s (F.vec s))
    (n : ℕ) (r : Slot) :
    ∃ A : Word (n + 1) → ℝ, (∀ i, 0 ≤ A i) ∧
      (∀ i, Nearby F n r (U.row (n + 1, r) i) (A i)) ∧
      (∑ i, A i) ≤ 1600 * scale b (n + 1) := by
  let w := U.row (n + 1, r)
  let C (i : Word (n + 1)) : Slot × Column → ℝ
    | (t, none) => if r = t then 0 else ‖∑ j, w i j • F.vec (n + 1, t) j‖
    | (t, some (false, a)) => ‖∑ j : Word n, w i (Fin.snoc j a) • F.vec (n, t) j‖
    | (t, some (true, a)) => ‖∑ j, w i j • F.vec (n + 2, t) (Fin.snoc j a)‖
  have hn (i z) : 0 ≤ C i z := by
    rcases z with ⟨t, _ | ⟨_ | _, a⟩⟩ <;> simp [C, apply_ite, norm_nonneg]
  have hu (i z) : C i z ≤ ∑ y, C i y := single_le_sum (fun y _ => hn i y) (mem_univ z)
  refine ⟨fun i => ∑ z, C i z, fun i => sum_nonneg fun z _ => hn i z, ?_, ?_⟩
  · intro i
    refine ⟨fun t ht => ?_, fun t a => hu i (t, some (true, a)),
      fun t a => hu i (t, some (false, a))⟩
    simpa only [C, Ne.symm ht, ↓reduceIte] using hu i (t, none)
  · have hscale := scale_pos b (n + 1)
    rw [sum_comm]
    refine (sum_le_sum (g := fun _ => 40 * scale b (n + 1)) fun z _ => ?_).trans ?_
    · rcases z with ⟨t, _ | ⟨_ | _, a⟩⟩
      · by_cases e : r = t
        · simp only [C, e, ↓reduceIte, sum_const_zero]; positivity
        apply (div_le_iff₀ hscale).mp
        simpa only [fee, cost, C, e, ↓reduceIte, w, id_eq] using (h (n + 1, t)).2 (r, none)
      · apply (div_le_iff₀ hscale).mp
        exact (h (n, t)).2 (r, some (false, a))
      · apply (div_le_iff₀ hscale).mp
        exact (h (n + 2, t)).2 (r, some (true, a))
    · rw [sum_const, card_univ, show Fintype.card (Slot × Column) = 40 by decide, nsmul_eq_mul]
      push_cast
      exact le_of_eq (by ring)

private lemma high_bound (U : Mixing) (F : Frame X) (hF : F.Bounded)
    (h : ∀ s, HighAt U b s (F.vec s)) : TestBound F (fun n => 1024000 * price b (n + 1)) := by
  intro n r a c v K hK hv hT
  obtain ⟨A, hA, hne, hsum⟩ := nearby_high U F h n r
  have hd (i : Word (n + 1)) (x) (hx : x ∈ F.carrier) :
      |∑ j, U.row (n + 1, r) i j * F.coord (n + 1, r) j x| ≤ 8 * ‖x‖ := by
    exact ((h (n + 1, r)).1 (fun j => F.coord (n + 1, r) j x) i).trans
      ((mul_le_mul_of_nonneg_left (hF _ x hx) (by norm_num : (0 : ℝ) ≤ 2)).trans_eq (by ring))
  have he := estimate F n r a c v K hK hv hT (U.row (n + 1, r)) 1 8 A
    zero_lt_one (by norm_num) hA (U.orth (n + 1, r)) hd hne
  rw [one_mul] at he
  exact he.trans ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hsum (by norm_num : (0 : ℝ) ≤ 80)) hK)
    (by norm_num : (0 : ℝ) ≤ 8)).trans_eq (by unfold scale; ring))

/-- High-cotype blocks of every positive size in each finite intersection of kernels give
summably varying traces after orthogonal mixing when `0 < b < 1/2`. -/
theorem high_traces (hb : 0 < b) (hb' : b < 1 / 2) (U : Mixing)
    (h : ∀ (K : Finset (X →L[ℝ] ℝ)) (m : ℕ) [NeZero m],
      ∃ v : Fin m → nullSpace K, HighBlock b v) : Nonempty (Traces X) := by
  obtain ⟨F, hF, hv⟩ := place_high U hb hb' h
  have hsum := (summable_nat_add_iff 1).mpr (price_sum hb')
  exact traces_of_bound F _ (fun n => mul_nonneg (by norm_num) (price_pos _ _).le)
    (hsum.mul_left 1024000) (high_bound U F hF hv)

end
end MathlibExt.Analysis.TypeCotypeContinuumSubspacesAMR138Problem0008Wanted.SignBlocks
