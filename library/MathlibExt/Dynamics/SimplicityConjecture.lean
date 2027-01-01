/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
The notice below covers only the adapted portions of this file: the notations `𝔻` and `𝔻ᵒ`, the
measure on `𝔻`, `Homeo`, and the statement and docstring of `theorem_1_2`.
-/

/-
# Proof of the simplicity conjecture

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.

Attribution and modification notice (Apache License 2.0, Section 4):
taken from leanprover/lean-eval at commit
38361be884302c7edce1908c4aef8296eb2cb27e, module `LeanEval.Dynamics.SimplicityConjecture` — annals_simplicity_conjecture (manifest `manifests/problems/annals_simplicity_conjecture.toml`, rev 1, submitter Thomas Browning, status active) —
distributed under the Apache License, Version 2.0. lean-eval ships no
`NOTICE` file. Changes made: converted each `@[eval_problem]` theorem
into a Batteries `theorem_wanted` (data/instance holes into
`def_wanted`), replaced `EvalTools.Markers` with
`Batteries.Util.ProofWanted`, inlined any `LeanEval` helper modules,
and placed the declarations in the `MathlibExt.Dynamics.SimplicityConjectureWanted` namespace. Mathematical
statements are unchanged. Source: D. Cristofaro-Gardiner, V. Humilière, and S. Seyfaddini, `Proof of the simplicity conjecture`, Annals of Math, 199 (1) 2024. Statement taken from https://github.com/ImperialCollegeLondon/AnnalsChallenge (v1.0.0, e32eb14), AnnalsChallenge/AnnalsOfMathematics/2024-199-1-SimplicityConjecture.lean
-/

/-
Modification note (ATLAS): the adapted portions were moved to this module from the wanted library.
Their text is unchanged, except that the `theorem_wanted` is now a `theorem` with a proof. The proof
and its supporting declarations were written for ATLAS and adapt no other code.
-/
module

public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.Dynamics.FixedPoints.Support
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis

import Mathlib.Algebra.Group.MinimalAxioms
import Mathlib.Analysis.Complex.Isometry
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Real.Pi.Irrational
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.GroupTheory.Commutator.Basic
import Mathlib.GroupTheory.Subgroup.Simple
import Mathlib.LinearAlgebra.Matrix.Polynomial
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Probability.ConditionalProbability
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Group
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Separation.CompletelyRegular

/-!
# The simplicity conjecture

The group `Homeo` of the homeomorphisms of the closed unit disc that preserve the area and are
supported in the open disc is not simple (`theorem_1_2`).

The proof is derived here. It shows that the commutators do not generate the group. So a simple
group would be commutative, and an element of infinite order excludes this case.
-/

@[expose] public section

namespace MathlibExt.Dynamics.SimplicityConjectureWanted.SimplicityConjecture

open Function Homeomorph MeasureTheory

/-- `𝔻` is the closed unit disc in `ℝ²`. -/
notation "𝔻" => Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1

/-- `𝔻ᵒ` is the interior of `𝔻`. -/
notation "𝔻ᵒ" => Subtype.val ⁻¹' Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1

noncomputable instance : MeasureSpace 𝔻 := Measure.Subtype.measureSpace

/-- **Area-preserving homeomorphisms of the disc supported in the interior.** Let $\mathbb{D}$ be
the closed unit disc in $\mathbb{R}^2$ and let $\omega$ be the restriction of Lebesgue measure to
$\mathbb{D}$. $\mathrm{Homeo}_c(\mathbb{D}, \omega)$ is the subgroup of the group of
homeomorphisms of $\mathbb{D}$ consisting of the homeomorphisms $\phi$ that preserve $\omega$ and
whose support, the closure of $\{x \in \mathbb{D} : \phi(x) \neq x\}$, is contained in the open
unit disc. -/
def Homeo : Subgroup (𝔻 ≃ₜ 𝔻) where
  carrier := {ϕ | MeasurePreserving ϕ volume volume ∧ fixedSupport ϕ ⊆ 𝔻ᵒ}
  one_mem' := ⟨MeasurePreserving.id _, by simp [one_def, fixedSupport_def]⟩
  inv_mem' {ϕ} := .imp (.symm ϕ.toMeasurableEquiv)
    (by simp [inv_def, fixedSupport_def, ← coe_symm_toEquiv])
  mul_mem' {ϕ ψ} := fun ⟨hϕ1, hϕ2⟩ ⟨hψ1, hψ2⟩ ↦ ⟨hϕ1.comp hψ1, by
    rw [fixedSupport_def] at hϕ2 hψ2 ⊢
    have : fixedPoints ϕ ∩ fixedPoints ψ ⊆ fixedPoints (ϕ * ψ) := inter_subset_fixedPoints_comp
    grw [← this, Set.compl_inter, closure_union, hϕ2, hψ2, Set.union_self]⟩

end MathlibExt.Dynamics.SimplicityConjectureWanted.SimplicityConjecture

end

namespace MathlibExt.Dynamics.SimplicityConjectureWanted

-- Proof overview (derived here).
--
-- * Braid words. A configuration is a finite family of distinct points of the plane. A path of
--   configurations has a value in every group with generators that satisfy the braid relations:
--   when the left-to-right order of the points changes, points pass above or below each other, and
--   the value records these moves (`crossing`, `pathWord`). The values around a square of paths
--   agree (`pathWord_square`), and a path along which no point crosses one of finitely many
--   vertical lines has its value in the subgroup of the generators between the lines
--   (`crossing_mem`, `holonomy_mem`).
-- * The quasi-morphism. The complex reflections of the Temperley–Lieb representation at the angle
--   `π θ` satisfy the braid relations and preserve a Hermitian form. `ArgLift` is the group of the
--   isometries with a continuous choice of the argument of the automorphy factor on the frames of
--   positive subspaces of maximal dimension `i`. The argument at a fixed frame is a quasi-morphism
--   with defect at most `i π / 2`. The form is negative on blocks of `K` neighbouring points if
--   `K θ < 1`, so `i` is at most `n / K` for `n` points, and braids inside such blocks have bounded
--   values. For `θ = c / n` all bounds depend on `c` only (`exists_braidQuasi`).
-- * Homeomorphisms. A homeomorphism `a` of the plane supported in the unit disc is joined to the
--   identity by `t ↦ t a (t⁻¹ z)`. The value of `a` at a configuration is the value of the path of
--   its points (`isotopyWord`). Let two configurations have the same number of points in every
--   square of a fine grid, and let narrow vertical strips contain few of the points and few of
--   their images. Then the values of `a` at both differ by a bounded amount: the points move
--   inside the squares, and both they and their images do so in two stages that cross none of a
--   family of vertical lines (`two_stage`, `isotopyWord_compare`).
-- * Choice of points. For finitely many measurable sets there are arbitrarily large `n` and `n`
--   points such that each set contains about the right number of them and sets of the same area
--   contain the same number (`selection`). So for `m` given commutators of area-preserving
--   homeomorphisms there is a configuration at which their product has a value of at most `m + 1`
--   times a constant that depends on `c` only (`val_commutators`).
-- * Twists. One point that turns once around others gives a product of generators, and the values
--   of products of such turns can be bounded from below (`turn_full`, `twist_eval_bound`). It
--   follows that a twist by `T` full turns on a disc of radius `r`, for `c = 1.5 / r ^ 2`, has a
--   value of at least `|T|` minus a constant, so that the number of commutators it needs grows at
--   least linearly with `|T|` (`twist_bound`).
-- * Conclusion. Twists on discs that shrink to the centre, with fast growing numbers of turns,
--   can be composed over every set of natural numbers. If all these homeomorphisms were products of
--   commutators, two different sets would need the same number `m` of commutators and contain the
--   same numbers below `m`, because there are only countably many finite sets. The quotient of the
--   two homeomorphisms contradicts the bound for twists (`not_all_products`). So a simple group
--   would have to be commutative, which the powers of one twist exclude.

namespace BraidValue

/-! ### Braid words that change the left-to-right order -/

section

/-- Braid relations for the first `N - 1` generators. -/
private structure BraidRel {B : Type*} [Group B] (N : ℕ) (s : ℕ → B) : Prop where
  comm : ∀ i j, i + 2 ≤ j → j + 1 < N → s i * s j = s j * s i
  braid : ∀ i, i + 2 < N → s i * s (i + 1) * s i = s (i + 1) * s i * s (i + 1)

variable {B : Type*} [Group B] {N : ℕ} {s : ℕ → B}

/-- `rightWord s p k = s p * s (p+1) * ... * s (p+k-1)`. -/
private def rightWord (s : ℕ → B) (p k : ℕ) : B := ((List.range' p k).map s).prod

@[simp] private lemma rightWord_zero (p : ℕ) : rightWord s p 0 = 1 := by simp [rightWord]

private lemma rightWord_succ (p k : ℕ) : rightWord s p (k + 1) = rightWord s p k * s (p + k) := by
  simp [rightWord, List.range'_concat]

private lemma rightWord_comm_far (hs : BraidRel N s) {p k j : ℕ} (h : p + k + 1 ≤ j)
    (hj : j + 1 < N) :
    s j * rightWord s p k = rightWord s p k * s j := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [rightWord_succ, ← mul_assoc, ih (by omega), mul_assoc, mul_assoc,
      hs.comm (p + k) j (by omega) hj]

private lemma rightWord_shift (hs : BraidRel N s) {p k i : ℕ} (h1 : p ≤ i) (h2 : i + 1 < p + k)
    (h3 : p + k < N) : rightWord s p k * s i = s (i + 1) * rightWord s p k := by
  induction k with
  | zero => omega
  | succ k ih =>
    rcases Nat.lt_or_ge (i + 1) (p + k) with h | h
    · rw [rightWord_succ, mul_assoc, ← hs.comm i (p + k) (by omega) (by omega), ← mul_assoc,
        ih h (by omega), mul_assoc]
    · obtain rfl | ⟨k, rfl⟩ : k = 0 ∨ ∃ k', k = k' + 1 := by
        cases k <;> simp
      · omega
      · have e : i = p + k := by omega
        subst e
        rw [rightWord_succ, rightWord_succ, show p + (k + 1) = p + k + 1 by omega]
        calc rightWord s p k * s (p + k) * s (p + k + 1) * s (p + k)
            = rightWord s p k * (s (p + k) * s (p + k + 1) * s (p + k)) := by group
          _ = rightWord s p k * (s (p + k + 1) * s (p + k) * s (p + k + 1)) := by
              rw [hs.braid _ (by omega)]
          _ = (rightWord s p k * s (p + k + 1)) * s (p + k) * s (p + k + 1) := by group
          _ = _ := by
              rw [← rightWord_comm_far hs (by omega) (by omega)]; group

/-- Moving the point `p` and then the point `q` (`p < q`) to the end. -/
private lemma rightWord_rightWord (hs : BraidRel N s) {p k a : ℕ} (h : a < k) (h3 : p + k < N) :
    rightWord s p k * rightWord s (p + a) (k - 1 - a) = rightWord s (p + a + 1) (k - 1 - a) *
      rightWord s p k := by
  obtain ⟨m, hm⟩ : ∃ m, k - 1 - a = m := ⟨_, rfl⟩
  rw [hm]
  have hm' : m + a + 1 ≤ k := by omega
  clear hm
  induction m with
  | zero => simp
  | succ m ih =>
    rw [rightWord_succ, ← mul_assoc, ih (by omega), mul_assoc, rightWord_shift hs (by omega)
      (by omega) h3,
      rightWord_succ, mul_assoc, show p + a + 1 + m = p + a + m + 1 by omega]

variable {ι : Type*} [DecidableEq ι]

/-- The braid moving the points listed (from left to right) by `L` below the others to the far
right, in the order given by `H`. -/
private def sortWord (s : ℕ → B) : List ι → List ι → B
  | [], _ => 1
  | l :: H, L => rightWord s (L.idxOf l) (L.length - 1 - L.idxOf l) * sortWord s H (L.erase l)

private lemma sortWord_comm (hs : BraidRel N s) (H : List ι) : ∀ (L : List ι) {j : ℕ}, L.length ≤
    j →
    j + 1 < N → s j * sortWord s H L = sortWord s H L * s j := by
  induction H with
  | nil => intro L j _ _; simp [sortWord]
  | cons l H ih =>
    intro L j h1 h2
    rw [sortWord, ← mul_assoc]
    rcases Nat.eq_zero_or_pos L.length with h0 | h0
    · rw [List.length_eq_zero_iff] at h0
      subst h0
      simp only [List.idxOf_nil, List.length_nil, Nat.zero_sub, rightWord_zero, mul_one, one_mul]
      exact ih _ (by simp) h2
    · by_cases hl : l ∈ L
      · have := List.idxOf_lt_length_of_mem hl
        rw [rightWord_comm_far hs (by omega) h2, mul_assoc, ih _ (by
          rw [List.length_erase_of_mem hl]; omega) h2, mul_assoc]
      · rw [List.erase_of_not_mem hl, List.idxOf_eq_length hl,
          show L.length - 1 - L.length = 0 by omega]
        simp only [rightWord_zero, mul_one, one_mul]
        exact ih _ h1 h2

private lemma sortWord_swap (hs : BraidRel N s) (A D E H : List ι) (l m : ι)
    (hnd : (A ++ l :: (D ++ m :: E)).Nodup) (hN : (A ++ l :: (D ++ m :: E)).length ≤ N) :
    sortWord s (l :: m :: H) (A ++ l :: (D ++ m :: E)) =
      sortWord s (m :: l :: H) (A ++ l :: (D ++ m :: E)) *
        s ((A ++ l :: (D ++ m :: E)).length - 2) := by
  have hlA : l ∉ A := by
    intro h
    exact (List.nodup_append.1 hnd).2.2 l h l (by simp) rfl
  have hmA : m ∉ A := by
    intro h
    exact (List.nodup_append.1 hnd).2.2 m h m (by simp) rfl
  have hnd2 := (List.nodup_append.1 hnd).2.1
  have hlm : l ≠ m := by
    rintro rfl
    simp at hnd2
  have hmD : m ∉ D := by
    intro h
    exact (List.nodup_append.1 (List.nodup_cons.1 hnd2).2).2.2 m h m (by simp) rfl
  have hlD : l ∉ D := by
    intro h
    exact (List.nodup_cons.1 hnd2).1 (by simp [h])
  have e1 : (A ++ l :: (D ++ m :: E)).idxOf l = A.length := by
    rw [List.idxOf_append_of_notMem hlA]; simp
  have e2 : (A ++ l :: (D ++ m :: E)).idxOf m = A.length + D.length + 1 := by
    rw [List.idxOf_append_of_notMem hmA, List.idxOf_cons_ne _ hlm,
      List.idxOf_append_of_notMem hmD]; simp; omega
  have e3 : (A ++ l :: (D ++ m :: E)).erase l = A ++ (D ++ m :: E) := by
    rw [List.erase_append_right _ hlA]; simp
  have e4 : (A ++ l :: (D ++ m :: E)).erase m = A ++ l :: (D ++ E) := by
    rw [List.erase_append_right _ hmA, List.erase_cons_tail (by simpa using hlm),
      List.erase_append_right _ hmD]; simp
  have e5 : (A ++ (D ++ m :: E)).idxOf m = A.length + D.length := by
    rw [List.idxOf_append_of_notMem hmA, List.idxOf_append_of_notMem hmD]; simp
  have e6 : (A ++ l :: (D ++ E)).idxOf l = A.length := by
    rw [List.idxOf_append_of_notMem hlA]; simp
  have e7 : (A ++ (D ++ m :: E)).erase m = A ++ (D ++ E) := by
    rw [List.erase_append_right _ hmA, List.erase_append_right _ hmD]; simp
  have e8 : (A ++ l :: (D ++ E)).erase l = A ++ (D ++ E) := by
    rw [List.erase_append_right _ hlA]; simp
  simp only [sortWord, e1, e2, e3, e4, e5, e6, e7, e8]
  have hc := sortWord_comm hs H (A ++ (D ++ E)) (j := (A ++ l :: (D ++ m :: E)).length - 2)
    (by simp; omega) (by simp at hN ⊢; omega)
  simp only [List.length_append, List.length_cons] at hN hc ⊢
  rw [mul_assoc, mul_assoc, ← hc, ← mul_assoc, ← mul_assoc, ← mul_assoc]
  congr 1
  have key := rightWord_rightWord hs (p := A.length) (k := D.length + E.length + 1) (a := D.length)
    (by omega)
    (by omega)
  have a1 : A.length + (D.length + (E.length + 1) + 1) - 1 - A.length =
    D.length + E.length + 1 := by omega
  have a2 : A.length + (D.length + (E.length + 1)) - 1 - (A.length + D.length) =
    D.length + E.length + 1 - 1 - D.length := by omega
  have a3 : A.length + (D.length + (E.length + 1) + 1) - 1 - (A.length + D.length + 1) =
    D.length + E.length + 1 - 1 - D.length := by omega
  have a4 : A.length + (D.length + E.length + 1) - 1 - A.length = D.length + E.length := by omega
  have a5 : A.length + (D.length + (E.length + 1) + 1) - 2 = A.length + (D.length + E.length) := by
    omega
  rw [a1, a2, a3, a4, a5, key, rightWord_succ, mul_assoc]

end

section

variable {B : Type*} [Group B] {N : ℕ} {s : ℕ → B}
variable {ι : Type*} [DecidableEq ι]

omit [DecidableEq ι] in
private lemma split_two {L : List ι} {l m : ι} (hl : l ∈ L) (hm : m ∈ L) (hlm : l ≠ m) :
    (∃ A D E, L = A ++ l :: (D ++ m :: E)) ∨ (∃ A D E, L = A ++ m :: (D ++ l :: E)) := by
  obtain ⟨A, F, rfl⟩ := List.append_of_mem hl
  rcases List.mem_append.1 hm with h | h
  · obtain ⟨A1, A2, rfl⟩ := List.append_of_mem h
    exact Or.inr ⟨A1, A2, F, by simp⟩
  · rcases List.mem_cons.1 h with h | h
    · exact absurd h.symm hlm
    · obtain ⟨A1, A2, rfl⟩ := List.append_of_mem h
      exact Or.inl ⟨A, A1, A2, rfl⟩

omit [DecidableEq ι] in
private lemma split_of_rel {L : List ι} {l m : ι} (hl : l ∈ L) (hm : m ∈ L) (hlm : l ≠ m)
    {R : ι → ι → Prop} (hR : ∀ a b, R a b → ¬ R b a) (hL : L.Pairwise R) (h : R l m) :
    ∃ A D E, L = A ++ l :: (D ++ m :: E) := by
  rcases split_two hl hm hlm with h' | ⟨A, D, E, rfl⟩
  · exact h'
  · have h2 := (List.pairwise_append.1 hL).2.1
    have h3 := (List.pairwise_cons.1 h2).1 l (by simp)
    exact absurd h (hR _ _ h3)

omit [DecidableEq ι] in
private lemma rel_total {L : List ι} {l m : ι} (hl : l ∈ L) (hm : m ∈ L) (hlm : l ≠ m)
    {R : ι → ι → Prop} (hL : L.Pairwise R) : R l m ∨ R m l := by
  rcases split_two hl hm hlm with ⟨A, D, E, rfl⟩ | ⟨A, D, E, rfl⟩
  · exact Or.inl ((List.pairwise_cons.1 (List.pairwise_append.1 hL).2.1).1 m (by simp))
  · exact Or.inr ((List.pairwise_cons.1 (List.pairwise_append.1 hL).2.1).1 l (by simp))

/-- The braid from the left-to-right order `L` to the order `L'`, for heights in the order `H`. -/
private def swapWord (s : ℕ → B) (H L L' : List ι) : B := sortWord s H L * (sortWord s H L')⁻¹

private lemma swapWord_mul (H L L' L'' : List ι) : swapWord s H L L' * swapWord s H L' L'' =
    swapWord s H L L'' := by
  simp [swapWord]

private lemma swapWord_self (H L : List ι) : swapWord s H L L = 1 := by simp [swapWord]

private lemma swapWord_cons (l : ι)
    {H H' L L' : List ι} (h : swapWord s H (L.erase l) (L'.erase l) =
    swapWord s H' (L.erase l) (L'.erase l)) : swapWord s (l :: H) L L' = swapWord s (l :: H')
      L L' := by
  simp only [swapWord, sortWord] at h ⊢
  rw [mul_inv_rev, mul_inv_rev]
  calc _ = rightWord s (L.idxOf l) (L.length - 1 - L.idxOf l) *
        (sortWord s H (L.erase l) * (sortWord s H (L'.erase l))⁻¹) *
          (rightWord s (L'.idxOf l) (L'.length - 1 - L'.idxOf l))⁻¹ := by group
    _ = _ := by rw [h]; group

private lemma swapWord_swap (hs : BraidRel N s) {L L' : List ι} (H : List ι) {l m : ι} (hlm : l ≠ m)
    (hp : L.Perm L') (hnd : L.Nodup) (hN : L.length ≤ N) (hl : l ∈ L) (hm : m ∈ L)
    {R R' : ι → ι → Prop} (hR : ∀ a b, R a b → ¬ R b a) (hR' : ∀ a b, R' a b → ¬ R' b a)
    (hL : L.Pairwise R) (hL' : L'.Pairwise R') (h : R l m ↔ R' l m) :
    swapWord s (l :: m :: H) L L' = swapWord s (m :: l :: H) L L' := by
  have hl' : l ∈ L' := hp.mem_iff.1 hl
  have hm' : m ∈ L' := hp.mem_iff.1 hm
  have hnd' : L'.Nodup := hp.nodup_iff.1 hnd
  have hlen : L'.length = L.length := hp.length_eq.symm
  rcases rel_total hl hm hlm hL with h1 | h1
  · obtain ⟨A, D, E, hE⟩ := split_of_rel hl hm hlm hR hL h1
    obtain ⟨A', D', E', hE'⟩ := split_of_rel hl' hm' hlm hR' hL' (h.1 h1)
    have e1 := sortWord_swap hs A D E H l m (hE ▸ hnd) (hE ▸ hN)
    have e2 := sortWord_swap hs A' D' E' H l m (hE' ▸ hnd') (by rw [← hE', hlen]; exact hN)
    rw [← hE] at e1
    rw [← hE'] at e2
    simp only [swapWord]
    rw [e1, e2, hlen]; group
  · have h2 : R' m l := by
      rcases rel_total hl' hm' hlm hL' with h3 | h3
      · exact absurd h1 (hR _ _ (h.2 h3))
      · exact h3
    obtain ⟨A, D, E, hE⟩ := split_of_rel hm hl hlm.symm hR hL h1
    obtain ⟨A', D', E', hE'⟩ := split_of_rel hm' hl' hlm.symm hR' hL' h2
    have e1 := sortWord_swap hs A D E H m l (hE ▸ hnd) (hE ▸ hN)
    have e2 := sortWord_swap hs A' D' E' H m l (hE' ▸ hnd') (by rw [← hE', hlen]; exact hN)
    rw [← hE] at e1
    rw [← hE'] at e2
    simp only [swapWord]
    rw [e1, e2, hlen]; group

private lemma swapWord_front (hs : BraidRel N s) {R R' : ι → ι → Prop} (hR : ∀ a b, R a b → ¬ R b a)
    (hR' : ∀ a b, R' a b → ¬ R' b a) (l : ι) (D : List ι) (A : List ι) :
    ∀ (L L' : List ι), L.Perm L' → L.Nodup → L.length ≤ N → l ∈ L → (∀ a ∈ A, a ∈ L) →
    (A ++ l :: D).Nodup → L.Pairwise R → L'.Pairwise R' → (∀ a ∈ A, (R a l ↔ R' a l)) →
    swapWord s (A ++ l :: D) L L' = swapWord s (l :: (A ++ D)) L L' := by
  induction A with
  | nil => intros; rfl
  | cons a A ih =>
    intro L L' hp hnd hN hl hA hnd2 hL hL' h
    have hal : a ≠ l := by
      rintro rfl
      simp at hnd2
    have ha : a ∈ L := hA a (by simp)
    have hnd3 := (List.nodup_cons.1 hnd2)
    rw [List.cons_append, swapWord_cons a (ih (L.erase a) (L'.erase a) (hp.erase a) (hnd.erase a)
      (by rw [List.length_erase_of_mem ha]; omega) ((List.mem_erase_of_ne hal.symm).2 hl)
      (fun b hb => (List.mem_erase_of_ne (by
        rintro rfl
        exact hnd3.1 (by simp [hb]))).2 (hA b (by simp [hb]))) hnd3.2
      (hL.sublist List.erase_sublist) (hL'.sublist List.erase_sublist)
      (fun b hb => h b (by simp [hb])))]
    exact swapWord_swap hs (A ++ D) hal hp hnd hN ha hl hR hR' hL hL' (h a (by simp))

/-- The braid does not depend on the heights of the pairs whose left-to-right order is the same
in `L` and `L'`. -/
private lemma swapWord_congr (hs : BraidRel N s)
    {R R' Q Q' : ι → ι → Prop} (hR : ∀ a b, R a b → ¬ R b a)
    (hR' : ∀ a b, R' a b → ¬ R' b a) (hQ' : ∀ a b, Q' a b → ¬ Q' b a) (H' : List ι) :
    ∀ (H L L' : List ι), L.Perm L' → L.Nodup → L.length ≤ N → H.Perm L → H'.Perm L →
    L.Pairwise R → L'.Pairwise R' → H.Pairwise Q → H'.Pairwise Q' →
    (∀ a ∈ L, ∀ b ∈ L, a ≠ b → ((Q a b ↔ Q' a b) ∨ (R a b ↔ R' a b))) →
    swapWord s H L L' = swapWord s H' L L' := by
  induction H' with
  | nil =>
    intro H L L' _ _ _ h1 h2 _ _ _ _ _
    have : L = [] := h2.symm.eq_nil
    subst this
    rw [h1.eq_nil]
  | cons l H' ih =>
    intro H L L' hp hnd hN h1 h2 hL hL' hH hH' h
    have hlL : l ∈ L := h2.mem_iff.1 (by simp)
    have hlH : l ∈ H := h1.mem_iff.2 hlL
    obtain ⟨A, D, rfl⟩ := List.append_of_mem hlH
    have hndH : (A ++ l :: D).Nodup := h1.nodup_iff.2 hnd
    have hAl : ∀ a ∈ A, a ≠ l := by
      rintro a ha rfl
      exact (List.nodup_append.1 hndH).2.2 a ha a (by simp) rfl
    have hAL : ∀ a ∈ A, a ∈ L := fun a ha => h1.mem_iff.1 (by simp [ha])
    rw [swapWord_front hs hR hR' l D A L L' hp hnd hN hlL hAL hndH hL hL' ?_]
    · refine swapWord_cons l (ih (A ++ D) (L.erase l) (L'.erase l) (hp.erase l) (hnd.erase l)
        ?_ ?_ ?_
        (hL.sublist List.erase_sublist) (hL'.sublist List.erase_sublist) (hH.sublist (by simp))
        (List.pairwise_cons.1 hH').2 ?_)
      · rw [List.length_erase_of_mem hlL]; omega
      · have := (h1.erase l)
        rwa [List.erase_append_right _ (fun hh => hAl l hh rfl), List.erase_cons_head] at this
      · have := (h2.erase l)
        rwa [List.erase_cons_head] at this
      · intro a ha b hb hab
        exact h a (List.mem_of_mem_erase ha) b (List.mem_of_mem_erase hb) hab
    · intro a ha
      rcases h a (hAL a ha) l hlL (hAl a ha) with h3 | h3
      · have q1 : Q a l := (List.pairwise_append.1 hH).2.2 a ha l (by simp)
        have q2 : Q' l a := by
          have : a ∈ H' := by
            have := h2.mem_iff.2 (hAL a ha)
            rcases List.mem_cons.1 this with h4 | h4
            · exact absurd h4 (hAl a ha)
            · exact h4
          exact (List.pairwise_cons.1 hH').1 a this
        exact absurd (h3.1 q1) (hQ' _ _ q2)
      · exact h3

end

section

variable {B : Type*} [Group B] {N : ℕ} {s : ℕ → B}
variable {ι : Type*} [DecidableEq ι]

/-- Generators inside the blocks of the sequence `b`. -/
private def blockGen (s : ℕ → B) (b : List ℕ) : Set B :=
  {g | ∃ k v, b[k]? = some v ∧ b[k + 1]? = some v ∧ g = s k}

omit [Group B] in
private lemma blockGen_append (b : List ℕ) (v : ℕ) : blockGen s b ⊆ blockGen s (b ++ [v]) := by
  rintro g ⟨k, w, h1, h2, rfl⟩
  obtain ⟨h3, -⟩ := List.getElem?_eq_some_iff.1 h1
  obtain ⟨h4, -⟩ := List.getElem?_eq_some_iff.1 h2
  exact ⟨k, w, by rw [List.getElem?_append_left h3, h1],
    by rw [List.getElem?_append_left h4, h2], rfl⟩

private lemma sortWord_mem_closure (blk : ι → ℕ) (H : List ι) : ∀ (L : List ι), H.Perm L → L.Nodup →
    L.Pairwise (fun a b => blk a ≤ blk b) → H.Pairwise (fun a b => blk b ≤ blk a) →
    sortWord s H L ∈ Subgroup.closure (blockGen s (L.map blk)) := by
  induction H with
  | nil => intro L _ _ _ _; exact one_mem _
  | cons l H ih =>
    intro L hp hnd hL hH
    have hlL : l ∈ L := hp.mem_iff.1 (by simp)
    obtain ⟨A, D, rfl⟩ := List.append_of_mem hlL
    have hlA : l ∉ A := by
      intro h
      exact (List.nodup_append.1 hnd).2.2 l h l (by simp) rfl
    have hD : ∀ d ∈ D, blk d = blk l := by
      intro d hd
      refine le_antisymm ?_ ?_
      · have hdl : d ≠ l := by
          rintro rfl
          have := (List.nodup_append.1 hnd).2.1
          exact (List.nodup_cons.1 this).1 hd
        have : d ∈ l :: H := hp.mem_iff.2 (by simp [hd])
        rcases List.mem_cons.1 this with h | h
        · exact absurd h hdl
        · exact (List.pairwise_cons.1 hH).1 d h
      · exact (List.pairwise_cons.1 (List.pairwise_append.1 hL).2.1).1 d hd
    have hmD : D.map blk = List.replicate D.length (blk l) := by
      rw [List.eq_replicate_iff]
      refine ⟨by simp, ?_⟩
      intro b hb
      obtain ⟨d, hd, rfl⟩ := List.mem_map.1 hb
      exact hD d hd
    have hmL : (A ++ l :: D).map blk = (A ++ D).map blk ++ [blk l] := by
      simp only [List.map_append, List.map_cons, hmD, List.append_assoc]
      congr 1
      rw [← List.replicate_succ, List.replicate_succ']
    have he : (A ++ l :: D).erase l = A ++ D := by
      rw [List.erase_append_right _ hlA]; simp
    have hi : (A ++ l :: D).idxOf l = A.length := by
      rw [List.idxOf_append_of_notMem hlA]; simp
    rw [sortWord, he, hi]
    refine mul_mem ?_ ?_
    · refine Subgroup.list_prod_mem _ ?_
      intro g hg
      obtain ⟨k, hk, rfl⟩ := List.mem_map.1 hg
      rw [List.mem_range'_1] at hk
      simp only [List.length_append, List.length_cons] at hk
      apply Subgroup.subset_closure
      have hform : (A ++ l :: D).map blk = A.map blk ++ List.replicate (D.length + 1) (blk l) := by
        rw [List.map_append, List.map_cons, hmD, ← List.replicate_succ]
      refine ⟨k, blk l, ?_, ?_, rfl⟩
      · rw [hform, List.getElem?_append_right (by simpa using hk.1), List.getElem?_replicate]
        simp; omega
      · rw [hform, List.getElem?_append_right (by simp; omega), List.getElem?_replicate]
        simp; omega
    · have := ih (A ++ D) (by
        have := hp.erase l
        rwa [List.erase_cons_head, he] at this) (hnd.sublist (by simp))
        (hL.sublist (by simp)) (List.pairwise_cons.1 hH).2
      refine Subgroup.closure_mono ?_ this
      rw [hmL]
      exact blockGen_append _ _

section sortBy

variable [Fintype ι] {α β : Type*} [LinearOrder α] [LinearOrder β]

/-- The labels sorted by the key `f`. -/
private noncomputable def sortBy (f : ι → α) : List ι :=
  Finset.univ.toList.insertionSort (fun a b => f a ≤ f b)

omit [DecidableEq ι] in
private lemma sortBy_perm (f : ι → α) : (sortBy f).Perm Finset.univ.toList :=
  List.perm_insertionSort _ _

omit [DecidableEq ι] in
private lemma sortBy_nodup (f : ι → α) : (sortBy f).Nodup :=
  (sortBy_perm f).nodup_iff.2 (Finset.nodup_toList _)

omit [DecidableEq ι] in
private lemma sortBy_length (f : ι → α) : (sortBy f).length = Fintype.card ι := by
  rw [(sortBy_perm f).length_eq]; simp

omit [DecidableEq ι] in
private lemma mem_sortBy (f : ι → α) (a : ι) : a ∈ sortBy f := (sortBy_perm f).mem_iff.2 (by simp)

omit [DecidableEq ι] in
private lemma sortBy_perm_srt (f : ι → α) (g : ι → β) : (sortBy f).Perm (sortBy g) :=
  (sortBy_perm f).trans (sortBy_perm g).symm

omit [DecidableEq ι] in
private lemma sortBy_le (f : ι → α) : (sortBy f).Pairwise (fun a b => f a ≤ f b) := by
  have : Std.Total (fun a b : ι => f a ≤ f b) := ⟨fun a b => le_total _ _⟩
  have : IsTrans ι (fun a b : ι => f a ≤ f b) := ⟨fun a b c h1 h2 => le_trans h1 h2⟩
  exact List.pairwise_insertionSort _ _

omit [DecidableEq ι] in
private lemma sortBy_lt {f : ι → α} (hf : Function.Injective f) :
    (sortBy f).Pairwise (fun a b => f a < f b) := by
  have h1 := sortBy_le f
  have h2 := sortBy_nodup f
  refine (h1.and h2).imp ?_
  rintro a b ⟨h3, h4⟩
  exact lt_of_le_of_ne h3 (fun h => h4 (hf h))

end sortBy

end

/-! ### Values of paths -/

section

open Set

variable {X B : Type*} [Group B]

/-- `c` is multiplicative on `U`. -/
private def MulOn (c : X → X → B) (U : Set X) : Prop :=
  ∀ x ∈ U, ∀ y ∈ U, ∀ z ∈ U, c x y * c y z = c x z

private lemma MulOn.mono {c : X → X → B} {U V : Set X} (h : MulOn c V) (hUV : U ⊆ V) : MulOn c U :=
  fun x hx y hy z hz => h x (hUV hx) y (hUV hy) z (hUV hz)

private lemma MulOn.self {c : X → X → B} {U : Set X} (h : MulOn c U) {x : X} (hx : x ∈ U) :
    c x x = 1 := by
  have := h x hx x hx x hx
  simpa using this

/-- Product of the transitions along the subdivision of `[0,1]` in `N` equal parts. -/
private noncomputable def partialWord (c : X → X → B) (p : ℝ → X) (N : ℕ) : B :=
  ((List.range N).map (fun j : ℕ => c (p (j / N)) (p ((j + 1) / N)))).prod

/-- The subdivision in `N` parts is fine enough. -/
private def Fine (c : X → X → B) (p : ℝ → X) (N : ℕ) : Prop :=
  ∀ j < N, ∃ U, MulOn c U ∧ ∀ t ∈ Icc ((j : ℝ) / N) ((j + 1) / N), p t ∈ U

private lemma prod_range_telescope {c : X → X → B} {U : Set X} (h : MulOn c U) (q : ℕ → X) (M : ℕ)
    (hq : ∀ j ≤ M, q j ∈ U) :
    ((List.range M).map (fun j => c (q j) (q (j + 1)))).prod = c (q 0) (q M) := by
  induction M with
  | zero => simp [h.self (hq 0 le_rfl)]
  | succ M ih =>
    rw [List.range_succ, List.map_append, List.prod_append, ih (fun j hj => hq j (by omega))]
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
    exact h _ (hq 0 (by omega)) _ (hq M (by omega)) _ (hq (M + 1) le_rfl)

private lemma prod_range_mul (f : ℕ → B) (N M : ℕ) :
    ((List.range (N * M)).map f).prod =
      ((List.range N).map (fun j => ((List.range M).map (fun i => f (j * M + i))).prod)).prod := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Nat.succ_mul, List.range_add, List.map_append, List.prod_append, ih, List.range_succ,
      List.map_append, List.prod_append]
    simp [Function.comp_def]

private lemma partialWord_refine {c : X → X → B} {p : ℝ → X} {N M : ℕ} (hM : 0 < M) (h : Fine c p N)
    :
    partialWord c p (N * M) = partialWord c p N := by
  rw [partialWord, prod_range_mul, partialWord]
  congr 1
  refine List.map_congr_left ?_
  intro j hj
  rw [List.mem_range] at hj
  obtain ⟨U, hU, hp⟩ := h j hj
  have hN : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hM' : (0 : ℝ) < M := by exact_mod_cast hM
  have key := prod_range_telescope hU (fun i : ℕ => p ((j * M + i : ℝ) / (N * M))) M (by
    intro i hi
    apply hp
    have hi' : (i : ℝ) ≤ M := by exact_mod_cast hi
    constructor
    · rw [div_le_div_iff₀ hN (by positivity)]
      have : (0 : ℝ) ≤ i := by positivity
      nlinarith [mul_nonneg this hN.le]
    · rw [div_le_div_iff₀ (by positivity) hN]
      nlinarith [mul_nonneg (sub_nonneg.2 hi') hN.le])
  have e1 : ((j : ℝ) * M + (0 : ℕ)) / (N * M) = j / N := by
    push_cast; field_simp; simp
  have e2 : ((j : ℝ) * M + (M : ℕ)) / (N * M) = (j + 1) / N := by
    field_simp
  simp only [e1, e2] at key
  rw [← key]
  congr 1
  refine List.map_congr_left ?_
  intro i _
  push_cast
  congr 2
  ring_nf

private lemma partialWord_eq {c : X → X → B} {p : ℝ → X} {N M : ℕ} (hN : 0 < N) (hM : 0 < M)
    (h : Fine c p N) (h' : Fine c p M) : partialWord c p N = partialWord c p M := by
  rw [← partialWord_refine hM h, ← partialWord_refine hN h', mul_comm]

variable [TopologicalSpace X]

private lemma exists_fine {c : X → X → B} (hc : ∀ x, ∃ U ∈ nhds x, MulOn c U) {p : ℝ → X}
    (hp : ContinuousOn p (Icc 0 1)) : ∃ N0 : ℕ, ∀ N ≥ N0, Fine c p N := by
  have h1 : ∀ t ∈ Icc (0 : ℝ) 1, ∃ V ∈ nhdsWithin t (Icc 0 1), MulOn c (p '' V) := by
    intro t ht
    obtain ⟨U, hU, hU2⟩ := hc (p t)
    exact ⟨p ⁻¹' U, hp t ht hU, hU2.mono (image_preimage_subset _ _)⟩
  choose! V hV hV2 using h1
  have h2 : ∀ t ∈ Icc (0 : ℝ) 1, ∃ O, IsOpen O ∧ t ∈ O ∧ O ∩ Icc 0 1 ⊆ V t := by
    intro t ht
    obtain ⟨O, hO, h3, h4⟩ := mem_nhdsWithin.1 (hV t ht)
    exact ⟨O, hO, h3, h4⟩
  choose! O hO htO hOV using h2
  obtain ⟨δ, hδ, h5⟩ := lebesgue_number_lemma_of_metric (s := Icc (0 : ℝ) 1)
    (c := fun t : Icc (0 : ℝ) 1 => O t) isCompact_Icc (fun t => hO t t.2)
    (fun t ht => mem_iUnion.2 ⟨⟨t, ht⟩, htO t ht⟩)
  obtain ⟨N0, hN0⟩ := exists_nat_gt (1 / δ)
  refine ⟨N0, fun N hN j hj => ?_⟩
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hlt : 1 / (N : ℝ) < δ := by
    rw [div_lt_iff₀ hNpos]
    rw [div_lt_iff₀ hδ] at hN0
    have : (N0 : ℝ) ≤ N := by exact_mod_cast hN
    nlinarith
  have hj1 : (j : ℝ) + 1 ≤ N := by exact_mod_cast hj
  have hsub : ∀ t ∈ Icc ((j : ℝ) / N) ((j + 1) / N), t ∈ Icc (0 : ℝ) 1 := by
    intro t ht
    refine ⟨le_trans (by positivity) ht.1, ht.2.trans ?_⟩
    rw [div_le_one hNpos]; exact hj1
  obtain ⟨i, hi⟩ := h5 ((j : ℝ) / N) (hsub _ ⟨le_rfl, by gcongr; linarith⟩)
  refine ⟨p '' V i, hV2 i i.2, fun t ht => ⟨t, hOV i i.2 ⟨hi ?_, hsub t ht⟩, rfl⟩⟩
  rw [Metric.mem_ball, Real.dist_eq, abs_lt]
  have : ((j : ℝ) + 1) / N = j / N + 1 / N := by ring
  constructor
  · linarith [ht.1]
  · linarith [ht.2]

/-- The holonomy of a path. -/
private noncomputable def holonomy (c : X → X → B) (p : ℝ → X) : B := by
  classical
  exact if h : ∃ N : ℕ, 0 < N ∧ Fine c p N then partialWord c p h.choose else 1

omit [TopologicalSpace X] in
private lemma holonomy_eq {c : X → X → B} {p : ℝ → X} {N : ℕ} (hN : 0 < N) (h : Fine c p N) :
    holonomy c p = partialWord c p N := by
  classical
  have h' : ∃ N : ℕ, 0 < N ∧ Fine c p N := ⟨N, hN, h⟩
  rw [holonomy, dite_eq_left h']
  exact partialWord_eq h'.choose_spec.1 hN h'.choose_spec.2 h

omit [TopologicalSpace X] in
private lemma partialWord_mem {c : X → X → B} {p : ℝ → X} (S : Subgroup B)
    (h : ∀ t ∈ Icc (0 : ℝ) 1, ∀ t' ∈ Icc (0 : ℝ) 1, c (p t) (p t') ∈ S) (N : ℕ) :
    partialWord c p N ∈ S := by
  refine Subgroup.list_prod_mem _ ?_
  intro g hg
  obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hg
  rw [List.mem_range] at hj
  have hN : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have h1 : (j : ℝ) + 1 ≤ N := by exact_mod_cast hj
  refine h _ ⟨by positivity, ?_⟩ _ ⟨by positivity, ?_⟩
  · rw [div_le_one hN]; linarith
  · rw [div_le_one hN]; exact h1

omit [TopologicalSpace X] in
private lemma holonomy_mem {c : X → X → B} {p : ℝ → X} (S : Subgroup B)
    (h : ∀ t ∈ Icc (0 : ℝ) 1, ∀ t' ∈ Icc (0 : ℝ) 1, c (p t) (p t') ∈ S) :
    holonomy c p ∈ S := by
  classical
  rw [holonomy]
  split_ifs with h1
  · exact partialWord_mem S h _
  · exact one_mem S

omit [TopologicalSpace X] in
/-- The holonomy of a path that stays in a set where `c` is multiplicative. -/
private lemma holonomy_of_mulOn {c : X → X → B} {p : ℝ → X} {U : Set X} (hU : MulOn c U)
    (h : ∀ t ∈ Icc (0 : ℝ) 1, p t ∈ U) : holonomy c p = c (p 0) (p 1) := by
  have : Fine c p 1 := by
    intro j hj
    obtain rfl : j = 0 := by omega
    exact ⟨U, hU, fun t ht => h t (by simpa using ht)⟩
  rw [holonomy_eq one_pos this]
  simp [partialWord]

omit [TopologicalSpace X] in
private lemma grid_row {c : X → X → B} (q : ℕ → ℕ → X) {N : ℕ} {j : ℕ}
    (h : ∀ i < N, ∃ U, MulOn c U ∧ q i j ∈ U ∧ q (i + 1) j ∈ U ∧ q i (j + 1) ∈ U ∧
      q (i + 1) (j + 1) ∈ U) (M : ℕ) (hM : M ≤ N) :
    ((List.range M).map (fun i => c (q i j) (q (i + 1) j))).prod * c (q M j) (q M (j + 1)) =
      c (q 0 j) (q 0 (j + 1)) *
        ((List.range M).map (fun i => c (q i (j + 1)) (q (i + 1) (j + 1)))).prod := by
  induction M with
  | zero => simp
  | succ M ih =>
    obtain ⟨U, hU, h1, h2, h3, h4⟩ := h M (by omega)
    rw [List.range_succ, List.map_append, List.prod_append, List.map_append, List.prod_append,
      ← mul_assoc, ← ih (by omega)]
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
    rw [mul_assoc, mul_assoc, hU _ h1 _ h2 _ h4, hU _ h1 _ h3 _ h4]

omit [TopologicalSpace X] in
private lemma grid_all {c : X → X → B} (q : ℕ → ℕ → X) {N : ℕ}
    (h : ∀ i < N, ∀ j < N, ∃ U, MulOn c U ∧ q i j ∈ U ∧ q (i + 1) j ∈ U ∧ q i (j + 1) ∈ U ∧
      q (i + 1) (j + 1) ∈ U) (M : ℕ) (hM : M ≤ N) :
    ((List.range N).map (fun i => c (q i 0) (q (i + 1) 0))).prod *
      ((List.range M).map (fun j => c (q N j) (q N (j + 1)))).prod =
    ((List.range M).map (fun j => c (q 0 j) (q 0 (j + 1)))).prod *
      ((List.range N).map (fun i => c (q i M) (q (i + 1) M))).prod := by
  induction M with
  | zero => simp
  | succ M ih =>
    have := grid_row q (N := N) (j := M) (fun i hi => h i hi M (by omega)) N le_rfl
    rw [List.range_succ, List.map_append, List.prod_append, List.map_append, List.prod_append,
      ← mul_assoc, ih (by omega)]
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
    rw [mul_assoc, this, mul_assoc]

/-- The holonomy around a square is trivial. -/
private lemma holonomy_square {c : X → X → B} (hc : ∀ x, ∃ U ∈ nhds x, MulOn c U) {F : ℝ → ℝ → X}
    (hF : ContinuousOn (fun q : ℝ × ℝ => F q.1 q.2) (Icc 0 1 ×ˢ Icc 0 1)) :
    holonomy c (fun t => F t 0) * holonomy c (fun r => F 1 r) =
      holonomy c (fun r => F 0 r) * holonomy c (fun t => F t 1) := by
  have hK : IsCompact (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) := isCompact_Icc.prod isCompact_Icc
  have h1 : ∀ t ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, ∃ O : Set (ℝ × ℝ), IsOpen O ∧ t ∈ O ∧
      MulOn c ((fun q : ℝ × ℝ => F q.1 q.2) '' (O ∩ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1)) := by
    intro t ht
    obtain ⟨U, hU, hU2⟩ := hc (F t.1 t.2)
    obtain ⟨O, hO, h3, h4⟩ := mem_nhdsWithin.1 (hF t ht hU)
    refine ⟨O, hO, h3, hU2.mono ?_⟩
    rintro _ ⟨q, hq, rfl⟩
    exact h4 hq
  choose! O hO htO hOV using h1
  obtain ⟨δ, hδ, h5⟩ := lebesgue_number_lemma_of_metric (s := Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1)
    (c := fun t : ↥(Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) => O t) hK (fun t => hO t t.2)
    (fun t ht => mem_iUnion.2 ⟨⟨t, ht⟩, htO t ht⟩)
  have cont : ∀ f : ℝ → ℝ × ℝ, Continuous f → (∀ t ∈ Icc (0 : ℝ) 1, f t ∈
      Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) → ∃ N0 : ℕ, ∀ N ≥ N0,
      Fine c (fun t => F (f t).1 (f t).2) N := by
    intro f hf hf2
    exact exists_fine hc (hF.comp hf.continuousOn hf2)
  obtain ⟨N1, hN1⟩ := cont (fun t => (t, 0)) (by fun_prop) (fun t ht => ⟨ht, by simp⟩)
  obtain ⟨N2, hN2⟩ := cont (fun t => (1, t)) (by fun_prop) (fun t ht => ⟨by simp, ht⟩)
  obtain ⟨N3, hN3⟩ := cont (fun t => (0, t)) (by fun_prop) (fun t ht => ⟨by simp, ht⟩)
  obtain ⟨N4, hN4⟩ := cont (fun t => (t, 1)) (by fun_prop) (fun t ht => ⟨ht, by simp⟩)
  obtain ⟨N0, hN0⟩ := exists_nat_gt (1 / δ)
  obtain ⟨N, h01, h11, h21, h31, h41, hpos⟩ : ∃ N, N0 ≤ N ∧ N1 ≤ N ∧ N2 ≤ N ∧ N3 ≤ N ∧
      N4 ≤ N ∧ 0 < N := ⟨N0 + N1 + N2 + N3 + N4 + 1, by omega, by omega, by omega, by omega,
        by omega, by omega⟩
  rw [holonomy_eq hpos (hN1 N h11), holonomy_eq hpos (hN2 N h21), holonomy_eq hpos (hN3 N h31),
    holonomy_eq hpos (hN4 N h41)]
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hpos
  have hlt : 1 / (N : ℝ) < δ := by
    rw [div_lt_iff₀ hNpos]
    rw [div_lt_iff₀ hδ] at hN0
    have : (N0 : ℝ) ≤ N := by exact_mod_cast h01
    nlinarith
  have hI : ∀ i ≤ N, (i : ℝ) / N ∈ Icc (0 : ℝ) 1 := by
    intro i hi
    refine ⟨by positivity, ?_⟩
    rw [div_le_one hNpos]; exact_mod_cast hi
  have key := grid_all (c := c) (fun i j : ℕ => F ((i : ℝ) / N) ((j : ℝ) / N)) (N := N) (by
    intro i hi j hj
    obtain ⟨k, hk⟩ := h5 ((i : ℝ) / N, (j : ℝ) / N) ⟨hI i hi.le, hI j hj.le⟩
    have hn : (0 : ℝ) < 1 / N := by positivity
    have ei : (((i + 1 : ℕ) : ℝ)) / N = i / N + 1 / N := by push_cast; ring
    have ej : (((j + 1 : ℕ) : ℝ)) / N = j / N + 1 / N := by push_cast; ring
    have hmem : ∀ a b : ℝ, a ∈ Icc (0 : ℝ) 1 → b ∈ Icc (0 : ℝ) 1 → |a - i / N| < δ →
        |b - j / N| < δ → F a b ∈ ((fun q : ℝ × ℝ => F q.1 q.2) ''
          (O k ∩ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1)) := by
      intro a b ha hb h1 h2
      refine ⟨(a, b), ⟨hk ?_, ha, hb⟩, rfl⟩
      rw [Metric.mem_ball, Prod.dist_eq]
      exact max_lt (by simpa [Real.dist_eq] using h1) (by simpa [Real.dist_eq] using h2)
    refine ⟨_, hOV k k.2, hmem _ _ (hI i hi.le) (hI j hj.le) (by simpa) (by simpa),
      hmem _ _ (hI _ hi) (hI j hj.le) ?_ (by simpa), hmem _ _ (hI i hi.le) (hI _ hj) (by simpa) ?_,
      hmem _ _ (hI _ hi) (hI _ hj) ?_ ?_⟩
    all_goals
      first | rw [ei] | rw [ej]
      rw [add_sub_cancel_left, abs_of_pos hn]; exact hlt) N le_rfl
  have e1 : (N : ℝ) / N = 1 := div_self hNpos.ne'
  simp only [partialWord]
  simp only [e1, Nat.cast_zero, zero_div, Nat.cast_add, Nat.cast_one] at key
  exact key

omit [TopologicalSpace X] in
private lemma holonomy_congr {c : X → X → B} {p q : ℝ → X} (h : ∀ t ∈ Icc (0 : ℝ) 1, p t = q t) :
    holonomy c p = holonomy c q := by
  classical
  have key : ∀ (p q : ℝ → X), (∀ t ∈ Icc (0 : ℝ) 1, p t = q t) → ∀ N, 0 < N → Fine c p N →
      Fine c q N ∧ partialWord c p N = partialWord c q N := by
    intro p q h N hN hf
    have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
    have hI : ∀ j < N, ∀ t ∈ Icc ((j : ℝ) / N) ((j + 1) / N), t ∈ Icc (0 : ℝ) 1 := by
      intro j hj t ht
      have hj1 : (j : ℝ) + 1 ≤ N := by exact_mod_cast hj
      refine ⟨le_trans (by positivity) ht.1, ht.2.trans ?_⟩
      rw [div_le_one hNpos]; exact hj1
    refine ⟨fun j hj => ?_, ?_⟩
    · obtain ⟨U, hU, hp⟩ := hf j hj
      exact ⟨U, hU, fun t ht => h t (hI j hj t ht) ▸ hp t ht⟩
    · rw [partialWord, partialWord]
      congr 1
      refine List.map_congr_left ?_
      intro j hj
      rw [List.mem_range] at hj
      have h1 : (j : ℝ) / N ≤ (j + 1) / N := by gcongr; linarith
      rw [h _ (hI j hj _ ⟨le_rfl, h1⟩), h _ (hI j hj _ ⟨h1, le_rfl⟩)]
  by_cases h1 : ∃ N : ℕ, 0 < N ∧ Fine c p N
  · obtain ⟨N, hN, hf⟩ := h1
    obtain ⟨h2, h3⟩ := key p q h N hN hf
    rw [holonomy_eq hN hf, holonomy_eq hN h2, h3]
  · have h2 : ¬ ∃ N : ℕ, 0 < N ∧ Fine c q N := by
      rintro ⟨N, hN, hf⟩
      exact h1 ⟨N, hN, (key q p (fun t ht => (h t ht).symm) N hN hf).1⟩
    rw [holonomy, holonomy, dite_eq_right h1, dite_eq_right h2]

end

/-! ### Configurations of points in the plane -/

section

open Set

variable {B : Type*} [Group B] {s : ℕ → B}
variable {ι : Type*} [DecidableEq ι] [Fintype ι]

section general

variable {α β : Type*} [LinearOrder α] [LinearOrder β]

omit [DecidableEq ι] in
private lemma sorted_unique {f : ι → α} (hf : Function.Injective f) {L : List ι}
    (hp : L.Perm Finset.univ.toList) (hL : L.Pairwise (fun a b => f a < f b)) : L = sortBy f := by
  refine (hp.trans (sortBy_perm f).symm).eq_of_pairwise (le := fun a b => f a < f b) ?_ hL
    (sortBy_lt hf)
  intro a b _ _ h1 h2
  exact absurd h1 (lt_asymm h2)

private lemma swapWord_sortBy_congr {β' : Type*} [LinearOrder β'] {N : ℕ} (hs : BraidRel N s)
    (hN : Fintype.card ι ≤ N) {f f' : ι → α} {h : ι → β} {h' : ι → β'} (hf : Function.Injective f)
      (hf' : Function.Injective f')
    (hh : Function.Injective h) (hh' : Function.Injective h')
    (H : ∀ a b, a ≠ b → ((h a < h b ↔ h' a < h' b) ∨ (f a < f b ↔ f' a < f' b))) :
    swapWord s (sortBy h) (sortBy f) (sortBy f') = swapWord s (sortBy h') (sortBy f) (sortBy f') :=
  swapWord_congr hs (R := fun a b => f a < f b) (R' := fun a b => f' a < f' b)
    (Q := fun a b => h a < h b) (Q' := fun a b => h' a < h' b)
    (fun _ _ => lt_asymm) (fun _ _ => lt_asymm) (fun _ _ => lt_asymm) _ _ _ _
    (sortBy_perm_srt _ _) (sortBy_nodup _) (by rw [sortBy_length]; exact hN) (sortBy_perm_srt _ _)
    (sortBy_perm_srt _ _) (sortBy_lt hf) (sortBy_lt hf') (sortBy_lt hh) (sortBy_lt hh')
    (fun a _ b _ hab => H a b hab)

omit [Fintype ι] in
private lemma sortWord_map {ι' : Type*} [DecidableEq ι'] {e : ι → ι'} (he : Function.Injective e)
    (H L : List ι) : sortWord s (H.map e) (L.map e) = sortWord s H L := by
  induction H generalizing L with
  | nil => rfl
  | cons l H ih =>
    have h1 : (L.map e).idxOf (e l) = L.idxOf l := by
      induction L with
      | nil => rfl
      | cons a L ihL =>
        by_cases h : a = l
        · subst h; simp
        · rw [List.map_cons, List.idxOf_cons_ne _ (fun hh => h (he hh)),
            List.idxOf_cons_ne _ h, ihL]
    have h2 : (L.map e).erase (e l) = (L.erase l).map e := by
      rw [List.map_erase he]
    rw [List.map_cons, sortWord, sortWord, h1, h2, ih, List.length_map]

omit [DecidableEq ι] in
private lemma sortBy_comp {f : ι → α} (hf : Function.Injective f) (e : ι ≃ ι) :
    sortBy f = (sortBy (f ∘ e)).map e := by
  symm
  refine sorted_unique hf ?_ ?_
  · refine ((sortBy_perm (f ∘ e)).map e).trans ?_
    rw [List.perm_ext_iff_of_nodup ((Finset.nodup_toList _).map e.injective)
      (Finset.nodup_toList _)]
    intro a
    simp only [List.mem_map, Finset.mem_toList, Finset.mem_univ, true_and, iff_true]
    exact ⟨e.symm a, by simp⟩
  · rw [List.pairwise_map]
    exact sortBy_lt (hf.comp e.injective)

/-- The sorted sequence of the values of `blk`. -/
private noncomputable def blockSeq (blk : ι → ℕ) : List ℕ :=
  (Finset.univ.toList.map blk).insertionSort (fun a b => a ≤ b)

omit [DecidableEq ι] in
private lemma map_blk_eq {blk : ι → ℕ} {L : List ι} (hp : L.Perm Finset.univ.toList)
    (hL : L.Pairwise (fun a b => blk a ≤ blk b)) : L.map blk = blockSeq blk := by
  refine List.Perm.eq_of_pairwise (le := fun a b : ℕ => a ≤ b) ?_ ?_ ?_ ?_
  · intro a b _ _ h1 h2; exact le_antisymm h1 h2
  · rwa [List.pairwise_map]
  · exact List.pairwise_insertionSort _ _
  · exact (hp.map blk).trans (List.perm_insertionSort _ _).symm

private lemma swapWord_mem_closure {N : ℕ} (hs : BraidRel N s) (hN : Fintype.card ι ≤ N)
    {f f' : ι → α}
    {h : ι → β} (hf : Function.Injective f) (hf' : Function.Injective f')
    (hh : Function.Injective h) (blk : ι → ℕ) (hb : ∀ a b, f a < f b → blk a ≤ blk b)
    (hb' : ∀ a b, f' a < f' b → blk a ≤ blk b) :
    swapWord s (sortBy h) (sortBy f) (sortBy f') ∈ Subgroup.closure (blockGen s (blockSeq blk)) :=
      by
  set h' : ι → ℕᵒᵈ ×ₗ β := fun a => toLex (OrderDual.toDual (blk a), h a) with hh'
  have hinj : Function.Injective h' := by
    intro a b hab
    have := congrArg (fun x => (ofLex x).2) hab
    exact hh this
  rw [swapWord_sortBy_congr hs hN hf hf' hh hinj]
  · have hd : (sortBy h').Pairwise (fun a b => blk b ≤ blk a) := by
      refine (sortBy_lt hinj).imp ?_
      intro a b hab
      rw [hh', Prod.Lex.toLex_lt_toLex] at hab
      rcases hab with h1 | h1
      · exact (OrderDual.toDual_lt_toDual.1 h1).le
      · exact (OrderDual.toDual_inj.1 h1.1).ge
    have hu : ∀ {g : ι → α}, Function.Injective g → (∀ a b, g a < g b → blk a ≤ blk b) →
        sortWord s (sortBy h') (sortBy g) ∈ Subgroup.closure (blockGen s (blockSeq blk)) := by
      intro g hg hgb
      have h1 : (sortBy g).Pairwise (fun a b => blk a ≤ blk b) :=
        (sortBy_lt hg).imp (fun {a b} hab => hgb a b hab)
      rw [← map_blk_eq (sortBy_perm g) h1]
      exact sortWord_mem_closure blk _ _ (sortBy_perm_srt _ _) (sortBy_nodup _) h1 hd
    exact mul_mem (hu hf hb) (inv_mem (hu hf' hb'))
  · intro a b hab
    rcases lt_trichotomy (blk a) (blk b) with h1 | h1 | h1
    · right
      have h2 : f a < f b := by
        rcases lt_or_gt_of_ne (hf.ne hab) with h2 | h2
        · exact h2
        · exact absurd (hb _ _ h2) (by omega)
      have h3 : f' a < f' b := by
        rcases lt_or_gt_of_ne (hf'.ne hab) with h2 | h2
        · exact h2
        · exact absurd (hb' _ _ h2) (by omega)
      simp [h2, h3]
    · left
      rw [hh', Prod.Lex.toLex_lt_toLex]
      simp [h1]
    · right
      have h2 : f b < f a := by
        rcases lt_or_gt_of_ne (hf.ne hab) with h2 | h2
        · exact absurd (hb _ _ h2) (by omega)
        · exact h2
      have h3 : f' b < f' a := by
        rcases lt_or_gt_of_ne (hf'.ne hab) with h2 | h2
        · exact absurd (hb' _ _ h2) (by omega)
        · exact h2
      simp [lt_asymm h2, lt_asymm h3]

end general

/-- Key for the left-to-right order. -/
private def horKey (z : ι → ℂ) (l : ι) : ℝ ×ₗ ℝ := toLex ((z l).re, (z l).im)

/-- Key for the height order. -/
private def verKey (z : ι → ℂ) (l : ι) : ℝ ×ₗ ℝ := toLex ((z l).im, (z l).re)

omit [DecidableEq ι] [Fintype ι] in
private lemma horKey_inj {z : ι → ℂ} (hz : Function.Injective z) : Function.Injective (horKey z) :=
    by
  intro a b h
  have h' : ((z a).re, (z a).im) = ((z b).re, (z b).im) := h
  exact hz (Complex.ext (Prod.ext_iff.1 h').1 (Prod.ext_iff.1 h').2)

omit [DecidableEq ι] [Fintype ι] in
private lemma verKey_inj {z : ι → ℂ} (hz : Function.Injective z) : Function.Injective (verKey z) :=
    by
  intro a b h
  have h' : ((z a).im, (z a).re) = ((z b).im, (z b).re) := h
  exact hz (Complex.ext (Prod.ext_iff.1 h').2 (Prod.ext_iff.1 h').1)

omit [DecidableEq ι] [Fintype ι] in
private lemma horKey_lt {z : ι → ℂ} {a b : ι} :
    horKey z a < horKey z b ↔ (z a).re < (z b).re ∨ (z a).re = (z b).re ∧ (z a).im < (z b).im :=
  Prod.Lex.toLex_lt_toLex

omit [DecidableEq ι] [Fintype ι] in
private lemma verKey_lt {z : ι → ℂ} {a b : ι} :
    verKey z a < verKey z b ↔ (z a).im < (z b).im ∨ (z a).im = (z b).im ∧ (z a).re < (z b).re :=
  Prod.Lex.toLex_lt_toLex

variable (ι) in
/-- Configurations of distinct labelled points in the plane. -/
private abbrev Config := {z : ι → ℂ // Function.Injective z}

/-- The transition between two configurations. -/
private noncomputable def crossing (s : ℕ → B) (z z' : Config ι) : B :=
  swapWord s (sortBy (verKey z.1)) (sortBy (horKey z.1)) (sortBy (horKey z'.1))

/-- Every pair of labels has a constant left-to-right order or a constant height order. -/
private def Good (U : Set (Config ι)) : Prop :=
  ∀ a b, a ≠ b → (∀ z ∈ U, ∀ z' ∈ U, (verKey z.1 a < verKey z.1 b ↔ verKey z'.1 a < verKey z'.1 b))
    ∨
    (∀ z ∈ U, ∀ z' ∈ U, (horKey z.1 a < horKey z.1 b ↔ horKey z'.1 a < horKey z'.1 b))

private lemma Good.mulOn {N : ℕ} (hs : BraidRel N s) (hN : Fintype.card ι ≤ N) {U : Set (Config ι)}
    (hU : Good U) : MulOn (crossing s) U := by
  intro x hx y hy z hz
  rw [crossing, crossing, crossing, swapWord_sortBy_congr hs hN (horKey_inj y.2) (horKey_inj z.2)
    (verKey_inj y.2) (verKey_inj x.2),
    swapWord_mul]
  intro a b hab
  rcases hU a b hab with h | h
  · exact Or.inl (h y hy x hx)
  · exact Or.inr (h y hy z hz)

omit [DecidableEq ι] [Fintype ι] in
private lemma exists_good [Finite ι] (z : Config ι) : ∃ U ∈ nhds z, Good U := by
  classical
  have := Fintype.ofFinite ι
  have h1 : ∀ a b, a ≠ b → ∃ U ∈ nhds z,
      (∀ x ∈ U, ∀ y ∈ U, (verKey x.1 a < verKey x.1 b ↔ verKey y.1 a < verKey y.1 b)) ∨
      (∀ x ∈ U, ∀ y ∈ U, (horKey x.1 a < horKey x.1 b ↔ horKey y.1 a < horKey y.1 b)) := by
    intro a b hab
    have hc : ∀ l, Continuous (fun x : Config ι => x.1 l) := fun l =>
      (continuous_apply l).comp continuous_subtype_val
    have hre : ∀ l, Continuous (fun x : Config ι => (x.1 l).re) := fun l =>
      Complex.continuous_re.comp (hc l)
    have him : ∀ l, Continuous (fun x : Config ι => (x.1 l).im) := fun l =>
      Complex.continuous_im.comp (hc l)
    by_cases h : (z.1 a).re = (z.1 b).re
    · have h2 : (z.1 a).im ≠ (z.1 b).im := fun h3 => hab (z.2 (Complex.ext h h3))
      rcases lt_or_gt_of_ne h2 with h3 | h3
      · refine ⟨{x | (x.1 a).im < (x.1 b).im}, (isOpen_lt (him a) (him b)).mem_nhds h3,
          Or.inl ?_⟩
        intro x hx y hy
        simp only [verKey_lt]
        simp only [mem_ofPred_eq] at hx hy
        simp [hx, hy]
      · refine ⟨{x | (x.1 b).im < (x.1 a).im}, (isOpen_lt (him b) (him a)).mem_nhds h3,
          Or.inl ?_⟩
        intro x hx y hy
        simp only [verKey_lt]
        simp only [mem_ofPred_eq] at hx hy
        simp [hx.not_gt, hy.not_gt, hx.ne', hy.ne']
    · rcases lt_or_gt_of_ne h with h3 | h3
      · refine ⟨{x | (x.1 a).re < (x.1 b).re}, (isOpen_lt (hre a) (hre b)).mem_nhds h3,
          Or.inr ?_⟩
        intro x hx y hy
        simp only [horKey_lt]
        simp only [mem_ofPred_eq] at hx hy
        simp [hx, hy]
      · refine ⟨{x | (x.1 b).re < (x.1 a).re}, (isOpen_lt (hre b) (hre a)).mem_nhds h3,
          Or.inr ?_⟩
        intro x hx y hy
        simp only [horKey_lt]
        simp only [mem_ofPred_eq] at hx hy
        simp [hx.not_gt, hy.not_gt, hx.ne', hy.ne']
  choose! U hU hU2 using h1
  refine ⟨⋂ a : ι, ⋂ b : ι, if a = b then univ else U a b, ?_, ?_⟩
  · refine Filter.iInter_mem.2 (fun a => Filter.iInter_mem.2 (fun b => ?_))
    split_ifs with h
    · exact Filter.univ_mem
    · exact hU a b h
  · intro a b hab
    have hsub : ∀ x ∈ ⋂ a : ι, ⋂ b : ι, (if a = b then univ else U a b), x ∈ U a b := by
      intro x hx
      have := mem_iInter.1 (mem_iInter.1 hx a) b
      rwa [ite_eq_right hab] at this
    rcases hU2 a b hab with h | h
    · exact Or.inl (fun x hx y hy => h x (hsub x hx) y (hsub y hy))
    · exact Or.inr (fun x hx y hy => h x (hsub x hx) y (hsub y hy))

private lemma crossing_loc {N : ℕ} (hs : BraidRel N s) (hN : Fintype.card ι ≤ N) (z : Config ι) :
    ∃ U ∈ nhds z, MulOn (crossing s) U := by
  classical
  obtain ⟨U, hU, h⟩ := exists_good z
  exact ⟨U, hU, h.mulOn hs hN⟩

private lemma crossing_mem {N : ℕ} (hs : BraidRel N s) (hN : Fintype.card ι ≤ N) (z z' : Config ι)
    (blk : ι → ℕ) (hb : ∀ a b, (z.1 a).re ≤ (z.1 b).re → blk a ≤ blk b)
    (hb' : ∀ a b, (z'.1 a).re ≤ (z'.1 b).re → blk a ≤ blk b) :
    crossing s z z' ∈ Subgroup.closure (blockGen s (blockSeq blk)) := by
  refine swapWord_mem_closure hs hN (horKey_inj z.2) (horKey_inj z'.2) (verKey_inj z.2) blk ?_ ?_
  · intro a b h
    rcases horKey_lt.1 h with h | h
    · exact hb a b h.le
    · exact hb a b h.1.le
  · intro a b h
    rcases horKey_lt.1 h with h | h
    · exact hb' a b h.le
    · exact hb' a b h.1.le

/-- Relabelling a configuration. -/
private def Config.relabel (z : Config ι) (e : ι ≃ ι) : Config ι := ⟨z.1 ∘ e, z.2.comp e.injective⟩

private lemma crossing_relabel (z z' : Config ι) (e : ι ≃ ι) :
    crossing s (z.relabel e) (z'.relabel e) = crossing s z z' := by
  have h1 : sortBy (verKey z.1) = (sortBy (verKey (z.relabel e).1)).map e :=
    sortBy_comp (verKey_inj z.2) e
  have h2 : sortBy (horKey z.1) = (sortBy (horKey (z.relabel e).1)).map e :=
    sortBy_comp (horKey_inj z.2) e
  have h3 : sortBy (horKey z'.1) = (sortBy (horKey (z'.relabel e).1)).map e :=
    sortBy_comp (horKey_inj z'.2) e
  rw [crossing, crossing, h1, h2, h3, swapWord, swapWord, sortWord_map e.injective,
    sortWord_map e.injective]

end

/-! ### The argument of a polynomial without zeros in the unit disc -/

section

open Set Polynomial Complex

/-- If a polynomial of degree at most `i` has no zero in the closed unit disc, its argument varies
by at most `i * π / 2` along `[0,1]`. -/
private lemma poly_arg_bound {P : ℂ[X]} {i : ℕ} (hdeg : P.natDegree ≤ i)
    (hP : ∀ z : ℂ, ‖z‖ ≤ 1 → P.eval z ≠ 0) {φ : ℝ → ℝ} (hφ : ContinuousOn φ (Icc 0 1))
    (h0 : φ 0 = 0)
    (h : ∀ t ∈ Icc (0 : ℝ) 1, ∃ r : ℝ, 0 < r ∧
      P.eval (t : ℂ) = r * exp (I * φ t) * P.eval 0) :
    |φ 1| ≤ i * (Real.pi / 2) := by
  have hP0 : P ≠ 0 := by
    rintro rfl
    exact hP 0 (by simp) (by simp)
  have hsplit := IsAlgClosed.splits P
  have hroot : ∀ r ∈ P.roots, 1 < ‖r‖ := by
    intro r hr
    by_contra hcon
    exact hP r (not_lt.1 hcon) ((Polynomial.mem_roots hP0).1 hr)
  have hfac : ∀ z : ℂ, P.eval z = P.leadingCoeff * (P.roots.map (fun r => z - r)).prod := by
    intro z
    conv_lhs => rw [hsplit.eq_prod_roots]
    rw [eval_mul, eval_C, eval_multiset_prod, Multiset.map_map]
    simp
  set ψ : ℝ → ℝ := fun t => (P.roots.map (fun r => arg (1 - (t : ℂ) / r))).sum with hψ
  have hre : ∀ r ∈ P.roots, ∀ t ∈ Icc (0 : ℝ) 1, 0 < (1 - (t : ℂ) / r).re := by
    intro r hr t ht
    have h1 := hroot r hr
    have h2 : ‖(t : ℂ) / r‖ < 1 := by
      rw [norm_div, div_lt_one (by linarith), Complex.norm_real, Real.norm_of_nonneg ht.1]
      linarith [ht.2]
    have h3 := (abs_re_le_norm ((t : ℂ) / r)).trans_lt h2
    rw [abs_lt] at h3
    simp only [sub_re, one_re]
    linarith [h3.2]
  have hψc : ContinuousOn ψ (Icc 0 1) := by
    have : ∀ s : Multiset ℂ, (∀ r ∈ s, r ∈ P.roots) →
        ContinuousOn (fun t : ℝ => (s.map (fun r => arg (1 - (t : ℂ) / r))).sum) (Icc 0 1) := by
      intro s
      induction s using Multiset.induction_on with
      | empty => intro _; simpa using continuousOn_const
      | cons a s ih =>
        intro hs
        simp only [Multiset.map_cons, Multiset.sum_cons]
        refine ContinuousOn.add ?_ (ih (fun r hr => hs r (Multiset.mem_cons_of_mem hr)))
        intro t ht
        have h1 : ContinuousAt arg (1 - (t : ℂ) / a) :=
          continuousAt_arg (Or.inl (hre a (hs a (Multiset.mem_cons_self a s)) t ht))
        exact (ContinuousAt.comp (f := fun t : ℝ => 1 - (t : ℂ) / a) h1
          (by fun_prop)).continuousWithinAt
    exact this P.roots (fun r hr => hr)
  have hψ0 : ψ 0 = 0 := by simp [hψ]
  have hψe : ∀ t ∈ Icc (0 : ℝ) 1, ∃ r : ℝ, 0 < r ∧
      P.eval (t : ℂ) = r * exp (I * ψ t) * P.eval 0 := by
    intro t ht
    have : ∀ s : Multiset ℂ, (∀ r ∈ s, r ∈ P.roots) → ∃ ρ : ℝ, 0 < ρ ∧
        (s.map (fun r => (t : ℂ) - r)).prod =
          ρ * exp (I * ((s.map (fun r => arg (1 - (t : ℂ) / r))).sum : ℝ)) *
            (s.map (fun r => (0 : ℂ) - r)).prod := by
      intro s
      induction s using Multiset.induction_on with
      | empty => intro _; exact ⟨1, one_pos, by simp⟩
      | cons a s ih =>
        intro hs
        obtain ⟨ρ, hρ, h1⟩ := ih (fun r hr => hs r (Multiset.mem_cons_of_mem hr))
        have ha := hs a (Multiset.mem_cons_self a s)
        have ha0 : a ≠ 0 := by
          rintro rfl
          have := hroot 0 ha
          simp at this
          linarith
        have h2 : 1 - (t : ℂ) / a ≠ 0 := by
          intro h3
          have := hre a ha t ht
          rw [h3] at this
          simp at this
        refine ⟨‖1 - (t : ℂ) / a‖ * ρ, by positivity, ?_⟩
        simp only [Multiset.map_cons, Multiset.prod_cons, Multiset.sum_cons, h1]
        have h4 : (t : ℂ) - a = ‖1 - (t : ℂ) / a‖ * exp (arg (1 - (t : ℂ) / a) * I) * (0 - a) := by
          rw [norm_mul_exp_arg_mul_I]; field_simp; ring
        rw [h4]
        push_cast
        rw [mul_add, exp_add, mul_comm I (arg (1 - (t : ℂ) / a) : ℂ)]
        ring
    obtain ⟨ρ, hρ, h1⟩ := this P.roots (fun r hr => hr)
    refine ⟨ρ, hρ, ?_⟩
    rw [hfac, hfac, h1]; ring
  have hint : ∀ t ∈ Icc (0 : ℝ) 1, ∃ n : ℤ, φ t - ψ t = n * (2 * Real.pi) := by
    intro t ht
    obtain ⟨r1, hr1, e1⟩ := h t ht
    obtain ⟨r2, hr2, e2⟩ := hψe t ht
    have hz : P.eval 0 ≠ 0 := hP 0 (by simp)
    have e3 : (r1 : ℂ) * exp (I * φ t) = r2 * exp (I * ψ t) :=
      mul_right_cancel₀ hz (e1.symm.trans e2)
    have e4 : r1 = r2 := by
      have := congrArg norm e3
      rw [norm_mul, norm_mul, mul_comm I, mul_comm I, norm_exp_ofReal_mul_I,
        norm_exp_ofReal_mul_I, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg hr1.le,
        Real.norm_of_nonneg hr2.le] at this
      linarith
    subst e4
    have e5 : exp (I * φ t) = exp (I * ψ t) :=
      mul_left_cancel₀ (by exact_mod_cast hr1.ne') e3
    rw [Complex.exp_eq_exp_iff_exists_int] at e5
    obtain ⟨n, hn⟩ := e5
    refine ⟨n, ?_⟩
    have : I * ((φ t : ℂ) - ψ t) = I * (n * (2 * Real.pi)) := by
      rw [mul_sub, hn]; ring
    have := mul_left_cancel₀ I_ne_zero this
    exact_mod_cast this
  have hconst : φ 1 = ψ 1 := by
    have hpre : IsPreconnected (Icc (0 : ℝ) 1) := isPreconnected_Icc
    have hcon := hpre.image _ ((hφ.sub hψc).div_const (2 * Real.pi))
    have hsub : (fun t => (φ t - ψ t) / (2 * Real.pi)) '' Icc 0 1 ⊆ range ((↑) : ℤ → ℝ) := by
      rintro _ ⟨t, ht, rfl⟩
      obtain ⟨n, hn⟩ := hint t ht
      refine ⟨n, ?_⟩
      simp only [hn]; field_simp
    have hss : ((fun t => (φ t - ψ t) / (2 * Real.pi)) '' Icc 0 1).Subsingleton := by
      have : IsTotallyDisconnected (range ((↑) : ℤ → ℝ)) :=
        Set.Countable.isTotallyDisconnected (countable_range _)
      exact this _ hsub hcon
    have := hss (mem_image_of_mem _ (⟨zero_le_one, le_rfl⟩ : (1 : ℝ) ∈ Icc (0 : ℝ) 1))
      (mem_image_of_mem _ (⟨le_rfl, zero_le_one⟩ : (0 : ℝ) ∈ Icc (0 : ℝ) 1))
    simp only [h0, hψ0, sub_zero, zero_div, div_eq_zero_iff] at this
    rcases this with h1 | h1
    · linarith
    · exact absurd h1 (by positivity)
  rw [hconst]
  have hbound : ∀ s : Multiset ℂ, (∀ r ∈ s, r ∈ P.roots) →
      |(s.map (fun r => arg (1 - ((1 : ℝ) : ℂ) / r))).sum| ≤ s.card * (Real.pi / 2) := by
    intro s
    induction s using Multiset.induction_on with
    | empty => intro _; simp
    | cons a s ih =>
      intro hs
      have h1 := ih (fun r hr => hs r (Multiset.mem_cons_of_mem hr))
      have h2 : |arg (1 - ((1 : ℝ) : ℂ) / a)| ≤ Real.pi / 2 :=
        abs_arg_le_pi_div_two_iff.2
          (hre a (hs a (Multiset.mem_cons_self a s)) 1 ⟨zero_le_one, le_rfl⟩).le
      simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.card_cons]
      exact ((abs_add_le _ _).trans (add_le_add h2 h1)).trans (le_of_eq (by push_cast; ring))
  refine (hbound P.roots (fun r hr => hr)).trans ?_
  have : (P.roots.card : ℝ) ≤ i := by
    exact_mod_cast (Polynomial.card_roots' P).trans hdeg
  gcongr

end

/-! ### Hermitian forms and positive frames -/

section

open Set Complex

/-- A continuous Hermitian form, linear in the first variable. -/
private structure HermForm (V : Type*) [AddCommGroup V] [Module ℂ V] [TopologicalSpace V] where
  /-- the form -/
  h : V → V → ℂ
  add_left : ∀ x y z, h (x + y) z = h x z + h y z
  smul_left : ∀ (c : ℂ) x y, h (c • x) y = c * h x y
  conj : ∀ x y, h y x = star (h x y)
  cont : Continuous (fun p : V × V => h p.1 p.2)

namespace HermForm

variable {V : Type*} [AddCommGroup V] [Module ℂ V] [TopologicalSpace V] (H : HermForm V)

private lemma add_right (x y z : V) : H.h x (y + z) = H.h x y + H.h x z := by
  rw [H.conj (y + z) x, H.add_left, star_add, ← H.conj, ← H.conj]

private lemma smul_right (c : ℂ) (x y : V) : H.h x (c • y) = star c * H.h x y := by
  rw [H.conj (c • y) x, H.smul_left, star_mul', ← H.conj]

private lemma zero_left (y : V) : H.h 0 y = 0 := by
  have := H.smul_left 0 0 y
  simpa using this

private lemma neg_left (x y : V) : H.h (-x) y = -H.h x y := by
  have := H.smul_left (-1) x y
  simpa using this

private lemma sub_left (x y z : V) : H.h (x - y) z = H.h x z - H.h y z := by
  rw [sub_eq_add_neg, H.add_left, H.neg_left, ← sub_eq_add_neg]

private lemma sum_left {κ : Type*} (S : Finset κ) (f : κ → V) (y : V) :
    H.h (∑ a ∈ S, f a) y = ∑ a ∈ S, H.h (f a) y := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [H.zero_left]
  | insert a S ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, H.add_left, ih]

private lemma sum_right {κ : Type*} (S : Finset κ) (f : κ → V) (x : V) :
    H.h x (∑ a ∈ S, f a) = ∑ a ∈ S, H.h x (f a) := by
  rw [H.conj _ x, H.sum_left, star_sum]
  exact Finset.sum_congr rfl (fun a _ => (H.conj _ _).symm)

variable {i : ℕ}

/-- The combination of the vectors of a frame. -/
private def comb (u : Fin i → V) (z : Fin i → ℂ) : V := ∑ a, z a • u a

/-- Frames of positive subspaces. -/
private def Pos (u : Fin i → V) : Prop := ∀ z : Fin i → ℂ, z ≠ 0 → 0 <
    (H.h (comb u z) (comb u z)).re

/-- Positive subspaces have dimension at most `i`. -/
private def Max (i : ℕ) : Prop := ∀ u : Fin i → V, H.Pos u → ∀ v, (∀ a, H.h v (u a) = 0) →
  (H.h v v).re ≤ 0

/-- The Gram matrix. -/
private def gram (u v : Fin i → V) : Matrix (Fin i) (Fin i) ℂ := fun a b => H.h (u a) (v b)

private lemma h_comb_right (x : V) (v : Fin i → V) (z : Fin i → ℂ) :
    H.h x (comb v z) = ∑ b, star (z b) * H.h x (v b) := by
  rw [comb, H.sum_right]
  simp [H.smul_right]

private lemma det_ne_zero (hm : H.Max i) {u v : Fin i → V} (hu : H.Pos u) (hv : H.Pos v) :
    (H.gram u v).det ≠ 0 := by
  intro h0
  obtain ⟨z, hz, h1⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h0
  have h2 : ∀ a, H.h (u a) (comb v (star z)) = 0 := by
    intro a
    rw [h_comb_right]
    have := congrFun h1 a
    simp only [Matrix.mulVec, dotProduct, Pi.zero_apply] at this
    rw [← this]
    refine Finset.sum_congr rfl (fun b _ => ?_)
    simp [gram, mul_comm]
  have h3 := hm u hu (comb v (star z)) (fun a => by rw [H.conj (u a), h2, star_zero])
  have h4 := hv (star z) (by
    intro h5
    apply hz
    rw [← star_star z, h5, star_zero])
  linarith

/-- Change of frame. -/
private def act (u : Fin i → V) (A : Matrix (Fin i) (Fin i) ℂ) : Fin i → V := fun b => ∑ a,
    A a b • u a

omit [TopologicalSpace V] in
private lemma comb_act (u : Fin i → V) (A : Matrix (Fin i) (Fin i) ℂ) (z : Fin i → ℂ) :
    comb (act u A) z = comb u (A.mulVec z) := by
  simp only [comb, act, Finset.smul_sum, Matrix.mulVec, dotProduct, Finset.sum_smul, smul_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun b _ => ?_))
  rw [mul_comm]

private lemma Pos.act {u : Fin i → V} (hu : H.Pos u) {A : Matrix (Fin i) (Fin i) ℂ} (hA : A.det ≠ 0)
    :
    H.Pos (act u A) := by
  intro z hz
  rw [comb_act]
  refine hu _ (fun h => hA ?_)
  exact Matrix.exists_mulVec_eq_zero_iff.1 ⟨z, hz, h⟩

private lemma gram_act_left (u v : Fin i → V) (A : Matrix (Fin i) (Fin i) ℂ) :
    H.gram (HermForm.act u A) v = A.transpose * H.gram u v := by
  ext a b
  simp [gram, HermForm.act, H.sum_left, H.smul_left, Matrix.mul_apply]

/-- Every positive frame can be normalised with respect to `w`. -/
private lemma exists_norm (hm : H.Max i) {u w : Fin i → V} (hu : H.Pos u) (hw : H.Pos w) :
    ∃ A : Matrix (Fin i) (Fin i) ℂ, A.det ≠ 0 ∧ H.gram (HermForm.act u A) w = H.gram w w := by
  have h1 := H.det_ne_zero hm hu hw
  have h2 := H.det_ne_zero hm hw hw
  refine ⟨(H.gram w w * (H.gram u w)⁻¹).transpose, ?_, ?_⟩
  · rw [Matrix.det_transpose, Matrix.det_mul, Matrix.det_nonsing_inv]
    exact mul_ne_zero h2 (by simpa [Ring.inverse_eq_inv'] using h1)
  · rw [gram_act_left, Matrix.transpose_transpose, mul_assoc,
      Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.2 h1), mul_one]

omit [TopologicalSpace V] in
private lemma comb_add (u v : Fin i → V) (z : Fin i → ℂ) : comb (u + v) z = comb u z + comb v z :=
    by
  simp [comb, Finset.sum_add_distrib]

omit [TopologicalSpace V] in
private lemma comb_smul (c : ℂ) (u : Fin i → V) (z : Fin i → ℂ) : comb (c • u) z = c • comb u z :=
    by
  simp only [comb, Pi.smul_apply, Finset.smul_sum]
  exact Finset.sum_congr rfl (fun a _ => smul_comm _ _ _)

private lemma h_comb_comb_zero {k w : Fin i → V} (h : H.gram k w = 0) (z z' : Fin i → ℂ) :
    H.h (comb k z) (comb w z') = 0 := by
  rw [h_comb_right]
  refine Finset.sum_eq_zero (fun b _ => ?_)
  rw [comb, H.sum_left]
  rw [Finset.sum_eq_zero, mul_zero]
  intro a _
  have := congrFun (congrFun h a) b
  simp only [gram, Matrix.zero_apply] at this
  rw [H.smul_left, this, mul_zero]

/-- Between two normalised frames there is a disc of positive frames. -/
private lemma pos_segment (hm : H.Max i) {k w : Fin i → V} (hw : H.Pos w) (hk : H.gram k w = 0)
    (hwk : H.Pos (w + k)) {s : ℂ} (hs : ‖s‖ ≤ 1) : H.Pos (w + s • k) := by
  intro z hz
  have h1 := hwk z hz
  have hk0 : H.h (comb k z) (comb w z) = 0 := H.h_comb_comb_zero hk z z
  have hk0' : H.h (comb w z) (comb k z) = 0 := by rw [H.conj (comb k z), hk0, star_zero]
  have h2 : (H.h (comb k z) (comb k z)).re ≤ 0 := by
    refine hm w hw _ (fun a => ?_)
    rw [comb, H.sum_left, Finset.sum_eq_zero]
    intro b _
    have := congrFun (congrFun hk b) a
    simp only [gram, Matrix.zero_apply] at this
    rw [H.smul_left, this, mul_zero]
  rw [comb_add] at h1 ⊢
  rw [comb_smul]
  simp only [H.add_left, H.add_right, H.smul_left, H.smul_right, hk0, hk0', mul_zero, add_zero,
    zero_add, add_re] at h1 ⊢
  have h3 : (s * (star s * H.h (comb k z) (comb k z))).re =
      ‖s‖ ^ 2 * (H.h (comb k z) (comb k z)).re := by
    rw [← mul_assoc]
    have : s * star s = ((‖s‖ ^ 2 : ℝ) : ℂ) := by
      rw [star_def, mul_conj, normSq_eq_norm_sq]
    rw [this, re_ofReal_mul]
  rw [h3]
  have h4 : ‖s‖ ^ 2 ≤ 1 := by
    have := norm_nonneg s
    nlinarith
  nlinarith

end HermForm

end

/-! ### Isometries with an argument of their automorphy factor -/

section

open Set Complex HermForm

variable {V : Type*} [AddCommGroup V] [Module ℂ V] [TopologicalSpace V] {i : ℕ}

/-- The space of positive frames. -/
private abbrev PosFrame (H : HermForm V) (i : ℕ) := {u : Fin i → V // H.Pos u}

variable {H : HermForm V}

omit [TopologicalSpace V] in
private lemma comb_map (g : V ≃ₗ[ℂ] V) (u : Fin i → V) (z : Fin i → ℂ) :
    comb (fun a => g (u a)) z = g (comb u z) := by
  simp [comb, map_sum]

omit [TopologicalSpace V] in
private lemma act_map (g : V ≃ₗ[ℂ] V) (u : Fin i → V) (A : Matrix (Fin i) (Fin i) ℂ) :
    (fun a => g (HermForm.act u A a)) = HermForm.act (fun a => g (u a)) A := by
  funext a
  simp [HermForm.act, map_sum]

/-- The action of an isometry on frames. -/
private def moveFrame {g : V ≃ₗ[ℂ] V} (hg : ∀ x y, H.h (g x) (g y) = H.h x y) (u : PosFrame H i) :
    PosFrame H i :=
  ⟨fun a => g (u.1 a), fun z hz => by rw [comb_map, hg]; exact u.2 z hz⟩

/-- Change of frame in a positive subspace. -/
private def PosFrame.act (u : PosFrame H i) (A : Matrix (Fin i) (Fin i) ℂ) (hA : A.det ≠ 0) :
    PosFrame H i :=
  ⟨HermForm.act u.1 A, u.2.act H hA⟩

/-- An isometry with a continuous choice of the argument of its automorphy factor. -/
@[ext] private structure ArgLift (H : HermForm V) (i : ℕ) (w : PosFrame H i) where
  g : V ≃ₗ[ℂ] V
  f : PosFrame H i → ℝ
  iso : ∀ x y, H.h (g x) (g y) = H.h x y
  gc : Continuous g
  gc' : Continuous g.symm
  fc : Continuous f
  phase : ∀ u : PosFrame H i, ∃ r : ℝ, 0 < r ∧
    (H.gram (fun a => g (u.1 a)) w.1).det = r * exp (I * f u) * (H.gram u.1 w.1).det
  inv : ∀ (u : PosFrame H i) (A : Matrix (Fin i) (Fin i) ℂ) (hA : A.det ≠ 0), f (u.act A hA) = f u

private lemma moveFrame_cont {g : V ≃ₗ[ℂ] V} (hg : ∀ x y, H.h (g x) (g y) = H.h x y)
    (hc : Continuous g) :
    Continuous (moveFrame hg : PosFrame H i → PosFrame H i) := by
  refine Continuous.subtype_mk ?_ _
  exact continuous_pi (fun a => hc.comp ((continuous_apply a).comp continuous_subtype_val))

private lemma symm_iso {g : V ≃ₗ[ℂ] V} (hg : ∀ x y, H.h (g x) (g y) = H.h x y) (x y : V) :
    H.h (g.symm x) (g.symm y) = H.h x y := by
  rw [← hg]; simp

namespace ArgLift

variable {w : PosFrame H i}

/-- Action of a lift on frames. -/
private def move (L : ArgLift H i w) (u : PosFrame H i) : PosFrame H i := moveFrame L.iso u

private lemma move_act (L : ArgLift H i w) (u : PosFrame H i) (A : Matrix (Fin i) (Fin i) ℂ)
    (hA : A.det ≠ 0) :
    L.move (u.act A hA) = (L.move u).act A hA := by
  apply Subtype.ext
  exact act_map L.g u.1 A

private instance instOneArgLift : One (ArgLift H i w) := ⟨{
  g := LinearEquiv.refl ℂ V
  f := fun _ => 0
  iso := fun _ _ => rfl
  gc := continuous_id
  gc' := continuous_id
  fc := continuous_const
  phase := fun u => ⟨1, one_pos, by simp⟩
  inv := fun _ _ _ => rfl }⟩

private instance instMulArgLift : Mul (ArgLift H i w) := ⟨fun L M => {
  g := M.g.trans L.g
  f := fun u => L.f (M.move u) + M.f u
  iso := fun x y => by simp [L.iso, M.iso]
  gc := L.gc.comp M.gc
  gc' := M.gc'.comp L.gc'
  fc := (L.fc.comp (moveFrame_cont M.iso M.gc)).add M.fc
  phase := fun u => by
    obtain ⟨r1, h1, e1⟩ := L.phase (M.move u)
    obtain ⟨r2, h2, e2⟩ := M.phase u
    refine ⟨r1 * r2, mul_pos h1 h2, ?_⟩
    have e3 : (H.gram (fun a => (M.g.trans L.g) (u.1 a)) w.1).det =
      (H.gram (fun a => L.g ((M.move u).1 a)) w.1).det := rfl
    have e4 : (H.gram (M.move u).1 w.1).det = (H.gram (fun a => M.g (u.1 a)) w.1).det := rfl
    rw [e3, e1, e4, e2]
    push_cast
    rw [mul_add, exp_add]; ring
  inv := fun u A hA => by rw [M.move_act, L.inv, M.inv] }⟩

private instance instInvArgLift : Inv (ArgLift H i w) := ⟨fun L => {
  g := L.g.symm
  f := fun u => - L.f (moveFrame (symm_iso L.iso) u)
  iso := symm_iso L.iso
  gc := L.gc'
  gc' := L.gc
  fc := (L.fc.comp (moveFrame_cont _ L.gc')).neg
  phase := fun u => by
    obtain ⟨r, h, e⟩ := L.phase (moveFrame (symm_iso L.iso) u)
    refine ⟨r⁻¹, inv_pos.2 h, ?_⟩
    have e1 : (fun a => L.g ((moveFrame (symm_iso L.iso) u).1 a)) = u.1 := by
      funext a; simp [moveFrame]
    rw [e1] at e
    have e2 : (H.gram (fun a => L.g.symm (u.1 a)) w.1).det =
      (H.gram (moveFrame (symm_iso L.iso) u).1 w.1).det := rfl
    rw [e2, e]
    have hr : (r : ℂ) ≠ 0 := by exact_mod_cast h.ne'
    push_cast
    rw [mul_neg, exp_neg]
    field_simp [exp_ne_zero]
  inv := fun u A hA => by
    have : moveFrame (symm_iso L.iso) (u.act A hA) = (moveFrame (symm_iso L.iso) u).act A hA :=
      Subtype.ext (act_map L.g.symm u.1 A)
    rw [this, L.inv] }⟩

private lemma mul_g (L M : ArgLift H i w) (x : V) : (L * M).g x = L.g (M.g x) := rfl
private lemma mul_f (L M : ArgLift H i w) (u : PosFrame H i) : (L * M).f u = L.f (M.move u) +
    M.f u := rfl
private lemma one_g (x : V) : (1 : ArgLift H i w).g x = x := rfl
private lemma one_f (u : PosFrame H i) : (1 : ArgLift H i w).f u = 0 := rfl
private lemma inv_g (L : ArgLift H i w) (x : V) : (L⁻¹).g x = L.g.symm x := rfl

private instance instGroupArgLift : Group (ArgLift H i w) := Group.ofLeftAxioms
  (fun L M K => by
    apply ArgLift.ext
    · rfl
    · funext u
      rw [mul_f, mul_f, mul_f, mul_f, add_assoc]; rfl)
  (fun L => by
    apply ArgLift.ext
    · rfl
    · funext u
      rw [mul_f, one_f, zero_add])
  (fun L => by
    apply ArgLift.ext
    · apply LinearEquiv.ext
      intro x
      rw [mul_g, inv_g, one_g]; simp
    · funext u
      rw [mul_f, one_f]
      have : L⁻¹.f (L.move u) = - L.f u := by
        change - L.f _ = - L.f u
        congr 2
        apply Subtype.ext
        funext a
        simp [moveFrame, move]
      rw [this]; ring)

end ArgLift

end

section

open Set Complex HermForm

variable {V : Type*} [AddCommGroup V] [Module ℂ V] [TopologicalSpace V] {i : ℕ}
variable {H : HermForm V}

/-- Clamping to `[0,1]`. -/
private noncomputable def clamp (s : ℝ) : ℝ := max 0 (min s 1)

private lemma clamp_mem (s : ℝ) : clamp s ∈ Icc (0 : ℝ) 1 :=
  ⟨le_max_left _ _, max_le zero_le_one (min_le_right _ _)⟩

private lemma clamp_of_mem {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) : clamp s = s := by
  rw [clamp, min_eq_left hs.2, max_eq_right hs.1]

private lemma clamp_cont : Continuous clamp := by unfold clamp; fun_prop

private lemma clamp_norm (s : ℝ) : ‖((clamp s : ℝ) : ℂ)‖ ≤ 1 := by
  rw [Complex.norm_real, Real.norm_of_nonneg (clamp_mem s).1]; exact (clamp_mem s).2

/-- The segment from `w` to `w + k`. -/
private noncomputable def seg (hm : H.Max i) (w : PosFrame H i)
    {k : Fin i → V} (hk : H.gram k w.1 = 0)
    (hwk : H.Pos (w.1 + k)) (s : ℝ) : PosFrame H i :=
  ⟨w.1 + ((clamp s : ℝ) : ℂ) • k, H.pos_segment hm w.2 hk hwk (clamp_norm s)⟩

private lemma seg_cont [ContinuousAdd V] [ContinuousSMul ℂ V] (hm : H.Max i) (w : PosFrame H i)
    {k : Fin i → V} (hk : H.gram k w.1 = 0) (hwk : H.Pos (w.1 + k)) :
    Continuous (seg hm w hk hwk) := by
  refine Continuous.subtype_mk ?_ _
  exact continuous_const.add ((continuous_ofReal.comp clamp_cont).smul continuous_const)

private lemma seg_zero (hm : H.Max i) (w : PosFrame H i) {k : Fin i → V} (hk : H.gram k w.1 = 0)
    (hwk : H.Pos (w.1 + k)) : seg hm w hk hwk 0 = w := by
  apply Subtype.ext
  simp [seg, clamp]

private lemma seg_one (hm : H.Max i) (w : PosFrame H i) {k : Fin i → V} (hk : H.gram k w.1 = 0)
    (hwk : H.Pos (w.1 + k)) : seg hm w hk hwk 1 = ⟨w.1 + k, hwk⟩ := by
  apply Subtype.ext
  simp [seg, clamp]

private lemma exists_normal (hm : H.Max i) (u w : PosFrame H i) : ∃ (A : Matrix (Fin i) (Fin i) ℂ)
    (hA : A.det ≠ 0) (k : Fin i → V) (_ : H.gram k w.1 = 0) (hwk : H.Pos (w.1 + k)),
    u.act A hA = ⟨w.1 + k, hwk⟩ := by
  obtain ⟨A, hA, h1⟩ := H.exists_norm hm u.2 w.2
  refine ⟨A, hA, HermForm.act u.1 A - w.1, ?_, ?_, ?_⟩
  · ext a b
    have := congrFun (congrFun h1 a) b
    simp only [gram, Pi.sub_apply, H.sub_left, Matrix.zero_apply] at this ⊢
    rw [this, sub_self]
  · rw [add_sub_cancel]; exact u.2.act H hA
  · apply Subtype.ext
    simp [PosFrame.act]

private lemma gram_add_smul_left (u v w : Fin i → V) (c : ℂ) :
    H.gram (u + c • v) w = c • H.gram v w + H.gram u w := by
  ext a b
  simp [gram, H.add_left, H.smul_left, add_comm]

namespace ArgLift

variable {w : PosFrame H i}

private lemma f_seg_sub [ContinuousAdd V] [ContinuousSMul ℂ V] (hm : H.Max i) (L : ArgLift H i w)
    {k : Fin i → V} (hk : H.gram k w.1 = 0) (hwk : H.Pos (w.1 + k)) :
    |L.f ⟨w.1 + k, hwk⟩ - L.f w| ≤ i * (Real.pi / 2) := by
  classical
  set G1 := H.gram (fun a => L.g (k a)) w.1 with hG1
  set G0 := H.gram (fun a => L.g (w.1 a)) w.1 with hG0
  set P : Polynomial ℂ := (((Polynomial.X : Polynomial ℂ) • G1.map Polynomial.C +
    G0.map Polynomial.C)).det with hP
  have hev : ∀ z : ℂ, P.eval z = (H.gram (fun a => L.g ((w.1 + z • k) a)) w.1).det := by
    intro z
    have e1 : (fun a => L.g ((w.1 + z • k) a)) =
        (fun a => L.g (w.1 a)) + z • (fun a => L.g (k a)) := by
      funext a; simp
    rw [e1, gram_add_smul_left, hP, ← Polynomial.coe_evalRingHom, RingHom.map_det]
    congr 1
    ext a b
    simp [hG1, hG0]
    ring
  have h1 := poly_arg_bound (P := P) (i := i) ?_ ?_
    (φ := fun s => L.f (seg hm w hk hwk s) - L.f w) ?_ ?_ ?_
  · simpa [seg_one] using h1
  · have := Polynomial.natDegree_det_X_add_C_le G1 G0
    simpa using this
  · intro z hz
    rw [hev]
    exact H.det_ne_zero hm (moveFrame L.iso ⟨_, H.pos_segment hm w.2 hk hwk hz⟩).2 w.2
  · exact ((L.fc.comp (seg_cont hm w hk hwk)).sub continuous_const).continuousOn
  · simp [seg_zero]
  · intro t ht
    obtain ⟨r, hr, e⟩ := L.phase (seg hm w hk hwk t)
    obtain ⟨r0, hr0, e0⟩ := L.phase w
    have e1 : (seg hm w hk hwk t).1 = w.1 + (t : ℂ) • k := by
      simp [seg, clamp_of_mem ht]
    have e2 : H.gram (w.1 + (t : ℂ) • k) w.1 = H.gram w.1 w.1 := by
      rw [gram_add_smul_left, hk, smul_zero, zero_add]
    refine ⟨r / r0, by positivity, ?_⟩
    have hr0' : (r0 : ℂ) ≠ 0 := by exact_mod_cast hr0.ne'
    have e3 : P.eval 0 = (H.gram (fun a => L.g (w.1 a)) w.1).det := by
      rw [hev]; simp
    have e4 : P.eval (t : ℂ) = (H.gram (fun a => L.g ((seg hm w hk hwk t).1 a)) w.1).det := by
      rw [hev, e1]
    rw [e4, e, e3, e0, e1, e2]
    push_cast
    rw [mul_sub, exp_sub]
    field_simp [exp_ne_zero]

/-- The argument function of a lift varies by at most `i * π / 2` from the base frame. -/
private lemma osc [ContinuousAdd V] [ContinuousSMul ℂ V] (hm : H.Max i) (L : ArgLift H i w)
    (u : PosFrame H i) :
    |L.f u - L.f w| ≤ i * (Real.pi / 2) := by
  obtain ⟨A, hA, k, hk, hwk, e⟩ := exists_normal hm u w
  rw [← L.inv u A hA, e]
  exact L.f_seg_sub hm hk hwk

/-- The quasi-morphism. -/
private def value (L : ArgLift H i w) : ℝ := L.f w

private lemma value_mul [ContinuousAdd V] [ContinuousSMul ℂ V] (hm : H.Max i) (L M : ArgLift H i w)
    :
    |(L * M).value - L.value - M.value| ≤ i * (Real.pi / 2) := by
  have := L.osc hm (M.move w)
  simp only [value, mul_f]
  convert this using 2
  ring

private lemma value_of_fix [ContinuousAdd V] [ContinuousSMul ℂ V] (hm : H.Max i) (L : ArgLift H i w)
    (u : PosFrame H i) (h : L.f u = 0) : |L.value| ≤ i * (Real.pi / 2) := by
  have := L.osc hm u
  rwa [h, zero_sub, abs_neg] at this

private lemma f_int (L M : ArgLift H i w) (hg : L.g = M.g) (hm : H.Max i) (u : PosFrame H i) :
    ∃ n : ℤ, L.f u - M.f u = n * (2 * Real.pi) := by
  obtain ⟨r1, h1, e1⟩ := L.phase u
  obtain ⟨r2, h2, e2⟩ := M.phase u
  rw [hg, e2] at e1
  have hz : (H.gram u.1 w.1).det ≠ 0 := H.det_ne_zero hm u.2 w.2
  have e3 := mul_right_cancel₀ hz e1
  have e4 : r1 = r2 := by
    have := congrArg norm e3
    rw [norm_mul, norm_mul, mul_comm I, mul_comm I, norm_exp_ofReal_mul_I,
      norm_exp_ofReal_mul_I, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg h1.le,
      Real.norm_of_nonneg h2.le] at this
    linarith
  subst e4
  have e5 : exp (I * L.f u) = exp (I * M.f u) :=
    (mul_left_cancel₀ (by exact_mod_cast h1.ne') e3).symm
  rw [Complex.exp_eq_exp_iff_exists_int] at e5
  obtain ⟨n, hn⟩ := e5
  refine ⟨n, ?_⟩
  have : I * ((L.f u : ℂ) - M.f u) = I * (n * (2 * Real.pi)) := by
    rw [mul_sub, hn]; ring
  have := mul_left_cancel₀ I_ne_zero this
  exact_mod_cast this

/-- Two lifts of the same isometry that agree at one frame are equal. -/
private lemma eq_of_f_eq [ContinuousAdd V] [ContinuousSMul ℂ V] (hm : H.Max i) (L M : ArgLift H i w)
    (hg : L.g = M.g) (u0 : PosFrame H i) (h0 : L.f u0 = M.f u0) : L = M := by
  have key : ∀ u : PosFrame H i, L.f u - M.f u = L.f w - M.f w := by
    intro u
    obtain ⟨A, hA, k, hk, hwk, e⟩ := exists_normal hm u w
    rw [← L.inv u A hA, ← M.inv u A hA, e]
    have hpre : IsPreconnected (Icc (0 : ℝ) 1) := isPreconnected_Icc
    have hcon := hpre.image (fun s => (L.f (seg hm w hk hwk s) - M.f (seg hm w hk hwk s)) /
      (2 * Real.pi)) (((L.fc.comp (seg_cont hm w hk hwk)).sub
        (M.fc.comp (seg_cont hm w hk hwk))).div_const _).continuousOn
    have hsub : (fun s => (L.f (seg hm w hk hwk s) - M.f (seg hm w hk hwk s)) /
      (2 * Real.pi)) '' Icc 0 1 ⊆ range ((↑) : ℤ → ℝ) := by
      rintro _ ⟨t, ht, rfl⟩
      obtain ⟨n, hn⟩ := f_int L M hg hm (seg hm w hk hwk t)
      refine ⟨n, ?_⟩
      simp only [hn]; field_simp
    have hss := (Set.Countable.isTotallyDisconnected (countable_range ((↑) : ℤ → ℝ))) _ hsub hcon
    have h5 := hss (mem_image_of_mem _ (⟨zero_le_one, le_rfl⟩ : (1 : ℝ) ∈ Icc (0 : ℝ) 1))
      (mem_image_of_mem _ (⟨le_rfl, zero_le_one⟩ : (0 : ℝ) ∈ Icc (0 : ℝ) 1))
    simp only [seg_zero, seg_one] at h5
    have hpi : (2 * Real.pi) ≠ 0 := by positivity
    field_simp at h5
    exact h5
  apply ArgLift.ext hg
  funext u
  have h1 := key u
  have h2 := key u0
  linarith

end ArgLift

end

section

open Set Complex HermForm MeasureTheory

/-- Exponential of the integral of a logarithmic derivative. -/
private lemma exp_integral_logDeriv {P P' : ℝ → ℂ} (hP : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivAt P (P' s) s)
    (h0 : ∀ s ∈ Icc (0 : ℝ) 1, P s ≠ 0) {J : ℝ → ℂ} (hJ : Continuous J)
    (hJ2 : ∀ s ∈ Icc (0 : ℝ) 1, J s = P' s / P s) :
    P 1 = P 0 * exp (∫ s in (0 : ℝ)..1, J s) := by
  set G : ℝ → ℂ := fun t => P t * exp (-∫ s in (0 : ℝ)..t, J s) with hG
  have hd : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt G 0 t := by
    intro t ht
    have h1 : HasDerivAt (fun t => ∫ s in (0 : ℝ)..t, J s) (J t) t :=
      intervalIntegral.integral_hasDerivAt_right (hJ.intervalIntegrable _ _)
        (hJ.stronglyMeasurableAtFilter _ _) hJ.continuousAt
    have h2 := (hP t ht).mul h1.neg.cexp
    convert h2 using 1
    rw [hJ2 t ht]
    field_simp [h0 t ht]
    ring
  have h1 : G 1 = G 0 := by
    have := constant_of_has_deriv_right_zero (f := G) (a := 0) (b := 1)
      (fun t ht => (hd t ht).continuousAt.continuousWithinAt)
      (fun t ht => (hd t ⟨ht.1, ht.2.le⟩).hasDerivWithinAt)
    exact this 1 ⟨zero_le_one, le_rfl⟩
  simp only [hG, intervalIntegral.integral_same, neg_zero, exp_zero, mul_one] at h1
  rw [← h1, mul_assoc, ← exp_add]; simp

variable {V : Type*} [AddCommGroup V] [Module ℂ V] [TopologicalSpace V] {i : ℕ}
variable {H : HermForm V}

private lemma gram_act_right (u v : Fin i → V) (A : Matrix (Fin i) (Fin i) ℂ) :
    H.gram u (HermForm.act v A) = H.gram u v * A.map star := by
  ext a b
  simp [gram, HermForm.act, H.sum_right, H.smul_right, Matrix.mul_apply, mul_comm]

private lemma gram_cont (v : Fin i → V) : Continuous (fun u : PosFrame H i => H.gram u.1 v) := by
  refine continuous_matrix (fun a b => ?_)
  exact H.cont.comp (f := fun u : PosFrame H i => (u.1 a, v b))
    (((continuous_apply a).comp continuous_subtype_val).prodMk continuous_const)

private lemma gram_add_smul_right (u v w : Fin i → V) (s : ℝ) :
    H.gram u (w + (s : ℂ) • v) = H.gram u w + (s : ℂ) • H.gram u v := by
  ext a b
  change H.h (u a) (w b + (s : ℂ) • v b) = H.h (u a) (w b) + (s : ℂ) * H.h (u a) (v b)
  rw [H.add_right, H.smul_right]
  simp

/-- The polynomial `s ↦ det (gram u (w + s k))` (for real `s`). -/
private noncomputable def segPoly (H : HermForm V) (k w u : Fin i → V) : Polynomial ℂ :=
  ((Polynomial.X : Polynomial ℂ) • (H.gram u k).map Polynomial.C +
    (H.gram u w).map Polynomial.C).det

private lemma segPoly_eval (k w u : Fin i → V) (z : ℂ) :
    (segPoly H k w u).eval z = (z • H.gram u k + H.gram u w).det := by
  rw [segPoly, ← Polynomial.coe_evalRingHom, RingHom.map_det]
  congr 1
  ext a b
  simp
  ring

private lemma segPoly_eval' (k w u : Fin i → V) (s : ℝ) :
    (segPoly H k w u).eval (s : ℂ) = (H.gram u (w + (s : ℂ) • k)).det := by
  rw [segPoly_eval, gram_add_smul_right, add_comm]

private lemma segPoly_natDegree (k w u : Fin i → V) : (segPoly H k w u).natDegree ≤ i := by
  simpa [segPoly] using Polynomial.natDegree_det_X_add_C_le (H.gram u k) (H.gram u w)

private lemma segPoly_coeff_cont (k w : Fin i → V) (n : ℕ) :
    Continuous (fun u : PosFrame H i => (segPoly H k w u.1).coeff n) := by
  classical
  have h1 : ∀ u : PosFrame H i, segPoly H k w u.1 = ∑ σ : Equiv.Perm (Fin i), Polynomial.C
      (((Equiv.Perm.sign σ : ℤ) : ℂ)) *
      ∏ a : Fin i, (Polynomial.X * Polynomial.C (H.gram u.1 k (σ a) a) +
        Polynomial.C (H.gram u.1 w (σ a) a)) := by
    intro u
    rw [segPoly, Matrix.det_apply']
    refine Finset.sum_congr rfl (fun σ _ => ?_)
    simp
  have h2 : ∀ (S : Finset (Fin i)) (σ : Equiv.Perm (Fin i)) (n : ℕ),
      Continuous (fun u : PosFrame H i => (∏ a ∈ S, (Polynomial.X * Polynomial.C
        (H.gram u.1 k (σ a) a) + Polynomial.C (H.gram u.1 w (σ a) a))).coeff n) := by
    intro S σ
    induction S using Finset.induction_on with
    | empty => intro n; simp only [Finset.prod_empty]; exact continuous_const
    | insert a S ha ih =>
      intro n
      simp only [Finset.prod_insert ha, add_mul, Polynomial.coeff_add]
      refine Continuous.add ?_ ?_
      · cases n with
        | zero =>
          simp only [mul_assoc, Polynomial.coeff_X_mul_zero]
          exact continuous_const
        | succ n =>
          simp only [mul_assoc, Polynomial.coeff_X_mul, Polynomial.coeff_C_mul]
          exact (((gram_cont k).matrix_elem (σ a) a)).mul (ih n)
      · simp only [Polynomial.coeff_C_mul]
        exact (((gram_cont w).matrix_elem (σ a) a)).mul (ih n)
  simp only [h1, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul]
  exact continuous_finsetSum _ (fun σ _ => continuous_const.mul (h2 Finset.univ σ n))

private lemma eval_clamp_cont (T : PosFrame H i → Polynomial ℂ)
    (hT : ∀ n, Continuous fun u => (T u).coeff n)
    (hTd : ∀ u, (T u).natDegree ≤ i) :
    Continuous (fun p : PosFrame H i × ℝ => (T p.1).eval ((clamp p.2 : ℝ) : ℂ)) := by
  have : ∀ p : PosFrame H i × ℝ, (T p.1).eval ((clamp p.2 : ℝ) : ℂ) =
      ∑ n ∈ Finset.range (i + 1), (T p.1).coeff n * ((clamp p.2 : ℝ) : ℂ) ^ n := by
    intro p
    exact Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le (hTd p.1)) _
  simp only [this]
  refine continuous_finsetSum _ (fun n _ => ((hT n).comp continuous_fst).mul ?_)
  exact (continuous_ofReal.comp (clamp_cont.comp continuous_snd)).pow n

/-- The logarithmic derivative of `segPoly`. -/
private noncomputable def segLogDeriv (H : HermForm V) (k w : Fin i → V) (u : PosFrame H i) (s : ℝ)
    : ℂ :=
  (Polynomial.derivative (segPoly H k w u.1)).eval ((clamp s : ℝ) : ℂ) /
    (segPoly H k w u.1).eval ((clamp s : ℝ) : ℂ)

private lemma segLogDeriv_cont {k w : Fin i → V}
    (hne : ∀ (u : PosFrame H i) (s : ℝ), (segPoly H k w u.1).eval ((clamp s : ℝ) : ℂ) ≠ 0) :
    Continuous (Function.uncurry (segLogDeriv H k w)) := by
  refine Continuous.div (eval_clamp_cont (fun u => Polynomial.derivative (segPoly H k w u.1)) ?_ ?_)
    (eval_clamp_cont (fun u => segPoly H k w u.1) (segPoly_coeff_cont k w)
      (fun u => segPoly_natDegree k w u.1))
    (fun p => hne p.1 p.2)
  · intro n
    simp only [Polynomial.coeff_derivative]
    exact (segPoly_coeff_cont k w (n + 1)).mul continuous_const
  · intro u
    exact (Polynomial.natDegree_derivative_le _).trans
      ((Nat.sub_le _ _).trans (segPoly_natDegree k w u.1))

private lemma poly_real_deriv (P : Polynomial ℂ) (s : ℝ) :
    HasDerivAt (fun s : ℝ => P.eval (s : ℂ)) (P.derivative.eval (s : ℂ)) s :=
  (P.hasDerivAt (s : ℂ)).comp_ofReal

private lemma poly_exp (P : Polynomial ℂ) (hne : ∀ s : ℝ, P.eval ((clamp s : ℝ) : ℂ) ≠ 0)
    {J : ℝ → ℂ}
    (hJ : Continuous J) (hJ2 : ∀ s, J s = P.derivative.eval ((clamp s : ℝ) : ℂ) /
      P.eval ((clamp s : ℝ) : ℂ)) :
    P.eval 1 = P.eval 0 * exp (∫ s in (0 : ℝ)..1, J s) := by
  have h := exp_integral_logDeriv (P := fun s : ℝ => P.eval (s : ℂ))
    (P' := fun s : ℝ => P.derivative.eval (s : ℂ)) (J := J)
    (fun s _ => poly_real_deriv P s)
    (fun s hs => by have := hne s; rwa [clamp_of_mem hs] at this) hJ
    (fun s hs => by rw [hJ2, clamp_of_mem hs])
  simpa using h

private lemma segLogDeriv_exp {k w : Fin i → V}
    (hne : ∀ (u : PosFrame H i) (s : ℝ), (segPoly H k w u.1).eval ((clamp s : ℝ) : ℂ) ≠ 0)
      (u : PosFrame H i) :
    (segPoly H k w u.1).eval 1 = (segPoly H k w u.1).eval 0 *
      exp (∫ s in (0 : ℝ)..1, segLogDeriv H k w u s) :=
  poly_exp (J := segLogDeriv H k w u) (segPoly H k w u.1) (hne u)
    ((segLogDeriv_cont hne).uncurry_left u)
    (fun s => by rw [segLogDeriv])

private lemma segLogDeriv_act {k w : Fin i → V} (u : PosFrame H i) (T : Matrix (Fin i) (Fin i) ℂ)
    (hT : T.det ≠ 0) :
    segLogDeriv H k w (u.act T hT) = segLogDeriv H k w u := by
  have h1 : segPoly H k w (u.act T hT).1 = Polynomial.C T.det * segPoly H k w u.1 := by
    apply Polynomial.funext
    intro z
    rw [segPoly_eval, Polynomial.eval_mul, Polynomial.eval_C, segPoly_eval]
    have : z • H.gram (u.act T hT).1 k + H.gram (u.act T hT).1 w =
        T.transpose * (z • H.gram u.1 k + H.gram u.1 w) := by
      simp only [PosFrame.act, H.gram_act_left, Matrix.mul_add, Matrix.mul_smul]
    rw [this, Matrix.det_mul, Matrix.det_transpose]
  funext s
  simp only [segLogDeriv, h1, Polynomial.derivative_C_mul, Polynomial.eval_mul, Polynomial.eval_C]
  rw [mul_div_mul_left _ _ hT]

/-- Continuous choice of the argument of `det (gram u w) / det (gram u u0)`. -/
private lemma exists_arg (hm : H.Max i) (w u0 : PosFrame H i) : ∃ (F : PosFrame H i → ℝ) (c : ℂ),
    c ≠ 0 ∧
    Continuous F ∧ (∀ (u : PosFrame H i) (A : Matrix (Fin i) (Fin i) ℂ) (hA : A.det ≠ 0),
      F (u.act A hA) = F u) ∧
    ∀ u : PosFrame H i, ∃ r : ℝ, 0 < r ∧
      (H.gram u.1 w.1).det = r * exp (I * F u) * c * (H.gram u.1 u0.1).det := by
  classical
  obtain ⟨A, hA, k, hk, hwk, e⟩ := exists_normal hm u0 w
  have hne : ∀ (u : PosFrame H i) (s : ℝ), (segPoly H k w.1 u.1).eval ((clamp s : ℝ) : ℂ) ≠ 0 := by
    intro u s
    rw [segPoly_eval']
    exact H.det_ne_zero hm u.2 (H.pos_segment hm w.2 hk hwk (clamp_norm s))
  refine ⟨fun u => - (∫ s in (0 : ℝ)..1, segLogDeriv H k w.1 u s).im, star A.det, star_ne_zero.2 hA,
    ?_, ?_, ?_⟩
  · exact (continuous_im.comp
      (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (segLogDeriv_cont hne)
        0 1)).neg
  · intro u T hT
    beta_reduce
    rw [segLogDeriv_act]
  · intro u
    have h3 := segLogDeriv_exp hne u
    beta_reduce
    generalize (∫ s in (0 : ℝ)..1, segLogDeriv H k w.1 u s) = K at h3 ⊢
    refine ⟨Real.exp (-K.re), Real.exp_pos _, ?_⟩
    have h1 : (segPoly H k w.1 u.1).eval 0 = (H.gram u.1 w.1).det := by rw [segPoly_eval]; simp
    have h2 : (segPoly H k w.1 u.1).eval 1 = (H.gram u.1 u0.1).det * star A.det := by
      have := segPoly_eval' (H := H) k w.1 u.1 1
      simp only [ofReal_one, one_smul] at this
      rw [this]
      have h3 : w.1 + k = HermForm.act u0.1 A := congrArg Subtype.val e.symm
      rw [h3, gram_act_right, Matrix.det_mul]
      congr 1
      exact (RingHom.map_det (starRingEnd ℂ) A).symm
    rw [h1, h2] at h3
    have h4 : (H.gram u.1 w.1).det = (H.gram u.1 u0.1).det * star A.det * exp (-K) := by
      rw [h3, mul_assoc, ← exp_add]; simp
    rw [h4]
    have h5 : exp (-K) = (Real.exp (-K.re) : ℂ) * exp (I * ((-K.im : ℝ) : ℂ)) := by
      rw [ofReal_exp, ← exp_add]
      congr 1
      apply Complex.ext <;> simp
    rw [h5]; push_cast; ring

/-- An isometry fixing a positive frame `u0` has a lift vanishing at `u0`. -/
private lemma exists_lift (hm : H.Max i) (w u0 : PosFrame H i) (g : V ≃ₗ[ℂ] V)
    (iso : ∀ x y, H.h (g x) (g y) = H.h x y) (gc : Continuous g) (gc' : Continuous g.symm)
    (h0 : ∀ a, g (u0.1 a) = u0.1 a) : ∃ L : ArgLift H i w, L.g = g ∧ L.f u0 = 0 := by
  obtain ⟨F, c, hc, hF, hF2, hF3⟩ := exists_arg hm w u0
  refine ⟨{
    g := g
    f := fun u => F (moveFrame iso u) - F u
    iso := iso
    gc := gc
    gc' := gc'
    fc := (hF.comp (moveFrame_cont iso gc)).sub hF
    phase := fun u => ?_
    inv := fun u A hA => ?_ }, rfl, ?_⟩
  · obtain ⟨r1, h1, e1⟩ := hF3 (moveFrame iso u)
    obtain ⟨r2, h2, e2⟩ := hF3 u
    refine ⟨r1 / r2, by positivity, ?_⟩
    have e3 : (H.gram (moveFrame iso u).1 u0.1).det = (H.gram u.1 u0.1).det := by
      congr 1
      ext a b
      have := iso (u.1 a) (u0.1 b)
      rw [h0] at this
      exact this
    have e4 : (H.gram (fun a => g (u.1 a)) w.1).det = (H.gram (moveFrame iso u).1 w.1).det := rfl
    rw [e4, e1, e3, e2]
    have hr : (r2 : ℂ) ≠ 0 := by exact_mod_cast h2.ne'
    push_cast
    rw [mul_sub, exp_sub]
    field_simp [exp_ne_zero]
  · have : moveFrame iso (u.act A hA) = (moveFrame iso u).act A hA := Subtype.ext (act_map g u.1 A)
    rw [this, hF2, hF2]
  · have : moveFrame iso u0 = u0 := Subtype.ext (funext h0)
    simp [this]

end

/-! ### Reflections with the Temperley–Lieb relations -/

section

open Set Complex HermForm

variable {V : Type*} [AddCommGroup V] [Module ℂ V] [TopologicalSpace V] {i : ℕ}
variable {H : HermForm V}

/-- Vectors with the Gram matrix of the Temperley-Lieb representation. -/
private structure TLData (H : HermForm V) (m : ℕ) (δ : ℝ) (μ : ℂ) (e : ℕ → V) : Prop where
  mu1 : μ * star μ = 1
  mu2 : μ + star μ = δ
  self : ∀ k < m, H.h (e k) (e k) = -δ
  adj : ∀ k, k + 1 < m → H.h (e k) (e (k + 1)) = 1
  far : ∀ j k, j + 2 ≤ k → k < m → H.h (e j) (e k) = 0

variable {m : ℕ} {δ : ℝ} {μ : ℂ} {e : ℕ → V}

private lemma TLData.adj' (D : TLData H m δ μ e) {k : ℕ} (hk : k + 1 < m) :
    H.h (e (k + 1)) (e k) = 1 := by rw [H.conj (e k), D.adj k hk, star_one]

private lemma TLData.far' (D : TLData H m δ μ e) {j k : ℕ} (h : j + 2 ≤ k) (hk : k < m) :
    H.h (e k) (e j) = 0 := by rw [H.conj (e j), D.far j k h hk, star_zero]

private lemma TLData.mu3 (D : TLData H m δ μ e) : μ ^ 2 - δ * μ + 1 = 0 := by
  have h1 := D.mu1
  have h2 := D.mu2
  linear_combination μ * h2 - h1

/-- The complex reflection attached to `e k`. -/
private noncomputable def tlMap (H : HermForm V) (c : ℂ) (v : V) : V →ₗ[ℂ] V where
  toFun x := x + (c * H.h x v) • v
  map_add' x y := by rw [H.add_left, mul_add, add_smul]; abel
  map_smul' a x := by
    rw [H.smul_left, RingHom.id_apply, smul_add, smul_smul]; congr 2; ring

private lemma tlMap_apply (c : ℂ) (v x : V) : tlMap H c v x = x + (c * H.h x v) • v := rfl

private lemma tlMap_refl (D : TLData H m δ μ e) {k : ℕ} (hk : k < m) (x : V) :
    tlMap H (star μ) (e k) (tlMap H μ (e k) x) = x := by
  simp only [tlMap_apply, H.add_left, H.smul_left, D.self k hk]
  rw [add_assoc, ← add_smul]
  have h1 := D.mu1
  have h2 := D.mu2
  have : μ * H.h x (e k) + star μ * (H.h x (e k) + μ * H.h x (e k) * -δ) = 0 := by
    linear_combination H.h x (e k) * h2 - δ * H.h x (e k) * h1
  rw [this, zero_smul, add_zero]

private lemma tlMap_refl' (D : TLData H m δ μ e) {k : ℕ} (hk : k < m) (x : V) :
    tlMap H μ (e k) (tlMap H (star μ) (e k) x) = x := by
  simp only [tlMap_apply, H.add_left, H.smul_left, D.self k hk]
  rw [add_assoc, ← add_smul]
  have h1 := D.mu1
  have h2 := D.mu2
  have : star μ * H.h x (e k) + μ * (H.h x (e k) + star μ * H.h x (e k) * -δ) = 0 := by
    linear_combination H.h x (e k) * h2 - δ * H.h x (e k) * h1
  rw [this, zero_smul, add_zero]

/-- The reflection as a linear equivalence. -/
private noncomputable def tlEquiv (D : TLData H m δ μ e) {k : ℕ} (hk : k < m) : V ≃ₗ[ℂ] V :=
  LinearEquiv.ofLinearMap (tlMap H μ (e k)) (tlMap H (star μ) (e k))
    (LinearMap.ext fun x => tlMap_refl' D hk x) (LinearMap.ext fun x => tlMap_refl D hk x)

private lemma tlEquiv_apply (D : TLData H m δ μ e) {k : ℕ} (hk : k < m) (x : V) :
    tlEquiv D hk x = x + (μ * H.h x (e k)) • e k := rfl

private lemma tlMap_iso (D : TLData H m δ μ e) {k : ℕ} (hk : k < m) (x y : V) :
    H.h (tlEquiv D hk x) (tlEquiv D hk y) = H.h x y := by
  simp only [tlEquiv_apply, H.add_left, H.add_right, H.smul_left, H.smul_right, D.self k hk]
  have h1 := D.mu1
  have h2 := D.mu2
  rw [H.conj y (e k), star_mul']
  linear_combination (H.h x (e k) * star (H.h y (e k))) * h2 -
    δ * (H.h x (e k) * star (H.h y (e k))) * h1

private lemma tlMap_cont [ContinuousAdd V] [ContinuousSMul ℂ V] (c : ℂ) (v : V) :
    Continuous (tlMap H c v) := by
  have : Continuous fun x : V => H.h x v :=
    H.cont.comp (f := fun x : V => (x, v)) (continuous_id.prodMk continuous_const)
  exact continuous_id.add ((continuous_const.mul this).smul continuous_const)

private lemma tlMap_comm (D : TLData H m δ μ e) {j k : ℕ} (h : j + 2 ≤ k) (hk : k < m) (x : V) :
    tlEquiv D (show j < m by omega) (tlEquiv D hk x) =
      tlEquiv D hk (tlEquiv D (show j < m by omega) x) := by
  simp only [tlEquiv_apply, H.add_left, H.smul_left, D.far j k h hk, D.far' h hk, mul_zero,
    add_zero]
  abel

private lemma tlMap_braid (D : TLData H m δ μ e) {k : ℕ} (hk : k + 1 < m) (x : V) :
    tlEquiv D (show k < m by omega) (tlEquiv D hk (tlEquiv D (show k < m by omega) x)) =
      tlEquiv D hk (tlEquiv D (show k < m by omega) (tlEquiv D hk x)) := by
  simp only [tlEquiv_apply, H.add_left, H.smul_left, D.self k (by omega), D.self (k + 1) hk,
    D.adj k hk, D.adj' hk]
  have h3 := D.mu3
  set a := H.h x (e k)
  set b := H.h x (e (k + 1))
  have e1 : μ * a + μ * (a + μ * a * -δ + μ * (b + μ * a * 1) * 1) =
      μ * (a + μ * b * 1) := by linear_combination (μ * a) * h3
  have e2 : μ * (b + μ * a * 1) = μ * b + μ * (b + μ * b * -δ + μ * (a + μ * b * 1) * 1) := by
    linear_combination (-μ * b) * h3
  have l1 : x + (μ * a) • e k + (μ * (b + μ * a * 1)) • e (k + 1) +
      (μ * (a + μ * a * -δ + μ * (b + μ * a * 1) * 1)) • e k =
      x + (μ * a + μ * (a + μ * a * -δ + μ * (b + μ * a * 1) * 1)) • e k +
        (μ * (b + μ * a * 1)) • e (k + 1) := by
    rw [add_smul]; abel
  have l2 : x + (μ * b) • e (k + 1) + (μ * (a + μ * b * 1)) • e k +
      (μ * (b + μ * b * -δ + μ * (a + μ * b * 1) * 1)) • e (k + 1) =
      x + (μ * (a + μ * b * 1)) • e k +
        (μ * b + μ * (b + μ * b * -δ + μ * (a + μ * b * 1) * 1)) • e (k + 1) := by
    rw [add_smul]; abel
  rw [l1, l2, e1, ← e2]

/-- A lift takes the same value at two frames that it fixes. -/
private lemma ArgLift.fix_eq [ContinuousAdd V] [ContinuousSMul ℂ V] (hm : H.Max i)
    {w : PosFrame H i}
    (L : ArgLift H i w) (u0 u1 : PosFrame H i) (h0 : ∀ a, L.g (u0.1 a) = u0.1 a)
    (h1 : ∀ a, L.g (u1.1 a) = u1.1 a) : L.f u1 = L.f u0 := by
  obtain ⟨A, hA, k, hk, hwk, e⟩ := exists_normal hm u1 u0
  rw [← L.inv u1 A hA, e]
  have h2 : ∀ a, L.g ((u0.1 + k) a) = (u0.1 + k) a := by
    intro a
    have h3 : u0.1 + k = HermForm.act u1.1 A := congrArg Subtype.val e.symm
    rw [h3]
    simp only [HermForm.act, map_sum, map_smul, h1]
  have h3 : ∀ a, L.g (k a) = k a := by
    intro a
    have := h2 a
    rw [Pi.add_apply, map_add, h0] at this
    exact add_left_cancel this
  have hfix : ∀ s a, L.g ((seg hm u0 hk hwk s).1 a) = (seg hm u0 hk hwk s).1 a := by
    intro s a
    change L.g (u0.1 a + ((clamp s : ℝ) : ℂ) • k a) = u0.1 a + ((clamp s : ℝ) : ℂ) • k a
    rw [map_add, map_smul, h0, h3]
  have hint : ∀ s, ∃ n : ℤ, L.f (seg hm u0 hk hwk s) = n * (2 * Real.pi) := by
    intro s
    obtain ⟨r, hr, e1⟩ := L.phase (seg hm u0 hk hwk s)
    rw [funext (hfix s)] at e1
    have hz : (H.gram (seg hm u0 hk hwk s).1 w.1).det ≠ 0 :=
      H.det_ne_zero hm (seg hm u0 hk hwk s).2 w.2
    have e2 : (r : ℂ) * exp (I * L.f (seg hm u0 hk hwk s)) = 1 := by
      apply mul_right_cancel₀ hz
      rw [one_mul, ← e1]
    have e3 : r = 1 := by
      have := congrArg norm e2
      rw [norm_mul, mul_comm I, norm_exp_ofReal_mul_I, Complex.norm_real,
        Real.norm_of_nonneg hr.le, norm_one, mul_one] at this
      exact this
    rw [e3, ofReal_one, one_mul, Complex.exp_eq_one_iff] at e2
    obtain ⟨n, hn⟩ := e2
    refine ⟨n, ?_⟩
    have : I * (L.f (seg hm u0 hk hwk s) : ℂ) = I * (n * (2 * Real.pi)) := by rw [hn]; ring
    have := mul_left_cancel₀ I_ne_zero this
    exact_mod_cast this
  have hpre : IsPreconnected (Icc (0 : ℝ) 1) := isPreconnected_Icc
  have hcon := hpre.image (fun s => (L.f (seg hm u0 hk hwk s)) / (2 * Real.pi))
    ((L.fc.comp (seg_cont hm u0 hk hwk)).div_const _).continuousOn
  have hsub : (fun s => (L.f (seg hm u0 hk hwk s)) / (2 * Real.pi)) '' Icc 0 1 ⊆
      range ((↑) : ℤ → ℝ) := by
    rintro _ ⟨t, ht, rfl⟩
    obtain ⟨n, hn⟩ := hint t
    refine ⟨n, ?_⟩
    simp only [hn]; field_simp
  have hss := (Set.Countable.isTotallyDisconnected (countable_range ((↑) : ℤ → ℝ))) _ hsub hcon
  have h5 := hss (mem_image_of_mem _ (⟨zero_le_one, le_rfl⟩ : (1 : ℝ) ∈ Icc (0 : ℝ) 1))
    (mem_image_of_mem _ (⟨le_rfl, zero_le_one⟩ : (0 : ℝ) ∈ Icc (0 : ℝ) 1))
  simp only [seg_zero, seg_one] at h5
  have hpi : (2 * Real.pi) ≠ 0 := by positivity
  field_simp at h5
  exact h5

/-- Lifts of the reflections, normalised to vanish at the frames orthogonal to `e k`. -/
private structure IsReflectionLift (D : TLData H m δ μ e) {w : PosFrame H i} (s : ℕ → ArgLift H i w)
    : Prop where
  g : ∀ k (hk : k < m), (s k).g = tlEquiv D hk
  f : ∀ k < m, ∀ u : PosFrame H i, (∀ a, H.h (u.1 a) (e k) = 0) → (s k).f u = 0

private lemma exists_reflection_lifts [ContinuousAdd V] [ContinuousSMul ℂ V] (hm : H.Max i)
    (w : PosFrame H i)
    (D : TLData H m δ μ e) (h1 : ∀ k < m, ∃ u : PosFrame H i, ∀ a, H.h (u.1 a) (e k) = 0) :
    ∃ s : ℕ → ArgLift H i w, IsReflectionLift D s := by
  have key : ∀ k, ∃ L : ArgLift H i w, ∀ hk : k < m, L.g = tlEquiv D hk ∧
      ∀ u : PosFrame H i, (∀ a, H.h (u.1 a) (e k) = 0) → L.f u = 0 := by
    intro k
    by_cases hk : k < m
    · obtain ⟨u0, hu0⟩ := h1 k hk
      have hfix : ∀ u : PosFrame H i, (∀ a, H.h (u.1 a) (e k) = 0) →
          ∀ a, tlEquiv D hk (u.1 a) = u.1 a := by
        intro u hu a
        rw [tlEquiv_apply, hu a, mul_zero, zero_smul, add_zero]
      obtain ⟨L, hL, hL0⟩ := exists_lift hm w u0 (tlEquiv D hk) (tlMap_iso D hk)
        (tlMap_cont μ (e k)) (tlMap_cont (star μ) (e k)) (hfix u0 hu0)
      refine ⟨L, fun _ => ⟨hL, fun u hu => ?_⟩⟩
      rw [L.fix_eq hm u0 u (by rw [hL]; exact hfix u0 hu0) (by rw [hL]; exact hfix u hu), hL0]
    · exact ⟨1, fun h => absurd h hk⟩
  choose s hs using key
  exact ⟨s, fun k hk => (hs k hk).1, fun k hk => (hs k hk).2⟩

private lemma IsReflectionLift.fix {D : TLData H m δ μ e} {w : PosFrame H i} {s : ℕ → ArgLift H i w}
    (hs : IsReflectionLift D s)
    {k : ℕ} (hk : k < m) (u : PosFrame H i) (hu : ∀ a, H.h (u.1 a) (e k) = 0) :
    (s k).move u = u ∧ (s k).f u = 0 := by
  refine ⟨Subtype.ext (funext fun a => ?_), hs.f k hk u hu⟩
  change (s k).g (u.1 a) = u.1 a
  rw [hs.g k hk, tlEquiv_apply, hu a, mul_zero, zero_smul, add_zero]

/-- The lifted reflections satisfy the braid relations. -/
private lemma IsReflectionLift.braidRel [ContinuousAdd V] [ContinuousSMul ℂ V] (hm : H.Max i)
    {D : TLData H m δ μ e} {w : PosFrame H i} {s : ℕ → ArgLift H i w} (hs : IsReflectionLift D s)
    (h2 : ∀ j k, j < m → k < m → ∃ u : PosFrame H i, (∀ a, H.h (u.1 a) (e j) = 0) ∧
      ∀ a, H.h (u.1 a) (e k) = 0) : BraidRel (m + 1) s := by
  constructor
  · intro j k hjk hk
    have hk' : k < m := by omega
    have hj' : j < m := by omega
    obtain ⟨u, hj, hu⟩ := h2 j k hj' hk'
    refine ArgLift.eq_of_f_eq hm _ _ ?_ u ?_
    · apply LinearEquiv.ext
      intro x
      rw [ArgLift.mul_g, ArgLift.mul_g, hs.g j hj', hs.g k hk']
      exact tlMap_comm D hjk hk' x
    · simp only [ArgLift.mul_f, (hs.fix hj' u hj).1, (hs.fix hj' u hj).2, (hs.fix hk' u hu).1,
        (hs.fix hk' u hu).2]
  · intro k hk
    have hk' : k + 1 < m := by omega
    have hj' : k < m := by omega
    obtain ⟨u, hj, hu⟩ := h2 k (k + 1) hj' hk'
    refine ArgLift.eq_of_f_eq hm _ _ ?_ u ?_
    · apply LinearEquiv.ext
      intro x
      simp only [ArgLift.mul_g, hs.g k hj', hs.g (k + 1) hk']
      exact tlMap_braid D hk' x
    · simp only [ArgLift.mul_f, (hs.fix hj' u hj).1, (hs.fix hj' u hj).2, (hs.fix hk' u hu).1,
        (hs.fix hk' u hu).2]

/-- Elements of the subgroup generated by some reflections vanish at a common orthogonal
frame. -/
private lemma IsReflectionLift.closure_fix {D : TLData H m δ μ e} {w : PosFrame H i}
    {s : ℕ → ArgLift H i w}
    (hs : IsReflectionLift D s) (S : Set ℕ) (hS : ∀ k ∈ S, k < m) (u : PosFrame H i)
    (hu : ∀ k ∈ S, ∀ a, H.h (u.1 a) (e k) = 0) {L : ArgLift H i w}
    (hL : L ∈ Subgroup.closure (s '' S)) : L.move u = u ∧ L.f u = 0 := by
  induction hL using Subgroup.closure_induction with
  | mem x hx =>
    obtain ⟨k, hk, rfl⟩ := hx
    exact hs.fix (hS k hk) u (hu k hk)
  | one => exact ⟨rfl, rfl⟩
  | mul x y _ _ hx hy =>
    refine ⟨?_, ?_⟩
    · have : (x * y).move u = x.move (y.move u) := rfl
      rw [this, hy.1, hx.1]
    · rw [ArgLift.mul_f, hy.1, hx.2, hy.2, add_zero]
  | inv x _ hx =>
    have h1 : (x⁻¹).move u = u := by
      conv_lhs => rw [← hx.1]
      apply Subtype.ext
      funext a
      change (x⁻¹).g (x.g (u.1 a)) = u.1 a
      rw [ArgLift.inv_g]; simp
    refine ⟨h1, ?_⟩
    have h2 : (x⁻¹ * x).f u = 0 := by rw [inv_mul_cancel]; rfl
    rw [ArgLift.mul_f, hx.1, hx.2, add_zero] at h2
    exact h2

end

/-! ### The Temperley–Lieb form -/

section

open Set Complex HermForm

variable {m : ℕ}

/-- Extension by zero. -/
private def coord (x : Fin m → ℂ) (j : ℕ) : ℂ := if h : j < m then x ⟨j, h⟩ else 0

private lemma coord_add (x y : Fin m → ℂ) (j : ℕ) : coord (x + y) j = coord x j + coord y j := by
  unfold coord; split_ifs <;> simp

private lemma coord_smul (c : ℂ) (x : Fin m → ℂ) (j : ℕ) : coord (c • x) j = c * coord x j := by
  unfold coord; split_ifs <;> simp

private lemma coord_of_ge (x : Fin m → ℂ) {j : ℕ} (h : m ≤ j) : coord x j = 0 := by
  unfold coord; rw [dite_eq_right (by omega)]

private lemma coord_cont (j : ℕ) : Continuous (fun x : Fin m → ℂ => coord x j) := by
  unfold coord; split_ifs
  · exact continuous_apply _
  · exact continuous_const

/-- The Temperley-Lieb Hermitian form. -/
private noncomputable def tlForm (m : ℕ) (δ : ℝ) : HermForm (Fin m → ℂ) where
  h x y := ∑ j ∈ Finset.range m,
    (coord x (j + 1) * star (coord y j) + coord x j * star (coord y (j + 1)) -
    δ * (coord x j * star (coord y j)))
  add_left x y z := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    simp only [coord_add]; ring
  smul_left c x y := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    simp only [coord_smul]; ring
  conj x y := by
    rw [star_sum]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    simp only [star_sub, star_add, star_mul', star_star]
    have : star (δ : ℂ) = δ := Complex.conj_ofReal δ
    rw [this]; ring
  cont := by
    refine continuous_finsetSum _ (fun j _ => ?_)
    have h1 : ∀ j, Continuous (fun p : (Fin m → ℂ) × (Fin m → ℂ) => coord p.1 j) :=
      fun j => (coord_cont j).comp continuous_fst
    have h2 : ∀ j, Continuous (fun p : (Fin m → ℂ) × (Fin m → ℂ) => star (coord p.2 j)) :=
      fun j => ((coord_cont j).comp continuous_snd).star
    exact (((h1 (j + 1)).mul (h2 j)).add ((h1 j).mul (h2 (j + 1)))).sub
      (continuous_const.mul ((h1 j).mul (h2 j)))

/-- The basis vectors. -/
private def unitVec (m : ℕ) (k : ℕ) : Fin m → ℂ := fun j => if j.1 = k then 1 else 0

private lemma coord_unitVec {k j : ℕ} (hk : k < m) : coord (unitVec m k) j = if j =
    k then 1 else 0 := by
  unfold coord unitVec
  split_ifs <;> first | rfl | omega

private lemma tlForm_unitVec {δ : ℝ} (x : Fin m → ℂ) {k : ℕ} (hk : k < m) :
    (tlForm m δ).h x (unitVec m k) = coord x (k + 1) + (if k = 0 then 0 else coord x (k - 1)) - δ *
      coord x k := by
  change ∑ j ∈ Finset.range m, (coord x (j + 1) * star (coord (unitVec m k) j) +
    coord x j * star (coord (unitVec m k) (j + 1)) - δ * (coord x j * star (coord (unitVec m k) j)))
      = _
  simp only [coord_unitVec hk, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  have h1 : ∑ j ∈ Finset.range m, coord x (j + 1) * star (if j = k then (1 : ℂ) else 0) =
      coord x (k + 1) := by
    rw [Finset.sum_eq_single k]
    · simp
    · intro b _ hb; simp [hb]
    · intro h; exact absurd (Finset.mem_range.2 hk) h
  have h2 : ∑ j ∈ Finset.range m, (δ : ℂ) * (coord x j * star (if j = k then (1 : ℂ) else 0)) =
      δ * coord x k := by
    rw [Finset.sum_eq_single k]
    · simp
    · intro b _ hb; simp [hb]
    · intro h; exact absurd (Finset.mem_range.2 hk) h
  have h3 : ∑ j ∈ Finset.range m, coord x j * star (if j + 1 = k then (1 : ℂ) else 0) =
      if k = 0 then 0 else coord x (k - 1) := by
    split_ifs with h0
    · refine Finset.sum_eq_zero (fun j _ => ?_)
      rw [ite_eq_right (by omega)]; simp
    · rw [Finset.sum_eq_single (k - 1)]
      · rw [ite_eq_left (by omega)]; simp
      · intro b _ hb
        rw [ite_eq_right (by omega)]; simp
      · intro h; exact absurd (Finset.mem_range.2 (by omega)) h
  rw [h1, h2, h3]

private lemma tlForm_data {δ : ℝ} {μ : ℂ} (h1 : μ * star μ = 1) (h2 : μ + star μ = δ) :
    TLData (tlForm m δ) m δ μ (unitVec m) where
  mu1 := h1
  mu2 := h2
  self k hk := by
    rw [tlForm_unitVec _ hk, coord_unitVec hk, coord_unitVec hk, coord_unitVec hk]
    split_ifs <;> first | omega | simp
  adj k hk := by
    rw [tlForm_unitVec _ hk, coord_unitVec (by omega), coord_unitVec (by omega),
      coord_unitVec (by omega)]
    simp
    omega
  far j k hjk hk := by
    rw [tlForm_unitVec _ hk, coord_unitVec (by omega), coord_unitVec (by omega),
      coord_unitVec (by omega),
      ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
      ite_eq_right (by omega)]
    simp

/-- A set of indices in blocks of length less than `K`; `r` is the rank in the block. -/
private structure Light (S : Set ℕ) (r : ℕ → ℕ) (K : ℕ) : Prop where
  pos : ∀ j, 1 ≤ r j
  succ : ∀ j ∈ S, r (j + 1) = r j + 1
  le : ∀ j ∈ S, r j + 1 ≤ K

private lemma light_ineq {S : Set ℕ} {r : ℕ → ℕ} {K : ℕ} (hS : Light S r K) (a : ℕ → ℝ)
    (ha : ∀ j, j ∉ S → a j = 0) (ham : a m = 0) :
    ∑ j ∈ Finset.range m, 2 * (a (j + 1) * a j) ≤
      2 * Real.cos (Real.pi / K) * ∑ j ∈ Finset.range m, a j ^ 2 := by
  classical
  set φ := Real.pi / K with hφ
  set P : ℕ → ℝ := fun j => Real.sin (φ * r j) with hP
  have hKpos : ∀ j ∈ S, (0 : ℝ) < K := by
    intro j hj
    have := hS.le j hj
    exact_mod_cast (by omega : 0 < K)
  have hφpos : ∀ j ∈ S, 0 < φ := fun j hj => div_pos Real.pi_pos (hKpos j hj)
  have hPpos : ∀ j ∈ S, 0 < P j := by
    intro j hj
    have h1 := hS.pos j
    have h2 := hS.le j hj
    apply Real.sin_pos_of_pos_of_lt_pi
    · have : (1 : ℝ) ≤ r j := by exact_mod_cast h1
      have := hφpos j hj
      positivity
    · rw [hφ, div_mul_eq_mul_div, div_lt_iff₀ (hKpos j hj)]
      have : (r j : ℝ) + 1 ≤ K := by exact_mod_cast h2
      nlinarith [Real.pi_pos]
  have hup : ∀ j ∈ S, 0 ≤ Real.sin (φ * (r j + 1)) := by
    intro j hj
    have h2 := hS.le j hj
    have h3 := hφpos j hj
    apply Real.sin_nonneg_of_nonneg_of_le_pi (by positivity)
    rw [hφ, div_mul_eq_mul_div, div_le_iff₀ (hKpos j hj)]
    have : (r j : ℝ) + 1 ≤ K := by exact_mod_cast h2
    nlinarith [Real.pi_pos]
  have hdown : ∀ j ∈ S, 0 ≤ Real.sin (φ * (r j - 1)) := by
    intro j hj
    have h1 : (1 : ℝ) ≤ r j := by exact_mod_cast hS.pos j
    have h2 := hS.le j hj
    have h3 := hφpos j hj
    apply Real.sin_nonneg_of_nonneg_of_le_pi (mul_nonneg h3.le (by linarith))
    rw [hφ, div_mul_eq_mul_div, div_le_iff₀ (hKpos j hj)]
    have : (r j : ℝ) + 1 ≤ K := by exact_mod_cast h2
    nlinarith [Real.pi_pos]
  set α : ℕ → ℝ := fun j => if j ∈ S ∧ j + 1 ∈ S then P (j + 1) / P j else 0 with hα
  set β : ℕ → ℝ := fun j => if j ∈ S ∧ j ≠ 0 ∧ j - 1 ∈ S then P (j - 1) / P j else 0 with hβ
  have h1 : ∀ j, 2 * (a (j + 1) * a j) ≤ α j * a j ^ 2 + β (j + 1) * a (j + 1) ^ 2 := by
    intro j
    by_cases h2 : j ∈ S ∧ j + 1 ∈ S
    · have e1 : α j = P (j + 1) / P j := by simp only [hα, h2, and_self, ite_true]
      have e2 : β (j + 1) = P j / P (j + 1) := by simp [hβ, h2]
      rw [e1, e2]
      have p1 := hPpos j h2.1
      have p2 := hPpos (j + 1) h2.2
      have : P (j + 1) / P j * a j ^ 2 + P j / P (j + 1) * a (j + 1) ^ 2 -
          2 * (a (j + 1) * a j) = (P (j + 1) * a j - P j * a (j + 1)) ^ 2 / (P j * P (j + 1)) := by
        field_simp; ring
      have : 0 ≤ (P (j + 1) * a j - P j * a (j + 1)) ^ 2 / (P j * P (j + 1)) := by positivity
      linarith
    · have e0 : a (j + 1) * a j = 0 := by
        rcases not_and_or.1 h2 with h3 | h3
        · rw [ha j h3, mul_zero]
        · rw [ha _ h3, zero_mul]
      have e1 : α j = 0 := by simp only [hα, h2, ite_false]
      have e2 : β (j + 1) = 0 := by
        simp only [hβ]
        rw [ite_eq_right]
        rintro ⟨h3, _, h4⟩
        exact h2 ⟨by simpa using h4, h3⟩
      rw [e0, e1, e2]; simp
  have h2 : ∀ j, (α j + β j) * a j ^ 2 ≤ 2 * Real.cos φ * a j ^ 2 := by
    intro j
    by_cases hj : j ∈ S
    · refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
      have p1 := hPpos j hj
      have e1 : α j ≤ Real.sin (φ * (r j + 1)) / P j := by
        simp only [hα]
        split_ifs with h3
        · rw [hP]
          simp only [hS.succ j hj]
          push_cast
          exact le_rfl
        · exact div_nonneg (hup j hj) p1.le
      have e2 : β j ≤ Real.sin (φ * (r j - 1)) / P j := by
        simp only [hβ]
        split_ifs with h3
        · have h4 := hS.succ (j - 1) h3.2.2
          rw [Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.2 h3.2.1)] at h4
          rw [hP]
          simp only [h4]
          push_cast
          rw [add_sub_cancel_right]
        · exact div_nonneg (hdown j hj) p1.le
      have e3 : Real.sin (φ * (r j + 1)) / P j + Real.sin (φ * (r j - 1)) / P j =
          2 * Real.cos φ := by
        rw [← add_div, div_eq_iff p1.ne', hP, mul_add, mul_sub, mul_one, Real.sin_add,
          Real.sin_sub]
        ring
      linarith
    · rw [ha j hj]; simp
  have hβ0 : β 0 = 0 := by simp [hβ]
  calc ∑ j ∈ Finset.range m, 2 * (a (j + 1) * a j)
      ≤ ∑ j ∈ Finset.range m, (α j * a j ^ 2 + β (j + 1) * a (j + 1) ^ 2) :=
        Finset.sum_le_sum (fun j _ => h1 j)
    _ = ∑ j ∈ Finset.range m, α j * a j ^ 2 + ∑ j ∈ Finset.range m, β j * a j ^ 2 := by
        rw [Finset.sum_add_distrib]
        congr 1
        have h3 := Finset.sum_range_succ' (fun j => β j * a j ^ 2) m
        have h4 := Finset.sum_range_succ (fun j => β j * a j ^ 2) m
        rw [h3, ham, hβ0] at h4
        simpa using h4
    _ = ∑ j ∈ Finset.range m, (α j + β j) * a j ^ 2 := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl (fun j _ => by ring)
    _ ≤ ∑ j ∈ Finset.range m, 2 * Real.cos φ * a j ^ 2 := Finset.sum_le_sum (fun j _ => h2 j)
    _ = _ := by rw [Finset.mul_sum]

/-- The form is negative on vectors supported in short blocks. -/
private lemma tlForm_light {δ : ℝ} {S : Set ℕ} {r : ℕ → ℕ} {K : ℕ} (hS : Light S r K)
    (x : Fin m → ℂ)
    (hx : ∀ j, j ∉ S → coord x j = 0) :
    ((tlForm m δ).h x x).re ≤ (2 * Real.cos (Real.pi / K) - δ) *
      ∑ j ∈ Finset.range m, ‖coord x j‖ ^ 2 := by
  have h1 := light_ineq (m := m) hS (fun j => ‖coord x j‖) (fun j hj => by simp [hx j hj])
    (by simp [coord_of_ge])
  have h2 : ((tlForm m δ).h x x).re ≤ ∑ j ∈ Finset.range m,
      (2 * (‖coord x (j + 1)‖ * ‖coord x j‖) - δ * ‖coord x j‖ ^ 2) := by
    change (∑ j ∈ Finset.range m, (coord x (j + 1) * star (coord x j) +
      coord x j * star (coord x (j + 1)) - δ * (coord x j * star (coord x j)))).re ≤ _
    rw [Complex.re_sum]
    refine Finset.sum_le_sum (fun j _ => ?_)
    rw [sub_re, add_re, re_ofReal_mul]
    have e1 : (coord x j * star (coord x j)).re = ‖coord x j‖ ^ 2 := by
      rw [star_def, mul_conj, ofReal_re, normSq_eq_norm_sq]
    have e2 : (coord x (j + 1) * star (coord x j)).re ≤ ‖coord x (j + 1)‖ * ‖coord x j‖ := by
      refine (re_le_norm _).trans ?_
      rw [norm_mul, norm_star]
    have e3 : (coord x j * star (coord x (j + 1))).re ≤ ‖coord x (j + 1)‖ * ‖coord x j‖ := by
      refine (re_le_norm _).trans ?_
      rw [norm_mul, norm_star, mul_comm]
    rw [e1]; linarith
  refine h2.trans ?_
  have h3 : ∑ j ∈ Finset.range m, δ * ‖coord x j‖ ^ 2 = δ * ∑ j ∈ Finset.range m, ‖coord x j‖ ^ 2 :=
    (Finset.mul_sum _ _ _).symm
  rw [Finset.sum_sub_distrib, sub_mul, h3]
  linarith

end

section

open Set Complex HermForm

variable {m : ℕ}

private lemma coord_sum {κ : Type*} (T : Finset κ) (f : κ → (Fin m → ℂ)) (j : ℕ) :
    coord (∑ a ∈ T, f a) j = ∑ a ∈ T, coord (f a) j := by
  classical
  induction T using Finset.induction_on with
  | empty => unfold coord; split_ifs <;> simp
  | insert a T ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, coord_add, ih]

/-- Orthogonal projection off short blocks. -/
private lemma exists_proj {δ : ℝ} {r : ℕ → ℕ} {K : ℕ} (T : Finset ℕ) (hT : ∀ k ∈ T, k < m)
    (hS : Light (T : Set ℕ) r K) (hδ : 2 * Real.cos (Real.pi / K) < δ) :
    ∃ p : (Fin m → ℂ) →ₗ[ℂ] (Fin m → ℂ),
      (∀ x, ∀ k ∈ T, (tlForm m δ).h (p x) (unitVec m k) = 0) ∧
      (∀ x, ((tlForm m δ).h x x).re ≤ ((tlForm m δ).h (p x) (p x)).re) ∧
      (∀ x, (∀ k ∈ T, (tlForm m δ).h x (unitVec m k) = 0) → p x = x) := by
  classical
  set H := tlForm m δ
  set comb : (T → ℂ) →ₗ[ℂ] (Fin m → ℂ) :=
    { toFun := fun c => ∑ j : T, c j • unitVec m j
      map_add' := fun c d => by simp [add_smul, Finset.sum_add_distrib]
      map_smul' := fun a c => by simp [Finset.smul_sum, smul_smul] } with hcomb
  have hcomb' : ∀ c, comb c = ∑ j : T, c j • unitVec m j := fun c => rfl
  have hex : ∀ (c : T → ℂ) (j : ℕ), coord (comb c) j = if h : j ∈ T then c ⟨j, h⟩ else 0 := by
    intro c j
    rw [hcomb', coord_sum]
    split_ifs with h
    · rw [Finset.sum_eq_single ⟨j, h⟩]
      · rw [coord_smul, coord_unitVec (hT j h)]; simp
      · intro b _ hb
        rw [coord_smul, coord_unitVec (hT b b.2), ite_eq_right, mul_zero]
        intro h2
        exact hb (Subtype.ext h2.symm)
      · intro h2; exact absurd (Finset.mem_univ _) h2
    · refine Finset.sum_eq_zero (fun b _ => ?_)
      rw [coord_smul, coord_unitVec (hT b b.2), ite_eq_right, mul_zero]
      intro h2
      exact h (h2 ▸ b.2)
  have hneg : ∀ c, (H.h (comb c) (comb c)).re ≤ (2 * Real.cos (Real.pi / K) - δ) *
      ∑ j ∈ Finset.range m, ‖coord (comb c) j‖ ^ 2 := by
    intro c
    refine tlForm_light hS _ (fun j hj => ?_)
    rw [hex, dite_eq_right]
    exact hj
  have hneg0 : ∀ c, (H.h (comb c) (comb c)).re ≤ 0 := by
    intro c
    refine (hneg c).trans ?_
    have : 0 ≤ ∑ j ∈ Finset.range m, ‖coord (comb c) j‖ ^ 2 :=
      Finset.sum_nonneg (fun j _ => by positivity)
    nlinarith
  set G : (T → ℂ) →ₗ[ℂ] (T → ℂ) :=
    { toFun := fun c k => H.h (comb c) (unitVec m k)
      map_add' := fun c d => by funext k; simp [H.add_left]
      map_smul' := fun a c => by funext k; simp [H.smul_left] } with hG
  have hG' : ∀ c k, G c k = H.h (comb c) (unitVec m k) := fun c k => rfl
  have hinj : Function.Injective G := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro c hc
    have h1 : H.h (comb c) (comb c) = 0 := by
      conv_lhs => rw [hcomb' c]
      rw [← hcomb' c, hcomb' c, H.sum_right]
      refine Finset.sum_eq_zero (fun k _ => ?_)
      rw [← hcomb' c, H.smul_right, ← hG', hc]; simp
    have h2 := hneg c
    rw [h1, zero_re] at h2
    have h3 : ∑ j ∈ Finset.range m, ‖coord (comb c) j‖ ^ 2 = 0 := by
      have h4 : 0 ≤ ∑ j ∈ Finset.range m, ‖coord (comb c) j‖ ^ 2 :=
        Finset.sum_nonneg (fun j _ => by positivity)
      nlinarith
    funext j
    have h4 := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => by positivity)).1 h3 j.1
      (Finset.mem_range.2 (hT j.1 j.2))
    rw [hex, dite_eq_left j.2] at h4
    simpa using h4
  set Ge := LinearEquiv.ofInjectiveEndo G hinj with hGe
  set coef : (Fin m → ℂ) →ₗ[ℂ] (T → ℂ) :=
    { toFun := fun x k => H.h x (unitVec m k)
      map_add' := fun c d => by funext k; simp [H.add_left]
      map_smul' := fun a c => by funext k; simp [H.smul_left] } with hcoef
  have hcoef' : ∀ x k, coef x k = H.h x (unitVec m k) := fun x k => rfl
  have hp0 : ∀ x, ∀ k ∈ T, H.h (x - comb (Ge.symm (coef x))) (unitVec m k) = 0 := by
    intro x k hk
    have h1 : G (Ge.symm (coef x)) = coef x := by
      have := Ge.apply_symm_apply (coef x)
      rwa [hGe, LinearEquiv.coe_ofInjectiveEndo] at this
    have h2 := congrFun h1 ⟨k, hk⟩
    rw [hG', hcoef'] at h2
    rw [H.sub_left, h2, sub_self]
  have horth : ∀ x, (∀ k ∈ T, H.h x (unitVec m k) = 0) → ∀ c, H.h x (comb c) = 0 := by
    intro x hx c
    rw [hcomb', H.sum_right]
    refine Finset.sum_eq_zero (fun k _ => ?_)
    rw [H.smul_right, hx k k.2, mul_zero]
  refine ⟨LinearMap.id - comb ∘ₗ Ge.symm.toLinearMap ∘ₗ coef, ?_, ?_, ?_⟩
  · intro x k hk
    exact hp0 x k hk
  · intro x
    set n := comb (Ge.symm (coef x)) with hn
    have h1 : H.h (x - n) n = 0 := horth _ (hp0 x) _
    have h2 : H.h n (x - n) = 0 := by rw [H.conj (x - n), h1, star_zero]
    have h3 : H.h x x = H.h (x - n) (x - n) + H.h n n := by
      conv_lhs => rw [← sub_add_cancel x n]
      rw [H.add_left, H.add_right, H.add_right, h1, h2]; ring
    have h4 : (LinearMap.id - comb ∘ₗ Ge.symm.toLinearMap ∘ₗ coef : (Fin m → ℂ) →ₗ[ℂ] _) x =
        x - n := rfl
    rw [h4, h3, add_re]
    have := hneg0 (Ge.symm (coef x))
    linarith
  · intro x hx
    have h1 : coef x = 0 := by
      funext k; exact hx k k.2
    simp [h1]

variable {V : Type*} [AddCommGroup V] [Module ℂ V] [TopologicalSpace V]

/-- Frames orthogonal to short blocks. -/
private lemma exists_orth_frame {i : ℕ} {δ : ℝ} {r : ℕ → ℕ} {K : ℕ} (T : Finset ℕ)
    (hT : ∀ k ∈ T, k < m) (hS : Light (T : Set ℕ) r K) (hδ : 2 * Real.cos (Real.pi / K) < δ)
    (w : PosFrame (tlForm m δ) i) : ∃ u : PosFrame (tlForm m δ) i, ∀ k ∈ T, ∀ a,
      (tlForm m δ).h (u.1 a) (unitVec m k) = 0 := by
  obtain ⟨p, h1, h2, -⟩ := exists_proj T hT hS hδ
  refine ⟨⟨fun a => p (w.1 a), fun z hz => ?_⟩, fun k hk a => h1 _ k hk⟩
  have : comb (fun a => p (w.1 a)) z = p (comb w.1 z) := by simp [comb, map_sum]
  rw [this]
  exact (w.2 z hz).trans_le (h2 _)

/-- Vectors vanishing at the separators: the positive index is at most their number. -/
private lemma index_le {i : ℕ} {δ : ℝ} {r : ℕ → ℕ} {K : ℕ} (T : Finset ℕ)
    (hS : Light {k | k < m ∧ k ∉ T} r K) (hδ : 2 * Real.cos (Real.pi / K) < δ)
    {u : Fin i → (Fin m → ℂ)} (hu : (tlForm m δ).Pos u) : i ≤ T.card := by
  classical
  by_contra hcon
  rw [not_le] at hcon
  set L : (Fin i → ℂ) →ₗ[ℂ] (T → ℂ) :=
    { toFun := fun z k => coord (comb u z) k
      map_add' := fun z z' => by
        funext k
        have : comb u (z + z') = comb u z + comb u z' := by
          simp [comb, add_smul, Finset.sum_add_distrib]
        rw [this, coord_add]; rfl
      map_smul' := fun c z => by
        funext k
        have : comb u (c • z) = c • comb u z := by
          simp [comb, Finset.smul_sum, smul_smul]
        rw [this, coord_smul]; rfl } with hL
  have hker : L.ker ≠ ⊥ := LinearMap.ker_ne_bot_of_finrank_lt (by simpa using hcon)
  obtain ⟨z, hz, hz0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker
  have h1 := hu z hz0
  have h2 := tlForm_light (δ := δ) hS (comb u z) (fun j hj => by
    rcases Nat.lt_or_ge j m with h3 | h3
    · have hj' : j ∈ T := by simpa [h3] using hj
      exact congrFun (LinearMap.mem_ker.1 hz) ⟨j, hj'⟩
    · exact coord_of_ge _ h3)
  have h3 : 0 ≤ ∑ j ∈ Finset.range m, ‖coord (comb u z) j‖ ^ 2 :=
    Finset.sum_nonneg (fun j _ => by positivity)
  nlinarith

private lemma exists_max (H : HermForm V) {n : ℕ} (hb : ∀ i (u : Fin i → V), H.Pos u → i ≤ n) :
    ∃ i ≤ n, Nonempty (PosFrame H i) ∧ H.Max i := by
  classical
  have h0 : ∃ u : Fin 0 → V, H.Pos u := ⟨Fin.elim0, fun z hz => absurd (Subsingleton.elim z 0) hz⟩
  set i := Nat.findGreatest (fun i => ∃ u : Fin i → V, H.Pos u) n with hi
  have h1 : ∃ u : Fin i → V, H.Pos u :=
    Nat.findGreatest_spec (P := fun i => ∃ u : Fin i → V, H.Pos u) (Nat.zero_le n) h0
  refine ⟨i, Nat.findGreatest_le _, ⟨⟨h1.choose, h1.choose_spec⟩⟩, ?_⟩
  intro u hu v hv
  by_contra hcon
  rw [not_le] at hcon
  have h2 : H.Pos (Fin.snoc u v : Fin (i + 1) → V) := by
    intro z hz
    have e1 : comb (Fin.snoc u v : Fin (i + 1) → V) z =
        comb u (fun a => z a.castSucc) + z (Fin.last i) • v := by
      simp [comb, Fin.sum_univ_castSucc]
    have e2 : H.h v (comb u (fun a => z a.castSucc)) = 0 := by
      rw [H.h_comb_right]
      exact Finset.sum_eq_zero (fun a _ => by rw [hv a, mul_zero])
    have e3 : H.h (comb u (fun a => z a.castSucc)) v = 0 := by rw [H.conj v, e2, star_zero]
    rw [e1]
    simp only [H.add_left, H.add_right, H.smul_left, H.smul_right, e2, e3, mul_zero, add_zero,
      zero_add, add_re]
    have e4 : (z (Fin.last i) * (star (z (Fin.last i)) * H.h v v)).re =
        ‖z (Fin.last i)‖ ^ 2 * (H.h v v).re := by
      rw [← mul_assoc]
      have : z (Fin.last i) * star (z (Fin.last i)) = ((‖z (Fin.last i)‖ ^ 2 : ℝ) : ℂ) := by
        rw [star_def, mul_conj, normSq_eq_norm_sq]
      rw [this, re_ofReal_mul]
    rw [e4]
    by_cases h3 : (fun a : Fin i => z a.castSucc) = 0
    · have h4 : z (Fin.last i) ≠ 0 := by
        intro h5
        apply hz
        funext a
        refine Fin.lastCases h5 (fun b => ?_) a
        exact congrFun h3 b
      have h6 : comb u (fun a : Fin i => z a.castSucc) = 0 := by
        rw [h3]; simp [comb]
      rw [h6, H.zero_left, zero_re, zero_add]
      have : 0 < ‖z (Fin.last i)‖ := norm_pos_iff.2 h4
      positivity
    · have := hu _ h3
      have h7 : 0 ≤ ‖z (Fin.last i)‖ ^ 2 * (H.h v v).re := by positivity
      linarith
  have h3 := hb _ _ h2
  have h4 := Nat.le_findGreatest (P := fun i => ∃ u : Fin i → V, H.Pos u) h3 ⟨_, h2⟩
  omega

end

/-! ### Braids in which one point turns around others -/

section

variable {B : Type*} [Group B] {N : ℕ} {s : ℕ → B}

/-- Jucys-Murphy elements: the point `p + q` turns once around the points `p, ..., p + q - 1`. -/
private def loopWord (s : ℕ → B) (p : ℕ) : ℕ → B
  | 0 => 1
  | q + 1 => s (p + q) * loopWord s p q * s (p + q)

private lemma loopWord_comm_far (hs : BraidRel N s) {p q j : ℕ} (h : p + q + 1 ≤ j) (hj : j + 1 < N)
    :
    Commute (s j) (loopWord s p q) := by
  induction q with
  | zero => exact Commute.one_right _
  | succ q ih =>
    have h1 : Commute (s j) (s (p + q)) := (hs.comm (p + q) j (by omega) hj).symm
    exact (h1.mul_right (ih (by omega))).mul_right h1

/-- `loopWord p q` commutes with the generators of the smaller block. -/
private lemma loopWord_comm_gen (hs : BraidRel N s) {p q i : ℕ} (h : i + 2 ≤ q) (hq : p + q < N) :
    Commute (s (p + i)) (loopWord s p q) := by
  induction q with
  | zero => omega
  | succ q ih =>
    rcases Nat.lt_or_ge (i + 1) q with h1 | h1
    · have h2 : Commute (s (p + i)) (s (p + q)) := hs.comm (p + i) (p + q) (by omega) (by omega)
      exact (h2.mul_right (ih (by omega) (by omega))).mul_right h2
    · obtain rfl : q = i + 1 := by omega
      have hY : s (p + i + 1) * loopWord s p i = loopWord s p i * s (p + i + 1) :=
        loopWord_comm_far hs (by omega) (by omega)
      have hb := hs.braid (p + i) (by omega)
      change s (p + i) * (s (p + i + 1) * (s (p + i) * loopWord s p i * s (p + i)) * s (p + i + 1))
        =
        s (p + i + 1) * (s (p + i) * loopWord s p i * s (p + i)) * s (p + i + 1) * s (p + i)
      calc _ = (s (p + i) * s (p + i + 1) * s (p + i)) * loopWord s p i * s (p + i) *
            s (p + i + 1) := by group
        _ = s (p + i + 1) * s (p + i) * (s (p + i + 1) * loopWord s p i) * s (p + i) *
            s (p + i + 1) := by rw [hb]; group
        _ = s (p + i + 1) * s (p + i) * loopWord s p i * (s (p + i + 1) * s (p + i) *
            s (p + i + 1)) := by rw [hY]; group
        _ = _ := by rw [← hb]; group

private lemma loopWord_mem (p q : ℕ) (S : Subgroup B) (hS : ∀ i < q, s (p + i) ∈ S) :
    loopWord s p q ∈ S := by
  induction q with
  | zero => exact one_mem _
  | succ q ih =>
    exact mul_mem (mul_mem (hS q (by omega)) (ih (fun i hi => hS i (by omega)))) (hS q (by omega))

private lemma loopWord_commute (hs : BraidRel N s) {p q q' : ℕ} (hq : p + q < N) (hq' : p + q' < N)
    :
    Commute (loopWord s p q) (loopWord s p q') := by
  have key : ∀ q q', q < q' → p + q' < N → Commute (loopWord s p q) (loopWord s p q') := by
    intro q q' h h'
    induction q with
    | zero => exact Commute.one_left _
    | succ q ih =>
      have h1 : Commute (s (p + q)) (loopWord s p q') := loopWord_comm_gen hs (by omega) h'
      exact (h1.mul_left (ih (by omega))).mul_left h1
  rcases lt_trichotomy q q' with h | h | h
  · exact key q q' h hq'
  · rw [h]
  · exact (key q' q h hq).symm

/-- The full twist on the `k` points `p, ..., p + k - 1`. -/
private def fullTwist (s : ℕ → B) (p : ℕ) : ℕ → B
  | 0 => 1
  | k + 1 => fullTwist s p k * loopWord s p k

private lemma fullTwist_comm_far (hs : BraidRel N s) {p k j : ℕ} (h : p + k ≤ j) (hj : j + 1 < N) :
    Commute (s j) (fullTwist s p k) := by
  induction k with
  | zero => exact Commute.one_right _
  | succ k ih => exact (ih (by omega)).mul_right (loopWord_comm_far hs (by omega) hj)

private lemma fullTwist_comm (hs : BraidRel N s) {p k i : ℕ} (h : i + 2 ≤ k) (hk : p + k ≤ N) :
    Commute (s (p + i)) (fullTwist s p k) := by
  induction k with
  | zero => omega
  | succ k ih =>
    rcases Nat.lt_or_ge (i + 1) k with h1 | h1
    · exact (ih (by omega) (by omega)).mul_right (loopWord_comm_gen hs (by omega) (by omega))
    · obtain rfl : k = i + 1 := by omega
      have h2 : Commute (s (p + i)) (fullTwist s p i) := fullTwist_comm_far hs (by omega) (by omega)
      have h3 : Commute (loopWord s p i) (loopWord s p (i + 1)) := loopWord_commute hs (by omega)
        (by omega)
      change s (p + i) * (fullTwist s p i * loopWord s p i *
        (s (p + i) * loopWord s p i * s (p + i))) =
        fullTwist s p i * loopWord s p i * (s (p + i) * loopWord s p i * s (p + i)) * s (p + i)
      have h4 : loopWord s p i * (s (p + i) * loopWord s p i * s (p + i)) =
        s (p + i) * loopWord s p i * s (p + i) * loopWord s p i := h3
      calc _ = (s (p + i) * fullTwist s p i) *
        (loopWord s p i * (s (p + i) * loopWord s p i * s (p + i))) := by group
        _ = fullTwist s p i * s (p + i) *
          (loopWord s p i * (s (p + i) * loopWord s p i * s (p + i))) := by
            rw [h2.eq]
        _ = fullTwist s p i * (s (p + i) * loopWord s p i * s (p + i) * loopWord s p i) * s (p + i)
          := by group
        _ = _ := by rw [← h4]; group

end

section

open Set Complex HermForm

variable {V : Type*} [AddCommGroup V] [Module ℂ V] [TopologicalSpace V] {i : ℕ}
variable {H : HermForm V} {m : ℕ} {δ : ℝ} {μ : ℂ} {e : ℕ → V}

private lemma IsReflectionLift.apply {D : TLData H m δ μ e} {w : PosFrame H i}
    {s : ℕ → ArgLift H i w} (hs : IsReflectionLift D s)
    {k : ℕ} (hk : k < m) (x : V) : (s k).g x = x + (μ * H.h x (e k)) • e k := by
  rw [hs.g k hk, tlEquiv_apply]

private lemma IsReflectionLift.far {D : TLData H m δ μ e} {w : PosFrame H i} {s : ℕ → ArgLift H i w}
    (hs : IsReflectionLift D s)
    {k j : ℕ} (hk : k < m) (hj : j < m) (h : j + 2 ≤ k ∨ k + 2 ≤ j) : (s k).g (e j) = e j := by
  rw [hs.apply hk]
  rcases h with h | h
  · rw [D.far j k h hk]; simp
  · rw [D.far' h hj]; simp

private lemma IsReflectionLift.two {D : TLData H m δ μ e} {w : PosFrame H i} {s : ℕ → ArgLift H i w}
    (hs : IsReflectionLift D s)
    {j : ℕ} (hj : j + 1 < m) : (s j).g ((s (j + 1)).g (e j)) = μ • e (j + 1) := by
  rw [hs.apply (k := j + 1) hj, D.adj j hj, hs.apply (k := j) (by omega), H.add_left,
    D.self j (by omega), H.smul_left, D.adj' hj, mul_one]
  have h3 := D.mu3
  have : e j + μ • e (j + 1) + (μ * (-(δ : ℂ) + μ * 1)) • e j =
      μ • e (j + 1) + (1 + μ * (-(δ : ℂ) + μ * 1)) • e j := by
    rw [add_smul, one_smul]; abel
  rw [this, show 1 + μ * (-(δ : ℂ) + μ * 1) = 0 by linear_combination h3, zero_smul, add_zero]

private lemma IsReflectionLift.two' {D : TLData H m δ μ e} {w : PosFrame H i}
    {s : ℕ → ArgLift H i w} (hs : IsReflectionLift D s)
    {j : ℕ} (hj : j + 1 < m) : (s (j + 1)).g ((s j).g (e (j + 1))) = μ • e j := by
  rw [hs.apply (k := j) (by omega), D.adj' hj, hs.apply (k := j + 1) hj, H.add_left,
    D.self (j + 1) hj, H.smul_left, D.adj j hj, mul_one]
  have h3 := D.mu3
  have : e (j + 1) + μ • e j + (μ * (-(δ : ℂ) + μ * 1)) • e (j + 1) =
      μ • e j + (1 + μ * (-(δ : ℂ) + μ * 1)) • e (j + 1) := by
    rw [add_smul, one_smul]; abel
  rw [this, show 1 + μ * (-(δ : ℂ) + μ * 1) = 0 by linear_combination h3, zero_smul, add_zero]

private lemma IsReflectionLift.loopWord_far {D : TLData H m δ μ e} {w : PosFrame H i}
    {s : ℕ → ArgLift H i w} (hs : IsReflectionLift D s)
    {p q j : ℕ} (hj : j < m) (h : p + q + 1 ≤ j) : (loopWord s p q).g (e j) = e j := by
  induction q with
  | zero => rfl
  | succ q ih =>
    change (s (p + q)).g ((loopWord s p q).g ((s (p + q)).g (e j))) = e j
    rw [hs.far (by omega) hj (Or.inr (by omega)), ih (by omega),
      hs.far (by omega) hj (Or.inr (by omega))]

private lemma IsReflectionLift.loopWord_apply {D : TLData H m δ μ e} {w : PosFrame H i}
    {s : ℕ → ArgLift H i w} (hs : IsReflectionLift D s)
    {p q j : ℕ} (hj : j + 2 ≤ q) (hq : p + q ≤ m) :
    (loopWord s p q).g (e (p + j)) = μ ^ 2 • e (p + j) := by
  induction q with
  | zero => omega
  | succ q ih =>
    change (s (p + q)).g ((loopWord s p q).g ((s (p + q)).g (e (p + j)))) = _
    rcases Nat.lt_or_ge (j + 1) q with h | h
    · rw [hs.far (by omega) (by omega) (Or.inl (by omega)), ih (by omega) (by omega), map_smul,
        hs.far (by omega) (by omega) (Or.inl (by omega))]
    · obtain rfl : q = j + 1 := by omega
      change (s (p + (j + 1))).g ((s (p + j)).g ((loopWord s p j).g ((s (p + j)).g
        ((s (p + (j + 1))).g (e (p + j)))))) = _
      rw [show p + (j + 1) = p + j + 1 by omega, hs.two (by omega), map_smul,
        hs.loopWord_far (by omega) (by omega), map_smul, map_smul, hs.two' (by omega), smul_smul,
          sq]

private lemma ArgLift.commute_g {w : PosFrame H i} {L M : ArgLift H i w} (h : Commute L M) (x : V) :
    L.g (M.g x) = M.g (L.g x) := by
  have : (L * M).g x = (M * L).g x := by rw [h.eq]
  exact this

private lemma TLData.mu_ne (D : TLData H m δ μ e) : μ ≠ 0 := by
  intro h
  have := D.mu1
  rw [h, zero_mul] at this
  exact zero_ne_one this

private lemma IsReflectionLift.fullTwist_apply {D : TLData H m δ μ e} {w : PosFrame H i}
    {s : ℕ → ArgLift H i w} (hs : IsReflectionLift D s)
    (hb : BraidRel (m + 1) s) {p k j : ℕ} (hj : j + 2 ≤ k) (hk : p + k ≤ m + 1) :
    (fullTwist s p k).g (e (p + j)) = μ ^ (2 * k) • e (p + j) := by
  induction k generalizing j with
  | zero => omega
  | succ k ih =>
    have h1 : ∀ j, j + 2 ≤ k → (fullTwist s p (k + 1)).g (e (p + j)) = μ ^ (2 * (k + 1)) • e (p + j)
      := by
      intro j hj
      change (fullTwist s p k).g ((loopWord s p k).g (e (p + j))) = _
      rw [hs.loopWord_apply hj (by omega), map_smul, ih hj (by omega), smul_smul]
      congr 1; ring
    rcases Nat.lt_or_ge (j + 1) k with h | h
    · exact h1 j (by omega)
    · obtain rfl : k = j + 1 := by omega
      cases j with
      | zero =>
        change (s (p + 0)).g ((1 : ArgLift H i w).g ((s (p + 0)).g (e (p + 0)))) = _
        have h3 := D.mu3
        have e1 : (s (p + 0)).g (e (p + 0)) = (-μ ^ 2) • e (p + 0) := by
          rw [hs.apply (by omega), D.self (p + 0) (by omega)]
          conv_lhs => enter [1]; rw [← one_smul ℂ (e (p + 0))]
          rw [← add_smul]
          congr 1; linear_combination h3
        rw [ArgLift.one_g, e1, map_smul, e1, smul_smul]
        congr 1; ring
      | succ j =>
        have c1 : Commute (s (p + j)) (fullTwist s p (j + 1 + 1 + 1)) :=
          fullTwist_comm hb (by omega) hk
        have c2 : Commute (s (p + (j + 1))) (fullTwist s p (j + 1 + 1 + 1)) :=
          fullTwist_comm hb (by omega) hk
        have h2 := hs.two (j := p + j) (by omega)
        have h4 : e (p + (j + 1)) = μ⁻¹ • (s (p + j)).g ((s (p + j + 1)).g (e (p + j))) := by
          rw [h2, smul_smul, inv_mul_cancel₀ D.mu_ne, one_smul]; rfl
        rw [h4, map_smul, ← ArgLift.commute_g c1]
        rw [show p + (j + 1) = p + j + 1 by omega] at c2
        rw [← ArgLift.commute_g c2, h1 j (by omega), map_smul, map_smul, smul_smul, smul_smul,
          mul_comm]

end

/-! ### The value of a multiple twist -/

section

open Set Complex HermForm

variable {V : Type*} [AddCommGroup V] [Module ℂ V] [TopologicalSpace V] {i : ℕ}
variable {H : HermForm V} {m : ℕ} {δ : ℝ} {μ : ℂ} {e : ℕ → V}

/-- `L` multiplies the vector `a0` of the frame `u0` by `c` and fixes the others. -/
private structure FrameEigen {w : PosFrame H i} (u0 : PosFrame H i) (a0 : Fin i) (L : ArgLift H i w)
    (c : ℂ) : Prop where
  ne : c ≠ 0
  one : L.g (u0.1 a0) = c • u0.1 a0
  fix : ∀ a, a ≠ a0 → L.g (u0.1 a) = u0.1 a

namespace FrameEigen

variable {w : PosFrame H i} {u0 : PosFrame H i} {a0 : Fin i}

/-- The diagonal change of frame. -/
private def diagAt (a0 : Fin i) (c : ℂ) : Matrix (Fin i) (Fin i) ℂ :=
  Matrix.diagonal (Function.update (fun _ => 1) a0 c)

private lemma diagAt_det (c : ℂ) : (diagAt a0 c).det = c := by
  rw [diagAt, Matrix.det_diagonal, Finset.prod_update_of_mem (Finset.mem_univ _)]
  simp

omit [TopologicalSpace V] in
private lemma act_diagAt (u : Fin i → V) (c : ℂ) : HermForm.act u (diagAt a0 c) =
    Function.update u a0 (c • u a0) := by
  funext b
  simp only [HermForm.act, diagAt, Matrix.diagonal_apply, ite_smul, zero_smul]
  rw [Finset.sum_ite_eq' Finset.univ b]
  simp only [Finset.mem_univ, ite_true]
  by_cases h : b = a0
  · subst h; simp
  · simp [Function.update_of_ne h]

private lemma move_eq {L : ArgLift H i w} {c : ℂ} (h : FrameEigen u0 a0 L c) :
    L.move u0 = u0.act (diagAt a0 c) (by rw [diagAt_det]; exact h.ne) := by
  apply Subtype.ext
  change (fun a => L.g (u0.1 a)) = HermForm.act u0.1 (diagAt a0 c)
  rw [act_diagAt]
  funext b
  by_cases hb : b = a0
  · subst hb; simp [h.one]
  · rw [Function.update_of_ne hb, h.fix b hb]

private lemma f_mvl {L : ArgLift H i w} {c : ℂ} (h : FrameEigen u0 a0 L c) (M : ArgLift H i w) :
    M.f (L.move u0) = M.f u0 := by rw [h.move_eq, M.inv]

private lemma mul {L M : ArgLift H i w} {c d : ℂ} (hL : FrameEigen u0 a0 L c)
    (hM : FrameEigen u0 a0 M d) :
    FrameEigen u0 a0 (L * M) (c * d) :=
  ⟨mul_ne_zero hL.ne hM.ne, by rw [ArgLift.mul_g, hM.one, map_smul, hL.one, smul_smul, mul_comm],
    fun a ha => by rw [ArgLift.mul_g, hM.fix a ha, hL.fix a ha]⟩

private lemma one' : FrameEigen u0 a0 (1 : ArgLift H i w) 1 :=
  ⟨one_ne_zero, by rw [ArgLift.one_g, one_smul], fun _ _ => ArgLift.one_g _⟩

private lemma inv {L : ArgLift H i w} {c : ℂ} (hL : FrameEigen u0 a0 L c) :
    FrameEigen u0 a0 L⁻¹ c⁻¹ := by
  refine ⟨inv_ne_zero hL.ne, ?_, fun a ha => ?_⟩
  · rw [ArgLift.inv_g, LinearEquiv.symm_apply_eq, map_smul, hL.one, smul_smul,
      inv_mul_cancel₀ hL.ne, one_smul]
  · rw [ArgLift.inv_g, LinearEquiv.symm_apply_eq, hL.fix a ha]

private lemma f_mul {L M : ArgLift H i w} {d : ℂ} (hM : FrameEigen u0 a0 M d) :
    (L * M).f u0 = L.f u0 + M.f u0 := by rw [ArgLift.mul_f, hM.f_mvl]

private lemma f_inv {L : ArgLift H i w} {c : ℂ} (hL : FrameEigen u0 a0 L c) : (L⁻¹).f u0 =
    - L.f u0 := by
  have h := f_mul (L := L⁻¹) hL
  rw [inv_mul_cancel] at h
  have : (1 : ArgLift H i w).f u0 = 0 := rfl
  linarith

private lemma pow {L : ArgLift H i w} {c : ℂ} (hL : FrameEigen u0 a0 L c) (n : ℕ) :
    FrameEigen u0 a0 (L ^ n) (c ^ n) ∧ (L ^ n).f u0 = n * L.f u0 := by
  induction n with
  | zero => simpa using ⟨one' (w := w) (u0 := u0) (a0 := a0), ArgLift.one_f (w := w) u0⟩
  | succ n ih =>
    rw [pow_succ, pow_succ]
    refine ⟨ih.1.mul hL, ?_⟩
    rw [f_mul hL, ih.2]; push_cast; ring

private lemma zpow {L : ArgLift H i w} {c : ℂ} (hL : FrameEigen u0 a0 L c) (n : ℤ) :
    FrameEigen u0 a0 (L ^ n) (c ^ n) ∧ (L ^ n).f u0 = n * L.f u0 := by
  cases n with
  | ofNat n =>
    have := hL.pow n
    simp only [Int.ofNat_eq_natCast, zpow_natCast, Int.cast_natCast]
    exact this
  | negSucc n =>
    have h := hL.pow (n + 1)
    rw [zpow_negSucc, zpow_negSucc]
    refine ⟨h.1.inv, ?_⟩
    rw [h.1.f_inv, h.2]; push_cast; ring

private lemma exp_f (hm : H.Max i) {L : ArgLift H i w} {c : ℂ} (hL : FrameEigen u0 a0 L c)
    (hc : ‖c‖ = 1) :
    exp (I * L.f u0) = c := by
  obtain ⟨r, hr, h⟩ := L.phase u0
  have hz : (H.gram u0.1 w.1).det ≠ 0 := H.det_ne_zero hm u0.2 w.2
  have h1 : (fun a => L.g (u0.1 a)) = HermForm.act u0.1 (diagAt a0 c) := by
    have := hL.move_eq
    exact congrArg Subtype.val this
  rw [h1, H.gram_act_left, Matrix.det_mul, Matrix.det_transpose, diagAt_det] at h
  have h2 : c = r * exp (I * L.f u0) := mul_right_cancel₀ hz h
  have h3 : r = 1 := by
    have := congrArg norm h2
    rw [hc, norm_mul, mul_comm I, norm_exp_ofReal_mul_I, Complex.norm_real,
      Real.norm_of_nonneg hr.le, mul_one] at this
    exact this.symm
  rw [h2, h3]; simp

/-- Products of commuting eigen-elements. -/
private lemma prod (n : ℕ) (L : ℕ → ArgLift H i w) (c : ℕ → ℂ)
    (h : ∀ q < n, FrameEigen u0 a0 (L q) (c q)) :
    (∃ d, FrameEigen u0 a0 ((List.range n).map L).prod d) ∧
      (((List.range n).map L).prod).f u0 = ∑ q ∈ Finset.range n, (L q).f u0 := by
  induction n with
  | zero => exact ⟨⟨1, by simpa using one'⟩, by simpa using ArgLift.one_f (w := w) u0⟩
  | succ n ih =>
    obtain ⟨⟨d, h1⟩, h2⟩ := ih (fun q hq => h q (by omega))
    rw [List.range_succ, List.map_append, List.prod_append, Finset.sum_range_succ]
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
    exact ⟨⟨_, h1.mul (h n (by omega))⟩, by rw [f_mul (h n (by omega)), h2]⟩

end FrameEigen

/-- A frame adapted to a block of weight between 1 and 2: the first vector is `v`, the others are
orthogonal to the block. -/
private lemma exists_adapted (hm : H.Max i) {I0 : Set ℕ} {k0 : ℕ} (u : PosFrame H i)
    (hu : ∀ k ∈ I0, k ≠ k0 → ∀ a, H.h (u.1 a) (e k) = 0) (v : V) (hv : 0 < (H.h v v).re)
    (hvs : ∀ x, (∀ k ∈ I0, H.h x (e k) = 0) → H.h x v = 0) :
    ∃ (u0 : PosFrame H i) (a0 : Fin i), u0.1 a0 = v ∧ ∀ a ≠ a0, ∀ k ∈ I0, H.h (u0.1 a) (e k) = 0 :=
      by
  classical
  by_cases h0 : ∀ a, H.h (u.1 a) (e k0) = 0
  · exfalso
    have h1 : ∀ a, H.h (u.1 a) v = 0 := by
      intro a
      refine hvs _ (fun k hk => ?_)
      by_cases hk0 : k = k0
      · rw [hk0]; exact h0 a
      · exact hu k hk hk0 a
    have := hm u.1 u.2 v (fun a => by rw [H.conj (u.1 a), h1, star_zero])
    linarith
  · rw [not_forall] at h0
    obtain ⟨a0, ha0⟩ := h0
    set φ : Fin i → ℂ := fun a => H.h (u.1 a) (e k0) / H.h (u.1 a0) (e k0) with hφ
    set u' : Fin i → V := fun a => if a = a0 then v else u.1 a - φ a • u.1 a0 with hu'
    have h1 : ∀ a ≠ a0, ∀ k ∈ I0, H.h (u' a) (e k) = 0 := by
      intro a ha k hk
      simp only [hu', ite_eq_right ha, H.sub_left, H.smul_left]
      by_cases hk0 : k = k0
      · rw [hk0, hφ]; field_simp; simp
      · rw [hu k hk hk0, hu k hk hk0]; simp
    have h2 : H.Pos u' := by
      intro z hz
      set z' : Fin i → ℂ := fun a => if a = a0 then - ∑ b ∈ Finset.univ.erase a0, z b * φ b
        else z a with hz'
      have e1 : comb u' z = z a0 • v + comb u.1 z' := by
        simp only [comb]
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a0),
          ← Finset.add_sum_erase (Finset.univ) (fun a => z' a • u.1 a) (Finset.mem_univ a0)]
        have e2 : u' a0 = v := by simp [hu']
        have e3 : z' a0 = - ∑ b ∈ Finset.univ.erase a0, z b * φ b := by simp [hz']
        rw [e2, e3, neg_smul, Finset.sum_smul, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
        congr 1
        refine Finset.sum_congr rfl (fun b hb => ?_)
        have hb' : b ≠ a0 := (Finset.mem_erase.1 hb).1
        simp only [hu', hz', ite_eq_right hb', smul_sub, smul_smul]
        abel
      have e4 : ∀ k ∈ I0, H.h (comb u.1 z') (e k) = 0 := by
        intro k hk
        have : comb u.1 z' = ∑ b ∈ Finset.univ.erase a0, z b • u' b := by
          have := e1
          rw [← sub_eq_iff_eq_add'] at this
          rw [← this, comb, ← Finset.add_sum_erase _ _ (Finset.mem_univ a0)]
          have e2 : u' a0 = v := by simp [hu']
          rw [e2, add_sub_cancel_left]
        rw [this, H.sum_left]
        refine Finset.sum_eq_zero (fun b hb => ?_)
        rw [H.smul_left, h1 b (Finset.mem_erase.1 hb).1 k hk, mul_zero]
      have e5 : H.h (comb u.1 z') v = 0 := hvs _ e4
      have e6 : H.h v (comb u.1 z') = 0 := by rw [H.conj _ v, e5, star_zero]
      rw [e1]
      simp only [H.add_left, H.add_right, H.smul_left, H.smul_right, e5, e6, mul_zero, add_zero,
        zero_add, add_re]
      have e7 : (z a0 * (star (z a0) * H.h v v)).re = ‖z a0‖ ^ 2 * (H.h v v).re := by
        rw [← mul_assoc]
        have : z a0 * star (z a0) = ((‖z a0‖ ^ 2 : ℝ) : ℂ) := by
          rw [star_def, mul_conj, normSq_eq_norm_sq]
        rw [this, re_ofReal_mul]
      rw [e7]
      by_cases h3 : z' = 0
      · have h4 : z a0 ≠ 0 := by
          intro h5
          apply hz
          funext a
          by_cases ha : a = a0
          · rw [ha, h5]; rfl
          · have := congrFun h3 a
            simpa [hz', ha] using this
        have h6 : comb u.1 z' = 0 := by rw [h3]; simp [comb]
        rw [h6, H.zero_left, zero_re, add_zero]
        have : 0 < ‖z a0‖ := norm_pos_iff.2 h4
        positivity
      · have := u.2 z' h3
        have h7 : 0 ≤ ‖z a0‖ ^ 2 * (H.h v v).re := by positivity
        linarith
    exact ⟨⟨u', h2⟩, a0, by simp [hu'], h1⟩

end

section

open Set Complex HermForm

variable {V : Type*} [AddCommGroup V] [Module ℂ V] [TopologicalSpace V] {i : ℕ}
variable {H : HermForm V} {m : ℕ} {δ : ℝ} {μ : ℂ} {e : ℕ → V}

section grp

variable {B : Type*} [Group B] {N : ℕ} {s : ℕ → B}

/-- The product of powers of the Jucys-Murphy elements. -/
private def loopProd (s : ℕ → B) (p : ℕ) (j : ℕ → ℤ) (K : ℕ) : B :=
  ((List.range K).map (fun q => loopWord s p q ^ j q)).prod

private lemma loopProd_succ (p : ℕ) (j : ℕ → ℤ) (K : ℕ) :
    loopProd s p j (K + 1) = loopProd s p j K * loopWord s p K ^ j K := by
  simp [loopProd, List.range_succ]

private lemma loopProd_commute (hs : BraidRel N s) {p q K : ℕ} (j : ℕ → ℤ) (hq : p + q < N)
    (hK : p + K ≤ N) :
    Commute (loopWord s p q) (loopProd s p j K) := by
  induction K with
  | zero => exact Commute.one_right _
  | succ K ih =>
    rw [loopProd_succ]
    exact (ih (by omega)).mul_right ((loopWord_commute hs hq (by omega)).zpow_right _)

private lemma fullTwist_eq (p k : ℕ) : fullTwist s p k = loopProd s p (fun _ => 1) k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [loopProd_succ, fullTwist, ih, zpow_one]

private lemma loopProd_split (hs : BraidRel N s) {p k : ℕ} (j : ℕ → ℤ) (T : ℤ) (hk : p + k ≤ N) :
    loopProd s p j k = fullTwist s p k ^ T * loopProd s p (fun q => j q - T) k := by
  induction k with
  | zero => simp [loopProd, fullTwist]
  | succ k ih =>
    have h1 : Commute (fullTwist s p k) (loopWord s p k) := by
      rw [fullTwist_eq]; exact (loopProd_commute hs _ (by omega) (by omega)).symm
    have h2 : Commute (loopWord s p k ^ T) (loopProd s p (fun q => j q - T) k) :=
      (loopProd_commute hs _ (by omega) (by omega)).zpow_left _
    rw [loopProd_succ, loopProd_succ, ih (by omega), fullTwist, h1.mul_zpow]
    have h3 : loopWord s p k ^ j k = loopWord s p k ^ T * loopWord s p k ^ (j k - T) := by
      rw [← zpow_add]; congr 1; ring
    rw [h3]
    calc _ = fullTwist s p k ^ T * (loopProd s p (fun q => j q - T) k * loopWord s p k ^ T) *
          loopWord s p k ^ (j k - T) := by group
      _ = _ := by rw [← h2.eq]; group

private lemma loopProd_stop (p : ℕ) (j : ℕ → ℤ) {k k' : ℕ} (h : k ≤ k')
    (hj : ∀ q, k ≤ q → q < k' → j q = 0) :
    loopProd s p j k' = loopProd s p j k := by
  induction k', h using Nat.le_induction with
  | base => rfl
  | succ k' h ih =>
    rw [loopProd_succ, ih (fun q h1 h2 => hj q h1 (by omega)), hj k' h (by omega), zpow_zero,
      mul_one]

private lemma loopProd_mem (p : ℕ) (j : ℕ → ℤ) (k : ℕ) (S : Subgroup B)
    (hS : ∀ a, a + 2 ≤ k → s (p + a) ∈ S) :
    loopProd s p j k ∈ S := by
  induction k with
  | zero => exact one_mem _
  | succ k ih =>
    rw [loopProd_succ]
    exact mul_mem (ih (fun a ha => hS a (by omega)))
      (zpow_mem (loopWord_mem p k S (fun a ha => hS a (by omega))) _)

/-- The factors from `k` on. -/
private def loopTail (s : ℕ → B) (p : ℕ) (j : ℕ → ℤ) (k M : ℕ) : B :=
  ((List.range M).map (fun q => loopWord s p (k + q) ^ j (k + q))).prod

private lemma loopProd_add (p : ℕ) (j : ℕ → ℤ) (k M : ℕ) :
    loopProd s p j (k + M) = loopProd s p j k * loopTail s p j k M := by
  rw [loopProd, List.range_add, List.map_append, List.prod_append, List.map_map]
  rfl

end grp

/-- Lower bound for the quasi-morphism on a multiple twist of a block of weight between 1
and 2. -/
private theorem twist_eval_bound [ContinuousAdd V] [ContinuousSMul ℂ V] (hm : H.Max i)
    {D : TLData H m δ μ e} {w : PosFrame H i} {s : ℕ → ArgLift H i w} (hs : IsReflectionLift D s)
    (hb : BraidRel (m + 1) s) {θ : ℝ} (hθ : 0 < θ) (hθ2 : θ < 1 / 2)
    (hμ : μ = exp (I * (Real.pi * θ : ℝ)))
    {p k M kin : ℕ} (hM : 0 < M) (hkin : kin ≤ k) (hpk : p + (k + M) ≤ m + 1)
    {C C6 : ℝ} (hC : (i : ℝ) * (Real.pi / 2) ≤ C)
    -- the adapted frame
    (u0 : PosFrame H i) (a0 : Fin i) (hv : ∃ c : ℕ → ℂ, u0.1 a0 =
      ∑ q ∈ Finset.range (k - 1), c q • e (p + q))
    (hu : ∀ a ≠ a0, ∀ q, q + 2 ≤ k + M → H.h (u0.1 a) (e (p + q)) = 0)
    -- the light block
    (hlight : ∀ L ∈ Subgroup.closure (s '' {n | ∃ a, a + 2 ≤ kin ∧ n = p + a}), |L.value| ≤ C)
    -- one turn of the ring
    (hA : |(loopTail s p (fun _ => 1) k M).value| ≤ C6) (hA2 : C6 + C < M * Real.pi)
    -- numerical conditions
    (hkθ : ∀ n : ℤ, 0.3 ≤ |k * θ - n|) (hMθ : M * θ ≤ 0.1)
    (T : ℤ) (j : ℕ → ℤ) (hj1 : ∀ q, kin ≤ q → q < k → j q = T)
    (hj2 : ∀ q, k ≤ q → q < k + M → |j q| ≤ |T|) :
    (|T| : ℝ) ≤ |(loopProd s p j (k + M)).value| + 5 * C := by
  have hC0 : 0 ≤ C := le_trans (by positivity) hC
  have hosc : ∀ L : ArgLift H i w, |L.value - L.f u0| ≤ C := by
    intro L
    rw [abs_sub_comm]
    exact (L.osc hm u0).trans hC
  have hquasi : ∀ L L' : ArgLift H i w, |(L * L').value - L.value - L'.value| ≤ C := fun L L' =>
    (ArgLift.value_mul hm L L').trans hC
  obtain ⟨c, hv⟩ := hv
  have hμn : ∀ n : ℕ, ‖μ ^ n‖ = 1 := by
    intro n
    rw [norm_pow, hμ, mul_comm I, norm_exp_ofReal_mul_I, one_pow]
  -- the full twist
  have hFT : FrameEigen u0 a0 (fullTwist s p k) (μ ^ (2 * k)) := by
    refine ⟨pow_ne_zero _ D.mu_ne, ?_, ?_⟩
    · rw [hv, map_sum, Finset.smul_sum]
      refine Finset.sum_congr rfl (fun q hq => ?_)
      rw [Finset.mem_range] at hq
      rw [map_smul, hs.fullTwist_apply hb (by omega) (by omega), smul_comm]
    · intro a ha
      have h2 : fullTwist s p k ∈ Subgroup.closure (s '' {n | ∃ q, q + 2 ≤ k ∧ n = p + q}) := by
        rw [fullTwist_eq]
        exact loopProd_mem p _ k _ (fun q hq => Subgroup.subset_closure ⟨p + q, ⟨q, hq, rfl⟩, rfl⟩)
      have h3 : ∀ L ∈ Subgroup.closure (s '' {n | ∃ q, q + 2 ≤ k ∧ n = p + q}),
          L.g (u0.1 a) = u0.1 a := by
        intro L hL
        induction hL using Subgroup.closure_induction with
        | mem x hx =>
          obtain ⟨n, ⟨q, hq, rfl⟩, rfl⟩ := hx
          rw [hs.apply (by omega), hu a ha q (by omega)]; simp
        | one => rfl
        | mul x y _ _ hx hy => rw [ArgLift.mul_g, hy, hx]
        | inv x _ hx => rw [ArgLift.inv_g, LinearEquiv.symm_apply_eq, hx]
      exact h3 _ h2
  have hJM : ∀ q, k ≤ q → q < k + M → FrameEigen u0 a0 (loopWord s p q) (μ ^ 2) := by
    intro q hq hq2
    refine ⟨pow_ne_zero _ D.mu_ne, ?_, ?_⟩
    · rw [hv, map_sum, Finset.smul_sum]
      refine Finset.sum_congr rfl (fun q' hq' => ?_)
      rw [Finset.mem_range] at hq'
      rw [map_smul, hs.loopWord_apply (by omega) (by omega), smul_comm]
    · intro a ha
      have h2 : loopWord s p q ∈ Subgroup.closure (s '' {n | ∃ q, q + 2 ≤ k + M ∧ n = p + q}) :=
        loopWord_mem p q _ (fun q' hq' =>
          Subgroup.subset_closure ⟨p + q', ⟨q', by omega, rfl⟩, rfl⟩)
      have h3 : ∀ L ∈ Subgroup.closure (s '' {n | ∃ q, q + 2 ≤ k + M ∧ n = p + q}),
          L.g (u0.1 a) = u0.1 a := by
        intro L hL
        induction hL using Subgroup.closure_induction with
        | mem x hx =>
          obtain ⟨n, ⟨q, hq, rfl⟩, rfl⟩ := hx
          rw [hs.apply (by omega), hu a ha q (by omega)]; simp
        | one => rfl
        | mul x y _ _ hx hy => rw [ArgLift.mul_g, hy, hx]
        | inv x _ hx => rw [ArgLift.inv_g, LinearEquiv.symm_apply_eq, hx]
      exact h3 _ h2
  -- the value on the outer Jucys-Murphy elements does not depend on `q`
  have hstep : ∀ q, k ≤ q → q + 1 < k + M → (loopWord s p (q + 1)).f u0 = (loopWord s p q).f u0 :=
    by
    intro q hq hq2
    have horth : ∀ a, H.h (u0.1 a) (e (p + q)) = 0 := by
      intro a
      by_cases ha : a = a0
      · rw [ha, hv, H.sum_left]
        refine Finset.sum_eq_zero (fun q' hq' => ?_)
        rw [Finset.mem_range] at hq'
        rw [H.smul_left, D.far _ _ (by omega) (by omega), mul_zero]
      · exact hu a ha q (by omega)
    obtain ⟨h1, h2⟩ := hs.fix (show p + q < m by omega) u0 horth
    change (s (p + q) * loopWord s p q * s (p + q)).f u0 = _
    rw [ArgLift.mul_f, h1, h2, add_zero, ArgLift.mul_f, (hJM q hq (by omega)).f_mvl, h2, zero_add]
  have hconst : ∀ q, q < M → (loopWord s p (k + q)).f u0 = (loopWord s p k).f u0 := by
    intro q
    induction q with
    | zero => intro _; rfl
    | succ q ih =>
      intro hq
      rw [← ih (by omega)]
      exact hstep (k + q) (by omega) (by omega)
  set α' := (loopWord s p k).f u0 with hα'
  have htJM : ∀ j' : ℕ → ℤ, (∃ d, FrameEigen u0 a0 (loopTail s p j' k M) d) ∧
      (loopTail s p j' k M).f u0 = ∑ q ∈ Finset.range M, (j' (k + q) : ℝ) * α' := by
    intro j'
    have h1 := FrameEigen.prod (u0 := u0) (a0 := a0) M (fun q => loopWord s p (k + q) ^ j' (k + q))
      (fun q => (μ ^ 2) ^ j' (k + q)) (fun q hq => ((hJM (k + q) (by omega) (by omega)).zpow _).1)
    refine ⟨h1.1, ?_⟩
    rw [loopTail, h1.2]
    refine Finset.sum_congr rfl (fun q hq => ?_)
    rw [Finset.mem_range] at hq
    rw [((hJM (k + q) (by omega) (by omega)).zpow _).2, hconst q hq]
  -- the exact value of `α'`
  have hα'1 : α' = 2 * Real.pi * θ := by
    have h1 := (hJM k le_rfl (by omega)).exp_f hm (hμn 2)
    rw [hμ, ← exp_nat_mul, Complex.exp_eq_exp_iff_exists_int] at h1
    obtain ⟨n, hn⟩ := h1
    have h2 : α' = 2 * Real.pi * θ + n * (2 * Real.pi) := by
      have : I * (α' : ℂ) = I * (2 * Real.pi * θ + n * (2 * Real.pi)) := by
        rw [hα', hn]; push_cast; ring
      have := mul_left_cancel₀ I_ne_zero this
      exact_mod_cast this
    have h3 : |(M : ℝ) * α'| ≤ C6 + C := by
      have h4 := (htJM (fun _ => 1)).2
      simp only [Int.cast_one, one_mul, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h4
      rw [← h4]
      have h5 := hosc (loopTail s p (fun _ => 1) k M)
      calc _ = |(loopTail s p (fun _ => 1) k M).value - ((loopTail s p (fun _ => 1) k M).value -
            (loopTail s p (fun _ => 1) k M).f u0)| := by ring_nf
        _ ≤ _ := (abs_sub _ _).trans (add_le_add hA h5)
    have hMpos : (0 : ℝ) < M := by exact_mod_cast hM
    have h4 : |α'| < Real.pi := by
      rw [abs_mul, abs_of_pos hMpos] at h3
      have := h3.trans_lt hA2
      exact lt_of_mul_lt_mul_left this hMpos.le
    have hpi := Real.pi_pos
    rw [abs_lt] at h4
    have h5 : n = 0 := by
      have h6 : 2 * Real.pi * θ < Real.pi := by nlinarith
      have h7 : 0 < 2 * Real.pi * θ := by positivity
      have h8 : (n : ℝ) < 1 := by
        by_contra hcon
        rw [not_lt] at hcon
        nlinarith [h4.2]
      have h9 : (-1 : ℝ) < n := by
        by_contra hcon
        rw [not_lt] at hcon
        nlinarith [h4.1]
      have h10 : n < 1 := by exact_mod_cast h8
      have h11 : -1 < n := by exact_mod_cast h9
      omega
    rw [h2, h5]; simp
  -- the value on the full twist
  obtain ⟨n0, hn0⟩ : ∃ n : ℤ, (fullTwist s p k).f u0 = 2 * Real.pi * (k * θ - n) := by
    have h1 := hFT.exp_f hm (hμn (2 * k))
    rw [hμ, ← exp_nat_mul, Complex.exp_eq_exp_iff_exists_int] at h1
    obtain ⟨n, hn⟩ := h1
    refine ⟨-n, ?_⟩
    have : I * ((fullTwist s p k).f u0 : ℂ) = I * (2 * Real.pi * (k * θ - (-n : ℤ))) := by
      rw [hn]; push_cast; ring
    have := mul_left_cancel₀ I_ne_zero this
    exact_mod_cast this
  -- splitting
  set A1 := fullTwist s p k ^ T with hA1
  set A2 := loopProd s p (fun q => j q - T) k with hA2'
  set A3 := loopTail s p j k M with hA3
  have hG : loopProd s p j (k + M) = A1 * A2 * A3 := by
    rw [loopProd_add, loopProd_split hb j T (by omega)]
  have hA2b : |A2.value| ≤ C := by
    apply hlight
    rw [hA2', loopProd_stop p _ hkin (fun q h1 h2 => by rw [hj1 q h1 h2, sub_self])]
    exact loopProd_mem p _ kin _ (fun a ha => Subgroup.subset_closure ⟨p + a, ⟨a, ha, rfl⟩, rfl⟩)
  have h1 : A1.f u0 = T * (2 * Real.pi * (k * θ - n0)) := by
    rw [hA1, (hFT.zpow T).2, hn0]
  have h2 : A3.f u0 = ∑ q ∈ Finset.range M, (j (k + q) : ℝ) * (2 * Real.pi * θ) := by
    rw [hA3, (htJM j).2, hα'1]
  have h3 : |A3.f u0| ≤ |(T : ℝ)| * (2 * Real.pi * 0.1) := by
    rw [h2]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have h4 : ∀ q ∈ Finset.range M, |(j (k + q) : ℝ) * (2 * Real.pi * θ)| ≤
        |(T : ℝ)| * (2 * Real.pi * θ) := by
      intro q hq
      rw [Finset.mem_range] at hq
      rw [abs_mul, abs_of_pos (show 0 < 2 * Real.pi * θ by positivity)]
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      have := hj2 (k + q) (by omega) (by omega)
      exact_mod_cast this
    refine (Finset.sum_le_sum h4).trans ?_
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have hpi := Real.pi_pos
    have h5 : (0 : ℝ) ≤ |(T : ℝ)| * (2 * Real.pi) := by positivity
    nlinarith
  have h4 : |(T : ℝ)| * (2 * Real.pi * 0.3) ≤ |A1.f u0| := by
    rw [h1, abs_mul, abs_mul, abs_of_pos (show 0 < 2 * Real.pi by positivity)]
    have := hkθ n0
    gcongr
  have q1 := hquasi (A1 * A2) A3
  have q2 := hquasi A1 A2
  have q3 := hosc A1
  have q4 := hosc A3
  have h5 : |(T : ℝ)| * (2 * Real.pi * 0.2) ≤ |A1.f u0 + A3.f u0| := by
    have := abs_sub_abs_le_abs_sub (A1.f u0) (-A3.f u0)
    rw [abs_neg, sub_neg_eq_add] at this
    nlinarith
  have h6 : |(T : ℝ)| ≤ |(T : ℝ)| * (2 * Real.pi * 0.2) := by
    have := Real.pi_gt_three
    nlinarith [abs_nonneg (T : ℝ)]
  have h7 : |A1.f u0 + A3.f u0| ≤ |(A1 * A2 * A3).value| + 5 * C := by
    have e1 : A1.f u0 + A3.f u0 = (A1 * A2 * A3).value -
      ((A1 * A2 * A3).value - (A1 * A2).value - A3.value)
      - ((A1 * A2).value - A1.value - A2.value) - A2.value - (A1.value - A1.f u0)
        - (A3.value - A3.f u0) := by
      ring
    rw [abs_le] at q1 q2 q3 q4 hA2b ⊢
    have h8 := abs_le.1 (le_refl |(A1 * A2 * A3).value|)
    constructor
    · rw [e1]; linarith [h8.1, q1.2, q2.2, q3.2, q4.2, hA2b.2]
    · rw [e1]; linarith [h8.2, q1.1, q2.1, q3.1, q4.1, hA2b.1]
  rw [hG]
  linarith

end

/-! ### The quasi-morphism on braids -/

section

open Set Complex HermForm

/-- Everything about the quasi-morphism that is used by the geometric part of the proof. -/
private structure BraidQuasi (n K : ℕ) (θ C : ℝ) where
  /-- the target group of the braids -/
  𝒢 : Type
  [grp : Group 𝒢]
  s : ℕ → 𝒢
  val : 𝒢 → ℝ
  braid : BraidRel n s
  quasi : ∀ L M : 𝒢, |val (L * M) - val L - val M| ≤ C
  light : ∀ blk : Fin n → ℕ, (∀ v, (Finset.univ.filter (fun l => blk l = v)).card ≤ K) →
    ∀ L ∈ Subgroup.closure (blockGen s (blockSeq blk)), |val L| ≤ C
  eval : ∀ p k M kin : ℕ, 0 < M → kin ≤ k → p + (k + M) ≤ n → kin ≤ K → k + M ≤ 2 * K → 2 ≤ k →
    1 < k * θ → ∀ C6 : ℝ, |val (loopTail s p (fun _ => 1) k M)| ≤ C6 → C6 + C < M * Real.pi →
    (∀ n : ℤ, 0.3 ≤ |k * θ - n|) → M * θ ≤ 0.1 → ∀ (T : ℤ) (j : ℕ → ℤ),
    (∀ q, kin ≤ q → q < k → j q = T) → (∀ q, k ≤ q → q < k + M → |j q| ≤ |T|) →
    (|T| : ℝ) ≤ |val (loopProd s p j (k + M))| + 5 * C

attribute [instance] BraidQuasi.grp

private lemma blockSeq_eq {n : ℕ} (blk : Fin n → ℕ) : blockSeq blk = (sortBy blk).map blk :=
  (map_blk_eq (sortBy_perm blk) (sortBy_le blk)).symm

/-- The rank in the blocks of `blockSeq blk`. -/
private lemma light_blockSeq {n K : ℕ} (blk : Fin n → ℕ)
    (hK : ∀ v, (Finset.univ.filter (fun l => blk l = v)).card ≤ K) :
    Light {k | ∃ v, (blockSeq blk)[k]? = some v ∧ (blockSeq blk)[k + 1]? = some v}
      (fun j => ((Finset.range (j + 1)).filter
        (fun i => (blockSeq blk)[i]? = (blockSeq blk)[j]?)).card) K := by
  classical
  have hsucc : ∀ j, (∃ v, (blockSeq blk)[j]? = some v ∧ (blockSeq blk)[j + 1]? = some v) →
      ((Finset.range (j + 1 + 1)).filter
        (fun i => (blockSeq blk)[i]? = (blockSeq blk)[j + 1]?)).card =
      ((Finset.range (j + 1)).filter (fun i => (blockSeq blk)[i]? = (blockSeq blk)[j]?)).card + 1 :=
        by
    rintro j ⟨v, h1, h2⟩
    rw [Finset.range_add_one, Finset.filter_insert, ite_eq_left rfl,
      Finset.card_insert_of_notMem (by simp), h1, h2]
  refine ⟨fun j => ?_, fun j hj => hsucc j hj, fun j hj => ?_⟩
  · exact Finset.card_pos.2 ⟨j, by simp⟩
  · rw [← hsucc j hj]
    obtain ⟨v, h1, h2⟩ := hj
    refine le_trans ?_ (hK v)
    rw [h2]
    have hlt : ∀ i ∈ (Finset.range (j + 1 + 1)).filter (fun i => (blockSeq blk)[i]? = some v),
        ∃ l, (sortBy blk)[i]? = some l ∧ blk l = v := by
      intro i hi
      have := (Finset.mem_filter.1 hi).2
      rw [blockSeq_eq, List.getElem?_map, Option.map_eq_some_iff] at this
      exact this
    calc _ ≤ ((Finset.univ.filter (fun l => blk l = v)).image some).card := by
          refine Finset.card_le_card_of_injOn (fun i => (sortBy blk)[i]?) (fun i hi => ?_) ?_
          · obtain ⟨l, h3, h4⟩ := hlt i hi
            simp only [Finset.coe_image, Finset.coe_filter, Finset.mem_univ, true_and]
            exact ⟨l, h4, h3.symm⟩
          · intro i hi i' hi' h
            obtain ⟨l, h3, _⟩ := hlt i hi
            obtain ⟨l', h3', _⟩ := hlt i' hi'
            have e1 : (sortBy blk)[i]? = (sortBy blk)[i']? := h
            rw [h3, h3', Option.some_inj] at e1
            subst e1
            obtain ⟨l1, g1⟩ := List.getElem?_eq_some_iff.1 h3
            obtain ⟨l2, g2⟩ := List.getElem?_eq_some_iff.1 h3'
            exact (List.Nodup.getElem_inj_iff (sortBy_nodup blk)).1 (g1.trans g2.symm)
      _ ≤ _ := Finset.card_image_le

private lemma sep_card (m K : ℕ) : ((Finset.range m).filter (fun j => K ∣ j + 1)).card = m / K :=
  Nat.card_multiples m K

private theorem exists_braidQuasi {n K : ℕ} {θ C : ℝ} (hn : 1 ≤ n) (hK : 3 ≤ K) (hθ : 0 < θ)
    (hθ2 : θ < 1 / 2)
    (hKθ : K * θ < 1) (hC : ((n / K : ℕ) : ℝ) * (Real.pi / 2) ≤ C) : Nonempty (BraidQuasi n K θ C)
      := by
  classical
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hpi := Real.pi_pos
  have hKpos : (0 : ℝ) < K := by exact_mod_cast (by omega : 0 < K)
  set δ := 2 * Real.cos (Real.pi * θ) with hδ
  have hδK : 2 * Real.cos (Real.pi / K) < δ := by
    rw [hδ]
    have : Real.cos (Real.pi / K) < Real.cos (Real.pi * θ) := by
      apply Real.cos_lt_cos_of_nonneg_of_le_pi (by positivity)
      · rw [div_le_iff₀ hKpos]
        have : (1 : ℝ) ≤ K := by exact_mod_cast (by omega : 1 ≤ K)
        nlinarith
      · rw [lt_div_iff₀ hKpos]; nlinarith
    linarith
  set μ := exp (I * (Real.pi * θ : ℝ)) with hμ
  have hstar : star μ = exp (-(I * (Real.pi * θ : ℝ))) := by
    rw [hμ, star_def, ← Complex.exp_conj]
    congr 1
    rw [map_mul, conj_I, conj_ofReal]; ring
  have h1 : μ * star μ = 1 := by rw [hstar, hμ, ← exp_add]; simp
  have h2 : μ + star μ = δ := by
    rw [hstar, hμ, hδ]
    push_cast
    rw [Complex.cos]
    rw [mul_comm I, neg_mul]
    ring
  have D := tlForm_data (m := m) h1 h2
  -- index
  have hlightT : Light {k | k < m ∧ k ∉ (Finset.range m).filter (fun j => K ∣ j + 1)}
      (fun j => j % K + 1) K := by
    refine ⟨fun j => by omega, fun j hj => ?_, fun j hj => ?_⟩
    · obtain ⟨h3, h4⟩ := hj
      simp only [Finset.mem_filter, Finset.mem_range, h3, true_and] at h4
      have h5 : j % K < K := Nat.mod_lt _ (by omega)
      have h6 : j % K + 1 ≠ K := by
        intro h6
        apply h4
        have h7 := Nat.div_add_mod j K
        refine ⟨j / K + 1, ?_⟩
        rw [mul_add, mul_one]; omega
      rw [← Nat.mod_add_mod j K 1, Nat.mod_eq_of_lt (by omega)]
    · obtain ⟨h3, h4⟩ := hj
      simp only [Finset.mem_filter, Finset.mem_range, h3, true_and] at h4
      have h5 : j % K < K := Nat.mod_lt _ (by omega)
      by_contra hcon
      apply h4
      have h6 : j % K = K - 1 := by omega
      have h7 := Nat.div_add_mod j K
      refine ⟨j / K + 1, ?_⟩
      rw [mul_add, mul_one]; omega
  obtain ⟨i, hi, ⟨w⟩, hm⟩ := exists_max (tlForm m δ) (n := (m + 1) / K) (fun i u hu => by
    refine (index_le _ hlightT hδK hu).trans ?_
    rw [sep_card]
    exact Nat.div_le_div_right (by omega))
  have hiC : (i : ℝ) * (Real.pi / 2) ≤ C := by
    refine le_trans ?_ hC
    have : (i : ℝ) ≤ ((m + 1) / K : ℕ) := by exact_mod_cast hi
    gcongr
  -- generators
  have hpair : ∀ j k, j < m → k < m → ∃ u : PosFrame (tlForm m δ) i,
      (∀ a, (tlForm m δ).h (u.1 a) (unitVec m j) = 0) ∧ ∀ a, (tlForm m δ).h (u.1 a) (unitVec m k) =
        0 := by
    have key : ∀ j k, j ≤ k → j < m → k < m → ∃ u : PosFrame (tlForm m δ) i,
        (∀ a, (tlForm m δ).h (u.1 a) (unitVec m j) = 0) ∧ ∀ a, (tlForm m δ).h (u.1 a) (unitVec m k)
          = 0 := by
      intro j k hjk hj hk
      obtain ⟨u, hu⟩ := exists_orth_frame (m := m) (r := fun x => if x ≤ j then 1 else
        if x = j + 1 then 2 else if k = j + 1 then 3 else if x ≤ k then 1 else 2)
        (K := K) {j, k} (by simp [hj, hk]) (by
          refine ⟨fun x => ?_, fun x hx => ?_, fun x hx => ?_⟩
          · split_ifs <;> omega
          · simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
              Set.mem_singleton_iff] at hx
            split_ifs <;> omega
          · simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
              Set.mem_singleton_iff] at hx
            split_ifs <;> omega) hδK w
      exact ⟨u, hu j (by simp), hu k (by simp)⟩
    intro j k hj hk
    rcases le_total j k with h | h
    · exact key j k h hj hk
    · obtain ⟨u, h3, h4⟩ := key k j h hk hj
      exact ⟨u, h4, h3⟩
  obtain ⟨s, hs⟩ := exists_reflection_lifts hm w D (fun k hk => by
    obtain ⟨u, h3, _⟩ := hpair k k hk hk
    exact ⟨u, h3⟩)
  have hb : BraidRel (m + 1) s := hs.braidRel hm hpair
  have hlightC : ∀ (S : Finset ℕ) (r : ℕ → ℕ), (∀ k ∈ S, k < m) → Light (S : Set ℕ) r K →
      ∀ L ∈ Subgroup.closure (s '' (S : Set ℕ)), |L.value| ≤ C := by
    intro S r hS hr L hL
    obtain ⟨u, hu⟩ := exists_orth_frame S hS hr hδK w
    exact (L.value_of_fix hm u (hs.closure_fix (S : Set ℕ) hS u hu hL).2).trans hiC
  refine ⟨{
    𝒢 := ArgLift (tlForm m δ) i w
    s := s
    val := ArgLift.value
    braid := hb
    quasi := fun L M => (ArgLift.value_mul hm L M).trans hiC
    light := ?_
    eval := ?_ }⟩
  · intro blk hblk L hL
    have hl := light_blockSeq blk hblk
    set S0 : Set ℕ := {k | ∃ v, (blockSeq blk)[k]? = some v ∧ (blockSeq blk)[k + 1]? = some v} with
      hS0
    have hlen : (blockSeq blk).length = m + 1 := by
      rw [blockSeq_eq, List.length_map, sortBy_length, Fintype.card_fin]
    have hfin : ∀ k ∈ S0, k < m := by
      rintro k ⟨v, _, h4⟩
      obtain ⟨h5, _⟩ := List.getElem?_eq_some_iff.1 h4
      omega
    have hS0' : (((Finset.range m).filter (· ∈ S0) : Finset ℕ) : Set ℕ) = S0 := by
      ext k
      simp only [Finset.coe_filter, Finset.mem_range, Set.mem_ofPred_eq]
      exact ⟨fun h => h.2, fun h => ⟨hfin k h, h⟩⟩
    refine hlightC ((Finset.range m).filter (· ∈ S0)) _ (fun k hk => ?_) (hS0' ▸ hl) L ?_
    · exact Finset.mem_range.1 (Finset.mem_filter.1 hk).1
    · rw [hS0']
      have : blockGen s (blockSeq blk) = s '' S0 := by
        ext g
        constructor
        · rintro ⟨k, v, h3, h4, rfl⟩; exact ⟨k, ⟨v, h3, h4⟩, rfl⟩
        · rintro ⟨k, ⟨v, h3, h4⟩, rfl⟩; exact ⟨k, v, h3, h4, rfl⟩
      rwa [← this]
  · intro p k M kin hM hkin hpk hkinK hkM hk2 hk1 C6 hC6 hC6' hkθ hMθ T j hj1 hj2
    have hkpos : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
    -- the positive vector
    set c : ℕ → ℝ := fun q => Real.sin (Real.pi * (q + 1) / k) with hc
    set v : Fin m → ℂ := ∑ q ∈ Finset.range (k - 1), ((c q : ℝ) : ℂ) • unitVec m (p + q) with hv
    have hexv : ∀ x, coord v x = if p ≤ x ∧ x + 1 < p + k then ((c (x - p) : ℝ) : ℂ) else 0 := by
      intro x
      rw [hv, coord_sum]
      split_ifs with h3
      · rw [Finset.sum_eq_single (x - p)]
        · rw [coord_smul, coord_unitVec (by omega), ite_eq_left (by omega), mul_one]
        · intro b hb hb2
          rw [Finset.mem_range] at hb
          rw [coord_smul, coord_unitVec (by omega), ite_eq_right (by omega), mul_zero]
        · intro h4
          exact absurd (Finset.mem_range.2 (by omega)) h4
      · refine Finset.sum_eq_zero (fun b hb => ?_)
        rw [Finset.mem_range] at hb
        rw [coord_smul, coord_unitVec (by omega), ite_eq_right (by omega), mul_zero]
    have hrec : ∀ q, q + 2 ≤ k → (tlForm m δ).h v (unitVec m (p + q)) =
        (((2 * Real.cos (Real.pi / k) - δ) * c q : ℝ) : ℂ) := by
      intro q hq
      rw [tlForm_unitVec _ (by omega)]
      have e1 : coord v (p + q + 1) = ((c (q + 1) : ℝ) : ℂ) := by
        rw [hexv]
        split_ifs with h3
        · congr 2; omega
        · have : q + 2 = k := by omega
          have h4 : c (q + 1) = 0 := by
            rw [hc]
            beta_reduce
            have : ((q + 1 : ℕ) : ℝ) + 1 = k := by rw [← this]; push_cast; ring
            rw [this, mul_div_assoc, div_self hkpos.ne', mul_one, Real.sin_pi]
          rw [h4]; simp
      have e2 : (if p + q = 0 then 0 else coord v (p + q - 1)) =
          ((Real.sin (Real.pi * q / k) : ℝ) : ℂ) := by
        rcases Nat.eq_zero_or_pos q with h3 | h3
        · subst h3
          rw [Nat.cast_zero, mul_zero, zero_div, Real.sin_zero, hexv]
          split_ifs <;> first | rfl | (exfalso; omega)
        · rw [ite_eq_right (by omega), hexv, ite_eq_left (by omega), hc]
          beta_reduce
          congr 4
          have : p + q - 1 - p = q - 1 := by omega
          rw [this]
          push_cast [Nat.cast_sub (show 1 ≤ q by omega)]
          ring
      have e3 : coord v (p + q) = ((c q : ℝ) : ℂ) := by
        rw [hexv, ite_eq_left (by omega)]
        congr 2; omega
      rw [e1, e2, e3]
      have e4 : c (q + 1) + Real.sin (Real.pi * q / k) = 2 * Real.cos (Real.pi / k) * c q := by
        rw [hc]
        beta_reduce
        have a1 : Real.pi * (((q + 1 : ℕ) : ℝ) + 1) / k = Real.pi * (q + 1) / k + Real.pi / k := by
          push_cast; ring
        have a2 : Real.pi * (q : ℝ) / k = Real.pi * (q + 1) / k - Real.pi / k := by ring
        rw [a1, a2, Real.sin_add, Real.sin_sub]; ring
      rw [sub_mul, ← e4]
      push_cast; ring
    have hvv : 0 < ((tlForm m δ).h v v).re := by
      have e1 : (tlForm m δ).h v v = (((2 * Real.cos (Real.pi / k) - δ) *
          ∑ q ∈ Finset.range (k - 1), c q ^ 2 : ℝ) : ℂ) := by
        conv_lhs => rw [hv]
        rw [← hv, hv, (tlForm m δ).sum_right]
        rw [← hv, Finset.mul_sum]
        push_cast
        refine Finset.sum_congr rfl (fun q hq => ?_)
        rw [Finset.mem_range] at hq
        rw [(tlForm m δ).smul_right, hrec q (by omega)]
        rw [star_def, conj_ofReal]
        push_cast; ring
      rw [e1, ofReal_re]
      apply mul_pos
      · have : Real.cos (Real.pi * θ) < Real.cos (Real.pi / k) := by
          apply Real.cos_lt_cos_of_nonneg_of_le_pi (by positivity)
          · nlinarith
          · rw [div_lt_iff₀ hkpos]; nlinarith
        linarith
      · refine Finset.sum_pos (fun q hq => ?_) ⟨0, Finset.mem_range.2 (by omega)⟩
        rw [Finset.mem_range] at hq
        have : 0 < c q := by
          apply Real.sin_pos_of_pos_of_lt_pi (by positivity)
          rw [div_lt_iff₀ hkpos]
          have : (q : ℝ) + 1 < k := by
            have : q + 1 < k := by omega
            exact_mod_cast this
          nlinarith
        positivity
    -- the adapted frame
    set I0 : Set ℕ := {n | ∃ q, q + 2 ≤ k + M ∧ n = p + q} with hI0
    obtain ⟨u, hu⟩ := exists_orth_frame (m := m) (r := fun x => if x < p + K then x - p + 1 else
      x - (p + K) + 1) (K := K) ((Finset.Ico p (p + (k + M) - 1)).erase (p + K - 1)) (by
        intro x hx
        simp only [Finset.mem_erase, Finset.mem_Ico] at hx
        omega) (by
        refine ⟨fun x => ?_, fun x hx => ?_, fun x hx => ?_⟩
        · split_ifs <;> omega
        · simp only [Finset.coe_erase, Finset.coe_Ico, Set.mem_sdiff, Set.mem_Ico,
            Set.mem_singleton_iff] at hx
          split_ifs <;> omega
        · simp only [Finset.coe_erase, Finset.coe_Ico, Set.mem_sdiff, Set.mem_Ico,
            Set.mem_singleton_iff] at hx
          split_ifs <;> omega) hδK w
    obtain ⟨u0, a0, h3, h4⟩ := exists_adapted (e := unitVec m) hm (I0 := I0) (k0 := p + K - 1) u (by
        rintro x ⟨q, hq, rfl⟩ hx a
        refine hu _ ?_ a
        simp only [Finset.mem_erase, Finset.mem_Ico]
        omega) v hvv (by
        intro x hx
        rw [hv, (tlForm m δ).sum_right]
        refine Finset.sum_eq_zero (fun q hq => ?_)
        rw [Finset.mem_range] at hq
        rw [(tlForm m δ).smul_right, hx _ ⟨q, by omega, rfl⟩, mul_zero])
    refine twist_eval_bound hm hs hb hθ hθ2 hμ hM hkin hpk hiC u0 a0 ⟨fun q => ((c q : ℝ) : ℂ), h3⟩
      (fun a ha q hq => h4 a ha _ ⟨q, hq, rfl⟩) ?_ hC6 hC6' hkθ hMθ T j hj1 hj2
    intro L hL
    refine hlightC (Finset.Ico p (p + kin - 1)) (fun x => x - p + 1) ?_ ?_ L ?_
    · intro x hx
      rw [Finset.mem_Ico] at hx
      omega
    · refine ⟨fun x => by omega, fun x hx => ?_, fun x hx => ?_⟩
      · simp only [Finset.coe_Ico, Set.mem_Ico] at hx
        omega
      · simp only [Finset.coe_Ico, Set.mem_Ico] at hx
        omega
    · refine Subgroup.closure_mono (Set.image_mono ?_) hL
      rintro x ⟨a, ha, rfl⟩
      simp only [Finset.coe_Ico, Set.mem_Ico]
      omega

end

/-! ### Values of paths of configurations -/

section

open Set

variable {n K : ℕ} {θ C : ℝ}

/-- Holonomy of a path of configurations. -/
private noncomputable def pathWord (Q : BraidQuasi n K θ C) (p : ℝ → Config (Fin n)) : Q.𝒢 :=
    holonomy (crossing Q.s) p

section basics

variable (Q : BraidQuasi n K θ C)

private lemma BraidQuasi.loc (z : Config (Fin n)) : ∃ U ∈ nhds z, MulOn (crossing Q.s) U :=
  crossing_loc Q.braid (by simp) z

private lemma pathWord_square {F : ℝ → ℝ → Config (Fin n)}
    (hF : ContinuousOn (fun q : ℝ × ℝ => F q.1 q.2) (Icc 0 1 ×ˢ Icc 0 1)) :
    pathWord Q (fun t => F t 0) * pathWord Q (fun r => F 1 r) =
      pathWord Q (fun r => F 0 r) * pathWord Q (fun t => F t 1) :=
  holonomy_square Q.loc hF

private lemma pathWord_congr {p q : ℝ → Config (Fin n)} (h : ∀ t ∈ Icc (0 : ℝ) 1, p t = q t) :
    pathWord Q p = pathWord Q q := holonomy_congr h

private lemma pathWord_const (z : Config (Fin n)) : pathWord Q (fun _ => z) = 1 := by
  obtain ⟨U, hU, h⟩ := Q.loc z
  have h1 := holonomy_of_mulOn (p := fun _ => z) h (fun _ _ => mem_of_mem_nhds hU)
  rw [pathWord, h1]
  exact h.self (mem_of_mem_nhds hU)

/-- Diagonal of a triangle. -/
private lemma pathWord_tri {F : ℝ → ℝ → Config (Fin n)}
    (hF : ContinuousOn (fun q : ℝ × ℝ => F q.1 q.2) (Icc 0 1 ×ˢ Icc 0 1)) :
    pathWord Q (fun t => F t t) = pathWord Q (fun t => F t 0) * pathWord Q (fun r => F 1 r) := by
  have h1 : ContinuousOn (fun q : ℝ × ℝ => (fun t r => F t (r * t)) q.1 q.2)
      (Icc 0 1 ×ˢ Icc 0 1) := by
    refine hF.comp (f := fun q : ℝ × ℝ => (q.1, q.2 * q.1)) (by fun_prop) ?_
    rintro ⟨t, r⟩ ⟨ht, hr⟩
    exact ⟨ht, mul_nonneg hr.1 ht.1, (mul_le_of_le_one_left ht.1 hr.2).trans ht.2⟩
  have h2 := pathWord_square Q (F := fun t r => F t (r * t)) h1
  simp only [zero_mul, mul_one, one_mul, mul_zero] at h2
  rw [pathWord_const, one_mul] at h2
  exact h2.symm

private lemma pathWord_relabel (p : ℝ → Config (Fin n)) (e : Fin n ≃ Fin n) :
    pathWord Q (fun t => (p t).relabel e) = pathWord Q p := by
  classical
  have key : ∀ (p : ℝ → Config (Fin n)) (e : Fin n ≃ Fin n) (N : ℕ), Fine (crossing Q.s) p N →
      Fine (crossing Q.s) (fun t => (p t).relabel e) N := by
    intro p e N hf j hj
    obtain ⟨U, hU, hp⟩ := hf j hj
    refine ⟨(fun z => Config.relabel z e) '' U, ?_, fun t ht => ⟨p t, hp t ht, rfl⟩⟩
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ _ ⟨z, hz, rfl⟩
    rw [crossing_relabel, crossing_relabel, crossing_relabel]
    exact hU x hx y hy z hz
  have partialWord_eq' : ∀ N, partialWord (crossing Q.s) (fun t => (p t).relabel e) N =
    partialWord (crossing Q.s) p N := by
    intro N
    rw [partialWord, partialWord]
    simp only [crossing_relabel]
  by_cases h1 : ∃ N : ℕ, 0 < N ∧ Fine (crossing Q.s) p N
  · obtain ⟨N, hN, hf⟩ := h1
    rw [pathWord, pathWord, holonomy_eq hN hf, holonomy_eq hN (key p e N hf), partialWord_eq']
  · have h2 : ¬ ∃ N : ℕ, 0 < N ∧ Fine (crossing Q.s) (fun t => (p t).relabel e) N := by
      rintro ⟨N, hN, hf⟩
      refine h1 ⟨N, hN, ?_⟩
      have h3 := key _ e.symm N hf
      have h4 : (fun t => ((p t).relabel e).relabel e.symm) = p := by
        funext t
        apply Subtype.ext
        funext l
        simp [Config.relabel]
      rwa [h4] at h3
    rw [pathWord, pathWord, holonomy, holonomy, dite_eq_right h1, dite_eq_right h2]

end basics

end

section

open Set

variable {n K : ℕ} {θ C : ℝ} (Q : BraidQuasi n K θ C)

/-- A path in which no label crosses a threshold, with at most `K` labels between consecutive
thresholds, has a bounded value. -/
private lemma strip (p : ℝ → Config (Fin n)) (S : Finset ℝ)
    (hc : ∀ l, ∀ x ∈ S, (∀ t ∈ Icc (0 : ℝ) 1, x ≤ ((p t).1 l).re) ∨
      (∀ t ∈ Icc (0 : ℝ) 1, ((p t).1 l).re < x))
    (hK : ∀ l0, (Finset.univ.filter (fun l => ∀ x ∈ S, (x ≤ ((p 0).1 l).re ↔
      x ≤ ((p 0).1 l0).re))).card ≤ K) : |Q.val (pathWord Q p)| ≤ C := by
  classical
  set blk : Fin n → ℕ := fun l => (S.filter (fun x => x ≤ ((p 0).1 l).re)).card with hblk
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have hb : ∀ t ∈ Icc (0 : ℝ) 1, ∀ l, S.filter (fun x => x ≤ ((p t).1 l).re) =
      S.filter (fun x => x ≤ ((p 0).1 l).re) := by
    intro t ht l
    refine Finset.filter_congr (fun x hx => ?_)
    rcases hc l x hx with h | h
    · simp [h t ht, h 0 h0]
    · simp [(h t ht).not_ge, (h 0 h0).not_ge]
  have hmono : ∀ t ∈ Icc (0 : ℝ) 1, ∀ a b, ((p t).1 a).re ≤ ((p t).1 b).re → blk a ≤ blk b := by
    intro t ht a b hab
    simp only [hblk]
    rw [← hb t ht a, ← hb t ht b]
    exact Finset.card_le_card (Finset.monotone_filter_right _ (fun x _ hx => hx.trans hab))
  refine Q.light blk (fun v => ?_) _ (holonomy_mem _ (fun t ht t' ht' => ?_))
  · by_cases h : (Finset.univ.filter (fun l => blk l = v)).Nonempty
    · obtain ⟨l0, hl0⟩ := h
      have hl0' := (Finset.mem_filter.1 hl0).2
      refine (Finset.card_le_card ?_).trans (hK l0)
      intro l hl
      have hl' := (Finset.mem_filter.1 hl).2
      refine Finset.mem_filter.2 ⟨Finset.mem_univ _, fun x hx => ?_⟩
      have heq : S.filter (fun x => x ≤ ((p 0).1 l).re) =
          S.filter (fun x => x ≤ ((p 0).1 l0).re) := by
        rcases le_total ((p 0).1 l).re ((p 0).1 l0).re with h1 | h1
        · exact Finset.eq_of_subset_of_card_le
            (Finset.monotone_filter_right _ (fun x _ hx => hx.trans h1))
            (by change blk l0 ≤ blk l; rw [hl', hl0'])
        · exact (Finset.eq_of_subset_of_card_le
            (Finset.monotone_filter_right _ (fun x _ hx => hx.trans h1))
            (by change blk l ≤ blk l0; rw [hl', hl0'])).symm
      have := Finset.ext_iff.1 heq x
      simpa [hx] using this
    · rw [Finset.not_nonempty_iff_eq_empty.1 h]; simp
  · exact crossing_mem Q.braid (by simp) _ _ blk (hmono t ht) (hmono t' ht')

private lemma side_of_avoid {f : ℝ → ℝ} (hf : Continuous f) {x : ℝ}
    (h : ∀ t ∈ Icc (0 : ℝ) 1, f t ≠ x) :
    (∀ t ∈ Icc (0 : ℝ) 1, x ≤ f t) ∨ (∀ t ∈ Icc (0 : ℝ) 1, f t < x) := by
  by_contra hcon
  rw [not_or] at hcon
  obtain ⟨h1, h2⟩ := hcon
  push Not at h1 h2
  obtain ⟨t1, ht1, h3⟩ := h1
  obtain ⟨t2, ht2, h4⟩ := h2
  have h5 := (isPreconnected_Icc (a := (0 : ℝ)) (b := 1)).intermediate_value ht1 ht2
    hf.continuousOn
  obtain ⟨t, ht, h6⟩ := h5 ⟨h3.le, h4⟩
  exact h t ht h6

/-- Let the points be grouped in cells such that points of different cells never meet, even at
different times, and points of one cell do not meet at the same time and have real parts that differ
by less than `w / 4` at all times. If at time `0` every interval of length `2 w` contains the real
parts of at most `K` points, then the value of the path is bounded by `3 C`. -/
private lemma two_stage {κ : Type*} (γ : Fin n → ℝ → ℂ) (cell : Fin n → κ) {w : ℝ} (hw : 0 < w)
    (hγ : ∀ l, Continuous (γ l))
    (hsame : ∀ l l', l ≠ l' → cell l = cell l' → ∀ t ∈ Icc (0 : ℝ) 1, γ l t ≠ γ l' t)
    (hdiff : ∀ l l', cell l ≠ cell l' → ∀ t ∈ Icc (0 : ℝ) 1, ∀ t' ∈ Icc (0 : ℝ) 1,
      γ l t ≠ γ l' t')
    (hosc : ∀ l l', cell l = cell l' → ∀ t ∈ Icc (0 : ℝ) 1, ∀ t' ∈ Icc (0 : ℝ) 1,
      |(γ l t).re - (γ l' t').re| < w / 4)
    (hK : ∀ x : ℝ, (Finset.univ.filter (fun l => (γ l 0).re ∈ Icc x (x + 2 * w))).card ≤ K)
    (p : ℝ → Config (Fin n)) (hp : ∀ t ∈ Icc (0 : ℝ) 1, (p t).1 = fun l => γ l t) :
    |Q.val (pathWord Q p)| ≤ 3 * C := by
  classical
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  -- the lines `x = j w`
  obtain ⟨J, hJ⟩ : ∃ J : ℕ, ∀ l, ∀ t ∈ Icc (0 : ℝ) 1, |(γ l t).re| < J * w - w := by
    have h2 : ∀ l, ∃ R : ℝ, ∀ t ∈ Icc (0 : ℝ) 1, |(γ l t).re| ≤ R := by
      intro l
      obtain ⟨R, hR⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
        (Complex.continuous_re.comp (hγ l)).continuousOn
      exact ⟨R, hR⟩
    choose R hR using h2
    obtain ⟨J, hJ⟩ := exists_nat_gt ((∑ l, |R l|) / w + 1)
    refine ⟨J, fun l t ht => ?_⟩
    have h3 : |R l| ≤ ∑ l, |R l| := Finset.single_le_sum (f := fun l => |R l|)
      (fun l _ => abs_nonneg _) (Finset.mem_univ l)
    have h4 : (∑ l, |R l|) < (J - 1) * w := by
      rw [← div_lt_iff₀ hw]; linarith
    calc _ ≤ R l := hR l t ht
      _ ≤ |R l| := le_abs_self _
      _ < _ := by linarith
  set lines : Finset ℝ := (Finset.Icc (-(J : ℤ)) J).image (fun j : ℤ => (j : ℝ) * w) with hlines
  -- the cells that meet a line
  set χ : κ → Prop := fun k => ∃ l, cell l = k ∧ ∃ t ∈ Icc (0 : ℝ) 1, (γ l t).re ∈ lines with hχ
  -- the two-parameter family
  set F0 : ℝ → ℝ → Fin n → ℂ := fun t r l => if χ (cell l) then γ l (clamp r) else γ l (clamp t)
    with hF0
  have hinj : ∀ t r, Function.Injective (F0 t r) := by
    intro t r l l' h
    by_contra hne
    by_cases hcell : cell l = cell l'
    · simp only [hF0, hcell] at h
      split_ifs at h
      · exact hsame l l' hne hcell _ (clamp_mem r) h
      · exact hsame l l' hne hcell _ (clamp_mem t) h
    · simp only [hF0] at h
      split_ifs at h
      · exact hdiff l l' hcell _ (clamp_mem _) _ (clamp_mem _) h
      · exact hdiff l l' hcell _ (clamp_mem _) _ (clamp_mem _) h
      · exact hdiff l l' hcell _ (clamp_mem _) _ (clamp_mem _) h
      · exact hdiff l l' hcell _ (clamp_mem _) _ (clamp_mem _) h
  set F : ℝ → ℝ → Config (Fin n) := fun t r => ⟨F0 t r, hinj t r⟩ with hF
  have hFc : Continuous (fun q : ℝ × ℝ => F q.1 q.2) := by
    refine Continuous.subtype_mk (continuous_pi (fun l => ?_)) _
    simp only [hF0]
    split_ifs
    · exact (hγ l).comp (clamp_cont.comp continuous_snd)
    · exact (hγ l).comp (clamp_cont.comp continuous_fst)
  have hdiag : pathWord Q p = pathWord Q (fun t => F t t) := by
    refine pathWord_congr Q (fun t ht => ?_)
    apply Subtype.ext
    rw [hp t ht]
    funext l
    simp [hF, hF0, clamp_of_mem ht]
  rw [hdiag, pathWord_tri Q hFc.continuousOn]
  have hc0 : clamp 0 = 0 := clamp_of_mem h0
  have hc1 : clamp 1 = 1 := clamp_of_mem h1
  have hline : ∀ a : ℝ, |a| < J * w - w → ((⌊a / w⌋ : ℤ) : ℝ) * w ∈ lines ∧
      ((⌊a / w⌋ : ℤ) : ℝ) * w + w ∈ lines ∧ ((⌊a / w⌋ : ℤ) : ℝ) * w ≤ a ∧
      a < ((⌊a / w⌋ : ℤ) : ℝ) * w + w := by
    intro a ha
    have e1 : ((⌊a / w⌋ : ℤ) : ℝ) * w ≤ a := by
      rw [← le_div_iff₀ hw]; exact Int.floor_le _
    have e2 : a < ((⌊a / w⌋ : ℤ) : ℝ) * w + w := by
      have := Int.lt_floor_add_one (a / w)
      rw [div_lt_iff₀ hw] at this
      linarith
    rw [abs_lt] at ha
    have e3 : -(J : ℤ) ≤ ⌊a / w⌋ := by
      rw [Int.le_floor, le_div_iff₀ hw]
      push_cast
      linarith [ha.1]
    have e4 : ⌊a / w⌋ + 1 ≤ J := by
      have : (⌊a / w⌋ : ℝ) < J - 1 := by
        have : (⌊a / w⌋ : ℝ) * w < (J - 1) * w := by linarith [ha.2]
        exact lt_of_mul_lt_mul_right this hw.le
      have : ((⌊a / w⌋ + 1 : ℤ) : ℝ) < J := by push_cast; linarith
      exact_mod_cast this.le
    refine ⟨Finset.mem_image.2 ⟨_, Finset.mem_Icc.2 ⟨e3, by omega⟩, rfl⟩,
      Finset.mem_image.2 ⟨⌊a / w⌋ + 1, Finset.mem_Icc.2 ⟨by omega, e4⟩, by push_cast; ring⟩, e1, e2⟩
  have hC1 : |Q.val (pathWord Q (fun t => F t 0))| ≤ C := by
    refine strip Q _ lines (fun l x hx => ?_) (fun l0 => ?_)
    · by_cases hl : χ (cell l)
      · have : ∀ t, ((F t 0).1 l) = γ l 0 := by intro t; simp [hF, hF0, hl, hc0]
        simp only [this]
        rcases le_or_gt x (γ l 0).re with h | h
        · exact Or.inl (fun _ _ => h)
        · exact Or.inr (fun _ _ => h)
      · have : ∀ t ∈ Icc (0 : ℝ) 1, ((F t 0).1 l) = γ l t := by
          intro t ht; simp [hF, hF0, hl, clamp_of_mem ht]
        rcases side_of_avoid (Complex.continuous_re.comp (hγ l)) (x := x) (fun t ht h => hl
          ⟨l, rfl, t, ht, by change (γ l t).re = x at h; rw [h]; exact hx⟩) with h | h
        · exact Or.inl (fun t ht => by rw [this t ht]; exact h t ht)
        · exact Or.inr (fun t ht => by rw [this t ht]; exact h t ht)
    · have e0 : ∀ l, ((F 0 0).1 l) = γ l 0 := by
        intro l; simp [hF, hF0, hc0]
      simp only [e0]
      obtain ⟨m1, m2, m3, m4⟩ := hline _ (hJ l0 0 h0)
      refine (Finset.card_le_card ?_).trans (hK (((⌊(γ l0 0).re / w⌋ : ℤ) : ℝ) * w))
      intro l hl
      have hl' := (Finset.mem_filter.1 hl).2
      refine Finset.mem_filter.2 ⟨Finset.mem_univ _, (hl' _ m1).2 m3, ?_⟩
      have : ¬ ((⌊(γ l0 0).re / w⌋ : ℤ) : ℝ) * w + w ≤ (γ l 0).re := fun h =>
        absurd ((hl' _ m2).1 h) (not_le.2 m4)
      linarith
  have hC2 : |Q.val (pathWord Q (fun r => F 1 r))| ≤ C := by
    refine strip Q _ (lines.image (fun x => x - w / 4) ∪ lines.image (fun x => x + w / 4))
      (fun l x hx => ?_) (fun l0 => ?_)
    · by_cases hl : χ (cell l)
      · have e1 : ∀ t ∈ Icc (0 : ℝ) 1, ((F 1 t).1 l) = γ l t := by
          intro t ht; simp [hF, hF0, hl, clamp_of_mem ht]
        obtain ⟨l', hl', t', ht', hx0⟩ := hl
        obtain ⟨j0, -, hj0⟩ := Finset.mem_image.1 hx0
        have e2 : ∀ t ∈ Icc (0 : ℝ) 1, |(γ l t).re - (j0 : ℝ) * w| < w / 4 := by
          intro t ht
          rw [hj0]; exact hosc l l' hl'.symm t ht t' ht'
        have e3 : ∃ j : ℤ, x = j * w - w / 4 ∨ x = j * w + w / 4 := by
          rcases Finset.mem_union.1 hx with h | h
          · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 h
            obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hy
            exact ⟨j, Or.inl rfl⟩
          · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 h
            obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hy
            exact ⟨j, Or.inr rfl⟩
        obtain ⟨j, hj⟩ := e3
        rcases lt_trichotomy j j0 with h | h | h
        · left
          intro t ht
          rw [e1 t ht]
          have h2 := (abs_lt.1 (e2 t ht)).1
          have h3 : ((j : ℝ) + 1) * w ≤ j0 * w := by
            have : (j : ℝ) + 1 ≤ j0 := by exact_mod_cast h
            gcongr
          rcases hj with h4 | h4 <;> rw [h4] <;> linarith
        · subst h
          rcases hj with h4 | h4
          · left; intro t ht; rw [e1 t ht, h4]; linarith [(abs_lt.1 (e2 t ht)).1]
          · right; intro t ht; rw [e1 t ht, h4]; linarith [(abs_lt.1 (e2 t ht)).2]
        · right
          intro t ht
          rw [e1 t ht]
          have h2 := (abs_lt.1 (e2 t ht)).2
          have h3 : ((j0 : ℝ) + 1) * w ≤ j * w := by
            have : (j0 : ℝ) + 1 ≤ j := by exact_mod_cast h
            gcongr
          rcases hj with h4 | h4 <;> rw [h4] <;> linarith
      · have : ∀ t, ((F 1 t).1 l) = γ l 1 := by intro t; simp [hF, hF0, hl, hc1]
        simp only [this]
        rcases le_or_gt x (γ l 1).re with h | h
        · exact Or.inl (fun _ _ => h)
        · exact Or.inr (fun _ _ => h)
    · have e0 : ∀ l, ∃ t ∈ Icc (0 : ℝ) 1, ((F 1 0).1 l) = γ l t := by
        intro l
        by_cases hl : χ (cell l)
        · exact ⟨0, h0, by simp [hF, hF0, hl, hc0]⟩
        · exact ⟨1, h1, by simp [hF, hF0, hl, hc1]⟩
      obtain ⟨t0, ht0, e1⟩ := e0 l0
      obtain ⟨m1, m2, m3, m4⟩ := hline _ (hJ l0 t0 ht0)
      set x0 := ((⌊(γ l0 t0).re / w⌋ : ℤ) : ℝ) * w with hx0
      refine (Finset.card_le_card ?_).trans (hK (x0 - w / 2))
      intro l hl
      have hl' := (Finset.mem_filter.1 hl).2
      rw [e1] at hl'
      obtain ⟨t, ht, e2⟩ := e0 l
      rw [e2] at hl'
      have a1 : x0 - w / 4 ≤ (γ l t).re :=
        (hl' _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ m1))).2 (by linarith)
      have a2 : (γ l t).re < x0 + w + w / 4 := by
        by_contra hcon
        have := (hl' _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ m2))).1
          (not_lt.1 hcon)
        linarith
      have a3 := abs_lt.1 (hosc l l rfl 0 h0 t ht)
      refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_, ?_⟩ <;> linarith [a3.1, a3.2]
  have h3 := Q.quasi (pathWord Q (fun t => F t 0)) (pathWord Q (fun r => F 1 r))
  rw [abs_le] at *
  constructor <;> linarith [hC1.1, hC1.2, hC2.1, hC2.2, h3.1, h3.2]

end

/-! ### The isotopy of a homeomorphism supported in the unit disc -/

section

open Set

/-- Homeomorphisms of the plane supported in the unit disc. -/
private structure DiscHomeo where
  f : ℂ ≃ₜ ℂ
  out : ∀ z, 1 ≤ ‖z‖ → f z = z

namespace DiscHomeo

variable (a b : DiscHomeo)

private lemma norm_lt {z : ℂ} (hz : ‖z‖ < 1) : ‖a.f z‖ < 1 := by
  by_contra h
  rw [not_lt] at h
  have h1 := a.out _ h
  have h2 := a.f.injective h1
  rw [h2] at h
  linarith

/-- The Alexander isotopy. -/
private noncomputable def isotopy (t : ℝ) (z : ℂ) : ℂ :=
  if t ≤ 0 then z else (t : ℂ) * a.f ((t : ℂ)⁻¹ * z)

private lemma isotopy_zero (z : ℂ) : a.isotopy 0 z = z := by simp [isotopy]

private lemma isotopy_one (z : ℂ) : a.isotopy 1 z = a.f z := by simp [isotopy]

private lemma isotopy_inj (t : ℝ) : Function.Injective (a.isotopy t) := by
  intro z z' h
  unfold isotopy at h
  split_ifs at h with ht
  · exact h
  · have h0 : (t : ℂ) ≠ 0 := by
      have : t ≠ 0 := by linarith
      exact_mod_cast this
    have h1 := a.f.injective (mul_left_cancel₀ h0 h)
    exact mul_left_cancel₀ (inv_ne_zero h0) h1

/-- Composition. -/
private noncomputable def comp : DiscHomeo :=
    ⟨b.f.trans a.f, fun z hz => by simp [b.out z hz, a.out z hz]⟩

private lemma isotopy_comp (t : ℝ) (z : ℂ) : (a.comp b).isotopy t z = a.isotopy t (b.isotopy t z) :=
    by
  unfold isotopy
  split_ifs with ht
  · rfl
  · have h0 : (t : ℂ) ≠ 0 := by
      have : t ≠ 0 := by linarith
      exact_mod_cast this
    simp [comp, inv_mul_cancel_left₀ h0]

private lemma isotopy_dist {t : ℝ} (ht : 0 < t) (z : ℂ) : ‖a.isotopy t z - z‖ ≤ 2 * t := by
  unfold isotopy
  rw [ite_eq_right (not_le.2 ht)]
  have h0 : (t : ℂ) ≠ 0 := by exact_mod_cast ht.ne'
  by_cases h : ‖(t : ℂ)⁻¹ * z‖ < 1
  · have h1 := a.norm_lt h
    have h2 : (t : ℂ) * a.f ((t : ℂ)⁻¹ * z) - z =
        t * (a.f ((t : ℂ)⁻¹ * z) - (t : ℂ)⁻¹ * z) := by
      rw [mul_sub, mul_inv_cancel_left₀ h0]
    rw [h2, norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.le]
    have h3 := norm_sub_le (a.f ((t : ℂ)⁻¹ * z)) ((t : ℂ)⁻¹ * z)
    nlinarith
  · rw [a.out _ (not_lt.1 h), mul_inv_cancel_left₀ h0, sub_self, norm_zero]
    linarith

private lemma isotopy_cont : Continuous (fun p : ℝ × ℂ => a.isotopy p.1 p.2) := by
  rw [continuous_iff_continuousAt]
  rintro ⟨t0, z0⟩
  rcases lt_trichotomy t0 0 with h | h | h
  · have : (fun p : ℝ × ℂ => a.isotopy p.1 p.2) =ᶠ[nhds (t0, z0)] fun p => p.2 := by
      filter_upwards [(isOpen_lt continuous_fst continuous_const).mem_nhds h] with p hp
      exact ite_eq_left (le_of_lt hp)
    exact (continuous_snd.continuousAt).congr this.symm
  · subst h
    have h1 : ∀ p : ℝ × ℂ, ‖a.isotopy p.1 p.2 - p.2‖ ≤ 2 * |p.1| := by
      intro p
      rcases le_or_gt p.1 0 with h | h
      · have : a.isotopy p.1 p.2 = p.2 := ite_eq_left h
        rw [this, sub_self, norm_zero]; positivity
      · rw [abs_of_pos h]; exact a.isotopy_dist h p.2
    have h2 : Filter.Tendsto (fun p : ℝ × ℂ => a.isotopy p.1 p.2 - p.2) (nhds (0, z0)) (nhds 0) :=
      by
      refine squeeze_zero_norm h1 ?_
      have : Continuous (fun p : ℝ × ℂ => 2 * |p.1|) := by fun_prop
      have h3 := this.tendsto (0, z0)
      simpa using h3
    have h3 : Filter.Tendsto (fun p : ℝ × ℂ => (a.isotopy p.1 p.2 - p.2) + p.2) (nhds (0, z0))
        (nhds (0 + z0)) := h2.add continuous_snd.continuousAt
    have h4 : a.isotopy (0, z0).1 (0, z0).2 = 0 + z0 := by simp [isotopy]
    rw [ContinuousAt, h4]
    simpa using h3
  · have : (fun p : ℝ × ℂ => a.isotopy p.1 p.2) =ᶠ[nhds (t0, z0)]
        fun p => (p.1 : ℂ) * a.f ((p.1 : ℂ)⁻¹ * p.2) := by
      have ho : IsOpen {p : ℝ × ℂ | 0 < p.1} := isOpen_lt continuous_const continuous_fst
      filter_upwards [ho.mem_nhds h] with p hp
      exact ite_eq_right (not_le.2 hp)
    refine ContinuousAt.congr ?_ this.symm
    have h1 : ContinuousAt (fun p : ℝ × ℂ => (p.1 : ℂ)) (t0, z0) := by fun_prop
    have h0 : (t0 : ℂ) ≠ 0 := by exact_mod_cast h.ne'
    refine h1.mul (a.f.continuous.continuousAt.comp ?_)
    exact (h1.inv₀ h0).mul continuous_snd.continuousAt

end DiscHomeo

variable {n K : ℕ} {θ C : ℝ} (Q : BraidQuasi n K θ C)

/-- Moving a configuration. -/
private noncomputable def DiscHomeo.onConfig (a : DiscHomeo) (y : Config (Fin n)) : Config (Fin n)
    := ⟨a.f ∘ y.1, a.f.injective.comp y.2⟩

/-- The Alexander path. -/
private noncomputable def DiscHomeo.isotopyPath (a : DiscHomeo) (y : Config (Fin n)) (t : ℝ) :
    Config (Fin n) :=
  ⟨fun l => a.isotopy t (y.1 l), (a.isotopy_inj t).comp y.2⟩

/-- The braid of a homeomorphism. -/
private noncomputable def isotopyWord (a : DiscHomeo) (y : Config (Fin n)) : Q.𝒢 :=
    pathWord Q (a.isotopyPath y)

private lemma isotopyWord_comp (a b : DiscHomeo) (y : Config (Fin n)) :
    isotopyWord Q (a.comp b) y = isotopyWord Q b y * isotopyWord Q a (b.onConfig y) := by
  have hc : ContinuousOn (fun q : ℝ × ℝ => a.isotopyPath (b.isotopyPath y q.1) q.2)
      (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) := by
    refine (Continuous.subtype_mk (continuous_pi (fun l => ?_)) _).continuousOn
    exact a.isotopy_cont.comp (continuous_snd.prodMk
      (b.isotopy_cont.comp (continuous_fst.prodMk continuous_const)))
  have h := pathWord_tri Q (F := fun t r => a.isotopyPath (b.isotopyPath y t) r) hc
  have h1 : (fun t => a.isotopyPath (b.isotopyPath y t) t) = (a.comp b).isotopyPath y := by
    funext t
    apply Subtype.ext
    funext l
    exact (a.isotopy_comp b t _).symm
  have h2 : (fun t => a.isotopyPath (b.isotopyPath y t) 0) = b.isotopyPath y := by
    funext t
    apply Subtype.ext
    funext l
    exact a.isotopy_zero _
  have h3 : (fun r => a.isotopyPath (b.isotopyPath y 1) r) = a.isotopyPath (b.onConfig y) := by
    funext r
    congr 1
    apply Subtype.ext
    funext l
    exact b.isotopy_one _
  rw [h1, h2, h3] at h
  exact h

private lemma isotopyWord_path (a : DiscHomeo) (q : ℝ → Config (Fin n))
    (hq : ContinuousOn q (Icc 0 1)) :
    pathWord Q q * isotopyWord Q a (q 1) = isotopyWord Q a (q 0) *
      pathWord Q (fun t => a.onConfig (q t)) := by
  have hc : ContinuousOn (fun p : ℝ × ℝ => a.isotopyPath (q p.1) p.2)
      (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) := by
    have h1 : ContinuousOn (fun p : ℝ × ℝ => (p.2, q p.1)) (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) :=
      continuousOn_snd.prodMk (hq.comp continuousOn_fst (fun p hp => hp.1))
    have h2 : Continuous (fun x : ℝ × Config (Fin n) => a.isotopyPath x.2 x.1) := by
      refine Continuous.subtype_mk (continuous_pi (fun l => ?_)) _
      exact a.isotopy_cont.comp (continuous_fst.prodMk
        ((continuous_apply l).comp (continuous_subtype_val.comp continuous_snd)))
    exact h2.comp_continuousOn h1
  have h := pathWord_square Q (F := fun t r => a.isotopyPath (q t) r) hc
  have h1 : (fun t => a.isotopyPath (q t) 0) = q := by
    funext t; apply Subtype.ext; funext l; exact a.isotopy_zero _
  have h2 : (fun t => a.isotopyPath (q t) 1) = fun t => a.onConfig (q t) := by
    funext t; apply Subtype.ext; funext l; exact a.isotopy_one _
  rw [h1, h2] at h
  exact h

end

section

open Set

variable {n K : ℕ} {θ C : ℝ} (Q : BraidQuasi n K θ C)
variable {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
  [IsTopologicalAddGroup E] [ContinuousSMul ℝ E]

/-- Holonomy along the image of a segment. -/
private noncomputable def segWord (P : E → Config (Fin n)) (a b : E) : Q.𝒢 :=
    pathWord Q (fun t => P (a + t • (b - a)))

private lemma segWord_trans {P : E → Config (Fin n)} {D : Set E} (hD : Convex ℝ D)
    (hP' : ContinuousOn P D)
    {a b c : E} (ha : a ∈ D) (hb : b ∈ D) (hc : c ∈ D) :
    segWord Q P a b * segWord Q P b c = segWord Q P a c := by
  have hcont : ContinuousOn (fun p : ℝ × ℝ => P (a + p.1 • (b - a) + (p.1 * p.2) • (c - b)))
      (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) := by
    refine hP'.comp (Continuous.continuousOn (by fun_prop)) ?_
    rintro ⟨t, r⟩ ⟨ht, hr⟩
    have h1 : (1 - r) • b + r • c ∈ D := hD hb hc (by linarith [hr.2]) hr.1 (by ring)
    have h2 := hD ha h1 (show (0 : ℝ) ≤ 1 - t by linarith [ht.2]) ht.1 (by ring)
    convert h2 using 1
    simp only [smul_sub, smul_add, sub_smul, one_smul, smul_smul]
    module
  have h := pathWord_square Q (F := fun t r => P (a + t • (b - a) + (t * r) • (c - b))) hcont
  simp only [mul_zero, zero_smul, add_zero, one_smul, one_mul, zero_mul, mul_one] at h
  rw [pathWord_const, one_mul] at h
  have h1 : (fun r : ℝ => P (a + (b - a) + r • (c - b))) = fun r => P (b + r • (c - b)) := by
    funext r; congr 1; abel
  have h2 : (fun t : ℝ => P (a + t • (b - a) + t • (c - b))) = fun t => P (a + t • (c - a)) := by
    funext t; congr 1; module
  rw [h1, h2] at h
  exact h

omit [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] in
private lemma segWord_self {P : E → Config (Fin n)} (a : E) : segWord Q P a a = 1 := by
  rw [segWord]
  simp only [sub_self, smul_zero, add_zero]
  exact pathWord_const Q _

private lemma segWord_symm {P : E → Config (Fin n)} {D : Set E} (hD : Convex ℝ D)
    (hP' : ContinuousOn P D)
    {a b : E} (ha : a ∈ D) (hb : b ∈ D) : segWord Q P b a = (segWord Q P a b)⁻¹ := by
  rw [eq_inv_iff_mul_eq_one, segWord_trans Q hD hP' hb ha hb, segWord_self]

/-- A path split in steps. -/
private lemma segWord_steps {P : E → Config (Fin n)} {D : Set E} (hD : Convex ℝ D)
    (hP' : ContinuousOn P D)
    (a : ℕ → E) (M : ℕ) (ha : ∀ i ≤ M, a i ∈ D) :
    ((List.range M).map (fun i => segWord Q P (a i) (a (i + 1)))).prod = segWord Q P (a 0) (a M) :=
      by
  induction M with
  | zero => simp [segWord_self]
  | succ M ih =>
    rw [List.range_succ, List.map_append, List.prod_append, ih (fun i hi => ha i (by omega))]
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
    exact segWord_trans Q hD hP' (ha 0 (by omega)) (ha M (by omega)) (ha (M + 1) le_rfl)

private lemma val_one : |Q.val 1| ≤ C := by
  have := Q.quasi 1 1
  rw [mul_one] at this
  rw [show Q.val 1 - Q.val 1 - Q.val 1 = - Q.val 1 by ring, abs_neg] at this
  exact this

private lemma val_inv (g : Q.𝒢) : |Q.val g⁻¹ + Q.val g| ≤ 2 * C := by
  have h1 := Q.quasi g⁻¹ g
  rw [inv_mul_cancel] at h1
  have h2 := val_one Q
  rw [abs_le] at *
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]

private lemma val_prod (L : ℕ → Q.𝒢) (M : ℕ) {C' : ℝ} (h : ∀ i < M, |Q.val (L i)| ≤ C') :
    |Q.val ((List.range M).map L).prod| ≤ C + M * (C + C') := by
  induction M with
  | zero => simpa using val_one Q
  | succ M ih =>
    have h1 := ih (fun i hi => h i (by omega))
    have h2 := h M (by omega)
    rw [List.range_succ, List.map_append, List.prod_append]
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
    have h3 := Q.quasi ((List.range M).map L).prod (L M)
    push_cast
    rw [abs_le] at *
    constructor <;> nlinarith [h1.1, h1.2, h2.1, h2.2, h3.1, h3.2]

end

/-! ### Configurations with the same number of points in every square -/

section

open Set

variable {n : ℕ}

private lemma count_map_eq {κ : Type*} [DecidableEq κ] (L : List (Fin n))
    (hL : L.Perm Finset.univ.toList)
    (g : Fin n → κ) (k : κ) :
    (L.map g).count k = (Finset.univ.filter (fun l => g l = k)).card := by
  rw [(hL.map g).count_eq, List.count, List.countP_map, List.countP_eq_length_filter]
  rw [Finset.card_filter, ← List.countP_eq_length_filter]
  have : (Finset.univ : Finset (Fin n)).toList.countP ((fun x => x == k) ∘ g) =
      Multiset.countP (fun l => g l = k) (Finset.univ : Finset (Fin n)).val := by
    conv_rhs => rw [← Finset.coe_toList (Finset.univ : Finset (Fin n))]
    rw [Multiset.coe_countP]
    congr 1
  rw [this, Multiset.countP_eq_card_filter, ← Finset.card_filter]
  rfl

/-- Matching two configurations with the same number of points in every cell. -/
private lemma exists_matching {κ : Type*} [LinearOrder κ] (ce : ℂ → κ) {y y' : Fin n → ℂ}
    (hy : Function.Injective y) (hy' : Function.Injective y')
    (hcount : ∀ k, (Finset.univ.filter (fun l => ce (y l) = k)).card =
      (Finset.univ.filter (fun l => ce (y' l) = k)).card) :
    ∃ e : Fin n ≃ Fin n, (∀ l, ce (y' (e l)) = ce (y l)) ∧
      ∀ l l', ce (y l) = ce (y l') → horKey y l < horKey y l' → horKey y' (e l) < horKey y' (e l')
        := by
  classical
  set key : (Fin n → ℂ) → Fin n → κ ×ₗ (ℝ ×ₗ ℝ) := fun z l => toLex (ce (z l), horKey z l) with hkey
  have hinj : ∀ z : Fin n → ℂ, Function.Injective z → Function.Injective (key z) := by
    intro z hz a b h
    have h' : (ce (z a), horKey z a) = (ce (z b), horKey z b) := h
    exact horKey_inj hz (Prod.ext_iff.1 h').2
  have hk1 := hinj y hy
  have hk2 := hinj y' hy'
  set L := sortBy (key y) with hL
  set L' := sortBy (key y') with hL'
  have hlen : L.length = n := by rw [hL, sortBy_length, Fintype.card_fin]
  have hlen' : L'.length = n := by rw [hL', sortBy_length, Fintype.card_fin]
  -- the sequences of cells agree
  have hcell : L.map (fun l => ce (y l)) = L'.map (fun l => ce (y' l)) := by
    refine List.Perm.eq_of_pairwise (le := fun a b : κ => a ≤ b) ?_ ?_ ?_ ?_
    · intro a b _ _ h1 h2; exact le_antisymm h1 h2
    · rw [List.pairwise_map]
      refine (sortBy_lt hk1).imp ?_
      intro a b hab
      rcases Prod.Lex.toLex_lt_toLex.1 hab with h | h
      · exact h.le
      · exact h.1.le
    · rw [List.pairwise_map]
      refine (sortBy_lt hk2).imp ?_
      intro a b hab
      rcases Prod.Lex.toLex_lt_toLex.1 hab with h | h
      · exact h.le
      · exact h.1.le
    · rw [List.perm_iff_count]
      intro k
      rw [count_map_eq L (sortBy_perm _), count_map_eq L' (sortBy_perm _)]
      exact hcount k
  set e1 := List.Nodup.getEquivOfForallMemList L (sortBy_nodup _) (mem_sortBy _)
  set e2 := List.Nodup.getEquivOfForallMemList L' (sortBy_nodup _) (mem_sortBy _)
  set e : Fin n ≃ Fin n := (e1.symm.trans (finCongr (hlen.trans hlen'.symm))).trans e2 with he
  have h1 : ∀ j : Fin L.length, L.get j = e1 j := fun j => rfl
  refine ⟨e, fun l => ?_, fun l l' hc hlt => ?_⟩
  · set j := e1.symm l with hj
    have h3 : (L.map (fun l => ce (y l)))[j.1]? = some (ce (y l)) := by
      rw [List.getElem?_map, List.getElem?_eq_getElem j.2]
      have : L[j.1] = l := by
        change L.get j = l
        rw [h1, hj, Equiv.apply_symm_apply]
      rw [this]; rfl
    have hj' : j.1 < L'.length := by have := j.2; omega
    have h4 : (L'.map (fun l => ce (y' l)))[j.1]? = some (ce (y' (e l))) := by
      rw [List.getElem?_map, List.getElem?_eq_getElem hj']
      rfl
    rw [hcell, h4] at h3
    exact Option.some_inj.1 h3
  · have hltk : key y l < key y l' := Prod.Lex.toLex_lt_toLex.2 (Or.inr ⟨hc, hlt⟩)
    have hpos : (e1.symm l).1 < (e1.symm l').1 := by
      by_contra hcon
      rw [not_lt] at hcon
      rcases hcon.eq_or_lt with h | h
      · have : e1.symm l' = e1.symm l := Fin.ext h
        rw [e1.symm.injective this] at hltk
        exact lt_irrefl _ hltk
      · have h3 := List.pairwise_iff_get.1 (sortBy_lt hk1) (e1.symm l') (e1.symm l) h
        have h4 : (sortBy (key y)).get (e1.symm l') = l' := e1.apply_symm_apply l'
        have h5 : (sortBy (key y)).get (e1.symm l) = l := e1.apply_symm_apply l
        rw [h4, h5] at h3
        exact lt_asymm hltk h3
    have h3 := List.pairwise_iff_get.1 (sortBy_lt hk2)
      (finCongr (hlen.trans hlen'.symm) (e1.symm l))
      (finCongr (hlen.trans hlen'.symm) (e1.symm l')) hpos
    have h6 : ∀ l, ce (y' (e l)) = ce (y l) := by
      intro l
      set j := e1.symm l with hj
      have h3 : (L.map (fun l => ce (y l)))[j.1]? = some (ce (y l)) := by
        rw [List.getElem?_map, List.getElem?_eq_getElem j.2]
        have : L[j.1] = l := by
          change L.get j = l
          rw [h1, hj, Equiv.apply_symm_apply]
        rw [this]; rfl
      have hj' : j.1 < L'.length := by have := j.2; omega
      have h4 : (L'.map (fun l => ce (y' l)))[j.1]? = some (ce (y' (e l))) := by
        rw [List.getElem?_map, List.getElem?_eq_getElem hj']
        rfl
      rw [hcell, h4] at h3
      exact Option.some_inj.1 h3
    have h7 : key y' (e l) < key y' (e l') := h3
    rcases Prod.Lex.toLex_lt_toLex.1 h7 with h | h
    · rw [h6, h6, hc] at h
      exact absurd h (lt_irrefl _)
    · exact h.2

end

section

open Set

/-- The cell of a point in the grid of mesh `h`. -/
private noncomputable def gridCell (h : ℝ) (z : ℂ) : ℤ ×ₗ ℤ := toLex (⌊z.re / h⌋, ⌊z.im / h⌋)

private lemma floor_convex {h a b t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (hab : ⌊a / h⌋ = ⌊b / h⌋) :
    ⌊((1 - t) * a + t * b) / h⌋ = ⌊a / h⌋ := by
  rw [Int.floor_eq_iff]
  have h1 := Int.floor_le (a / h)
  have h2 := Int.lt_floor_add_one (a / h)
  have h3 := Int.floor_le (b / h)
  have h4 := Int.lt_floor_add_one (b / h)
  rw [← hab] at h3 h4
  have e : ((1 - t) * a + t * b) / h = (1 - t) * (a / h) + t * (b / h) := by ring
  rw [e]
  have ht1 := ht.1
  have ht2 : 0 ≤ 1 - t := by linarith [ht.2]
  constructor
  · nlinarith [mul_le_mul_of_nonneg_left h1 ht2, mul_le_mul_of_nonneg_left h3 ht1]
  · rcases ht1.eq_or_lt with h5 | h5
    · rw [← h5]; simp
    · nlinarith [mul_le_mul_of_nonneg_left h2.le ht2, mul_lt_mul_of_pos_left h4 h5]

/-- The point at time `t` of the segment from `z` to `z'`. -/
private noncomputable def segPoint (z z' : ℂ) (t : ℝ) : ℂ := (((1 - t : ℝ) : ℂ)) * z + (t : ℂ) * z'

private lemma segPoint_re (z z' : ℂ) (t : ℝ) : (segPoint z z' t).re = (1 - t) * z.re + t * z'.re :=
    by
  simp [segPoint]

private lemma segPoint_im (z z' : ℂ) (t : ℝ) : (segPoint z z' t).im = (1 - t) * z.im + t * z'.im :=
    by
  simp [segPoint]

private lemma segPoint_cont (z z' : ℂ) : Continuous (segPoint z z') := by unfold segPoint; fun_prop

private lemma gridCell_lin {h : ℝ} {z z' : ℂ} (hc : gridCell h z = gridCell h z') {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) : gridCell h (segPoint z z' t) = gridCell h z := by
  have h' : (⌊z.re / h⌋, ⌊z.im / h⌋) = (⌊z'.re / h⌋, ⌊z'.im / h⌋) := hc
  obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h'
  unfold gridCell
  rw [segPoint_re, segPoint_im, floor_convex ht h1, floor_convex ht h2]

private lemma norm_lin {z z' : ℂ} (hz : ‖z‖ ≤ 1) (hz' : ‖z'‖ ≤ 1) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    ‖segPoint z z' t‖ ≤ 1 := by
  unfold segPoint
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg ht.1,
    Real.norm_of_nonneg (by linarith [ht.2])]
  nlinarith [ht.1, ht.2]

private lemma segPoint_horKey {n : ℕ} {y y' : Fin n → ℂ} {a b : Fin n} (h : horKey y a < horKey y b)
    (h' : horKey y' a < horKey y' b) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    segPoint (y a) (y' a) t ≠ segPoint (y b) (y' b) t := by
  intro heq
  have h1 := congrArg Complex.re heq
  have h2 := congrArg Complex.im heq
  rw [segPoint_re, segPoint_re] at h1
  rw [segPoint_im, segPoint_im] at h2
  have ht1 := ht.1
  have ht2 : 0 ≤ 1 - t := by linarith [ht.2]
  rw [horKey_lt] at h h'
  have a1 : (y a).re ≤ (y b).re := by
    rcases h with h | h
    · exact h.le
    · exact h.1.le
  have a2 : (y' a).re ≤ (y' b).re := by
    rcases h' with h | h
    · exact h.le
    · exact h.1.le
  rcases ht1.eq_or_lt with h5 | h5
  · subst h5
    simp only [sub_zero, one_mul, zero_mul, add_zero] at h1 h2
    rcases h with h | h
    · linarith
    · linarith [h.2]
  · have b1 : (y' a).re = (y' b).re := by
      nlinarith [mul_le_mul_of_nonneg_left a1 ht2, mul_le_mul_of_nonneg_left a2 h5.le]
    have b2 : (y' a).im < (y' b).im := by
      rcases h' with h | h
      · linarith
      · exact h.2
    rcases ht2.eq_or_lt with h6 | h6
    · rw [← h6] at h2
      nlinarith
    · have b3 : (y a).re = (y b).re := by
        rw [b1] at h1
        have : (1 - t) * (y a).re = (1 - t) * (y b).re := by linarith
        exact mul_left_cancel₀ h6.ne' this
      have b4 : (y a).im < (y b).im := by
        rcases h with h | h
        · linarith
        · exact h.2
      nlinarith

variable {n K : ℕ} {θ C : ℝ} (Q : BraidQuasi n K θ C)

private lemma isotopyWord_relabel (a : DiscHomeo) (y : Config (Fin n)) (e : Fin n ≃ Fin n) :
    isotopyWord Q a (y.relabel e) = isotopyWord Q a y := pathWord_relabel Q (a.isotopyPath y) e

/-- The value of a homeomorphism does not depend much on the configuration, as long as the
numbers of points in the cells are the same. -/
private lemma isotopyWord_compare (a : DiscHomeo) (y y' : Config (Fin n)) {h w : ℝ} (hw : 0 < w)
    (hy : ∀ l, ‖y.1 l‖ ≤ 1) (hy' : ∀ l, ‖y'.1 l‖ ≤ 1)
    (hcount : ∀ k, (Finset.univ.filter (fun l => gridCell h (y.1 l) = k)).card =
      (Finset.univ.filter (fun l => gridCell h (y'.1 l) = k)).card)
    (hosc : ∀ z z' : ℂ, ‖z‖ ≤ 1 → ‖z'‖ ≤ 1 → gridCell h z = gridCell h z' →
      |z.re - z'.re| < w / 4 ∧ |(a.f z).re - (a.f z').re| < w / 4)
    (hK : ∀ x : ℝ, (Finset.univ.filter (fun l => (y.1 l).re ∈ Icc x (x + 2 * w))).card ≤ K)
    (hKa : ∀ x : ℝ, (Finset.univ.filter (fun l => (a.f (y.1 l)).re ∈ Icc x (x + 2 * w))).card ≤ K) :
    |Q.val (isotopyWord Q a y') - Q.val (isotopyWord Q a y)| ≤ 8 * C := by
  obtain ⟨e, he, he'⟩ := exists_matching (gridCell h) y.2 y'.2 hcount
  rw [← isotopyWord_relabel Q a y' e]
  set z' : Fin n → ℂ := fun l => y'.1 (e l) with hz'
  have hne : ∀ l l', l ≠ l' → gridCell h (y.1 l) = gridCell h (y.1 l') → ∀ t ∈ Icc (0 : ℝ) 1,
      segPoint (y.1 l) (z' l) t ≠ segPoint (y.1 l') (z' l') t := by
    intro l l' hll hc t ht
    rcases lt_or_gt_of_ne ((horKey_inj y.2).ne hll) with h1 | h1
    · exact segPoint_horKey (y' := z') h1 (he' l l' hc h1) ht
    · exact (segPoint_horKey (y' := z') h1 (he' l' l hc.symm h1) ht).symm
  have hcl : ∀ l, ∀ t ∈ Icc (0 : ℝ) 1, gridCell h (segPoint (y.1 l) (z' l) t) = gridCell h (y.1 l)
    := fun l t ht =>
    gridCell_lin (he l).symm ht
  have hinj : ∀ t : ℝ, Function.Injective (fun l => segPoint (y.1 l) (z' l) (clamp t)) := by
    intro t l l' heq
    by_contra hll
    by_cases hc : gridCell h (y.1 l) = gridCell h (y.1 l')
    · exact hne l l' hll hc _ (clamp_mem t) heq
    · apply hc
      rw [← hcl l _ (clamp_mem t), ← hcl l' _ (clamp_mem t)]
      exact congrArg (gridCell h) heq
  set q : ℝ → Config (Fin n) := fun t =>
    ⟨fun l => segPoint (y.1 l) (z' l) (clamp t), hinj t⟩ with hq
  have hqc : Continuous q := by
    refine Continuous.subtype_mk (continuous_pi (fun l => ?_)) _
    exact (segPoint_cont _ _).comp clamp_cont
  have hq0 : q 0 = y := by
    apply Subtype.ext
    funext l
    simp [hq, clamp, segPoint]
  have hq1 : q 1 = y'.relabel e := by
    apply Subtype.ext
    funext l
    simp [hq, clamp, segPoint, Config.relabel, hz']
  have key := isotopyWord_path Q a q hqc.continuousOn
  rw [hq0, hq1] at key
  have hN : ∀ l, ∀ t ∈ Icc (0 : ℝ) 1, ‖segPoint (y.1 l) (z' l) t‖ ≤ 1 := fun l t ht =>
    norm_lin (hy l) (hy' (e l)) ht
  have b1 : |Q.val (pathWord Q q)| ≤ 3 * C := by
    refine two_stage Q (fun l => segPoint (y.1 l) (z' l)) (fun l => gridCell h (y.1 l)) hw
      (fun l => segPoint_cont _ _) hne ?_ ?_ ?_ q ?_
    · intro l l' hc t ht t' ht' heq
      apply hc
      rw [← hcl l t ht, ← hcl l' t' ht', heq]
    · intro l l' hc t ht t' ht'
      exact (hosc _ _ (hN l t ht) (hN l' t' ht') (by rw [hcl l t ht, hcl l' t' ht', hc])).1
    · intro x
      have : ∀ l, segPoint (y.1 l) (z' l) 0 = y.1 l := by intro l; simp [segPoint]
      simp only [this]
      exact hK x
    · intro t ht
      funext l
      simp [hq, clamp_of_mem ht]
  have b2 : |Q.val (pathWord Q (fun t => a.onConfig (q t)))| ≤ 3 * C := by
    refine two_stage Q (fun l t => a.f (segPoint (y.1 l) (z' l) t)) (fun l => gridCell h (y.1 l)) hw
      (fun l => a.f.continuous.comp (segPoint_cont _ _)) ?_ ?_ ?_ ?_ (fun t => a.onConfig (q t)) ?_
    · intro l l' hll hc t ht heq
      exact hne l l' hll hc t ht (a.f.injective heq)
    · intro l l' hc t ht t' ht' heq
      apply hc
      rw [← hcl l t ht, ← hcl l' t' ht', a.f.injective heq]
    · intro l l' hc t ht t' ht'
      exact (hosc _ _ (hN l t ht) (hN l' t' ht') (by rw [hcl l t ht, hcl l' t' ht', hc])).2
    · intro x
      have : ∀ l, segPoint (y.1 l) (z' l) 0 = y.1 l := by intro l; simp [segPoint]
      simp only [this]
      exact hKa x
    · intro t ht
      funext l
      simp [hq, clamp_of_mem ht, DiscHomeo.onConfig]
  have c1 := Q.quasi (pathWord Q q) (isotopyWord Q a (y'.relabel e))
  have c2 := Q.quasi (isotopyWord Q a y) (pathWord Q (fun t => a.onConfig (q t)))
  rw [key] at c1
  rw [abs_le] at *
  constructor <;> linarith [b1.1, b1.2, b2.1, b2.2, c1.1, c1.2, c2.1, c2.2]

end

/-! ### Products of commutators -/

section

open Set
open scoped commutatorElement

namespace DiscHomeo

@[ext] private lemma ext' {a b : DiscHomeo} (h : ∀ z, a.f z = b.f z) : a = b := by
  cases a; cases b
  congr 1
  exact Homeomorph.ext h

private noncomputable instance instMulDiscHomeo : Mul DiscHomeo := ⟨comp⟩
private noncomputable instance instOneDiscHomeo : One DiscHomeo :=
  ⟨⟨Homeomorph.refl ℂ, fun _ _ => rfl⟩⟩
private noncomputable instance instInvDiscHomeo : Inv DiscHomeo :=
  ⟨fun a => ⟨a.f.symm, fun z hz => by
  rw [Homeomorph.symm_apply_eq, a.out z hz]⟩⟩

private lemma mul_f (a b : DiscHomeo) (z : ℂ) : (a * b).f z = a.f (b.f z) := rfl
private lemma one_f (z : ℂ) : (1 : DiscHomeo).f z = z := rfl
private lemma inv_f (a : DiscHomeo) (z : ℂ) : (a⁻¹).f z = a.f.symm z := rfl

private noncomputable instance instGroupDiscHomeo : Group DiscHomeo := Group.ofLeftAxioms
  (fun _ _ _ => ext' (fun _ => rfl)) (fun _ => ext' (fun _ => rfl))
  (fun a => ext' (fun z => by rw [mul_f, inv_f, one_f, Homeomorph.symm_apply_apply]))

end DiscHomeo

variable {n K : ℕ} {θ C : ℝ} (Q : BraidQuasi n K θ C)

private lemma isotopyWord_mul (a b : DiscHomeo) (y : Config (Fin n)) :
    isotopyWord Q (a * b) y = isotopyWord Q b y * isotopyWord Q a (b.onConfig y) :=
      isotopyWord_comp Q a b y

private lemma isotopyWord_one (y : Config (Fin n)) : isotopyWord Q 1 y = 1 := by
  have : (1 : DiscHomeo).isotopyPath y = fun _ => y := by
    funext t
    apply Subtype.ext
    funext l
    change (1 : DiscHomeo).isotopy t (y.1 l) = y.1 l
    unfold DiscHomeo.isotopy
    split_ifs with ht
    · rfl
    · have h0 : (t : ℂ) ≠ 0 := by
        have : t ≠ 0 := by linarith
        exact_mod_cast this
      rw [DiscHomeo.one_f, mul_inv_cancel_left₀ h0]
  rw [isotopyWord, this, pathWord_const]

/-- The configuration `y` is almost invariant for the letters `a` under the elements of `U`. -/
private def AlmostInv (y : Config (Fin n)) (C2 : ℝ) (a : DiscHomeo) (U : Set DiscHomeo) : Prop :=
  ∀ u ∈ U, |Q.val (isotopyWord Q a (u.onConfig y)) - Q.val (isotopyWord Q a y)| ≤ C2

private lemma val_mul_letter {y : Config (Fin n)} {C2 : ℝ} {a : DiscHomeo} {U : Set DiscHomeo}
    (h : AlmostInv Q y C2 a U)
    {u : DiscHomeo} (hu : u ∈ U) :
    |Q.val (isotopyWord Q (a * u) y) - Q.val (isotopyWord Q a y) - Q.val (isotopyWord Q u y)| ≤ C +
      C2 := by
  have h1 := h u hu
  have h2 := Q.quasi (isotopyWord Q u y) (isotopyWord Q a (u.onConfig y))
  rw [← isotopyWord_mul] at h2
  rw [abs_le] at *
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]

private lemma val_list {y : Config (Fin n)} {C2 : ℝ} {U : Set DiscHomeo} (L : List DiscHomeo)
    (hL : ∀ a ∈ L, AlmostInv Q y C2 a U) (hU : ∀ L' : List DiscHomeo, L' <:+ L → L'.prod ∈ U) :
    |Q.val (isotopyWord Q L.prod y) - (L.map (fun a => Q.val (isotopyWord Q a y))).sum| ≤
      C + L.length * (C + C2) := by
  induction L with
  | nil =>
    simp only [List.prod_nil, isotopyWord_one, List.map_nil, List.sum_nil, sub_zero,
      List.length_nil,
      Nat.cast_zero, zero_mul, add_zero]
    exact val_one Q
  | cons a L ih =>
    have h1 := ih (fun b hb => hL b (by simp [hb]))
      (fun L' hL' => hU L' (hL'.trans (List.suffix_cons a L)))
    have h2 := val_mul_letter Q (hL a (by simp)) (hU L (List.suffix_cons a L))
    simp only [List.prod_cons, List.map_cons, List.sum_cons, List.length_cons]
    push_cast
    rw [abs_le] at *
    constructor <;> nlinarith [h1.1, h1.2, h2.1, h2.2]

/-- The letters of a product of commutators. -/
private noncomputable def letters (a b : ℕ → DiscHomeo) : ℕ → List DiscHomeo
  | 0 => []
  | m + 1 => a m :: b m :: (a m)⁻¹ :: (b m)⁻¹ :: letters a b m

private lemma letters_length (a b : ℕ → DiscHomeo) (m : ℕ) : (letters a b m).length = 4 * m := by
  induction m with
  | zero => rfl
  | succ m ih => simp only [letters, List.length_cons, ih]; omega

/-- Products of commutators have bounded values on almost invariant configurations. -/
private lemma val_commutators {y : Config (Fin n)} {C2 : ℝ} {U : Set DiscHomeo}
    (a b : ℕ → DiscHomeo) (m : ℕ)
    (hL : ∀ c ∈ letters a b m, AlmostInv Q y C2 c U)
    (hU : ∀ L' : List DiscHomeo, L' <:+ letters a b m → L'.prod ∈ U)
    (hU2 : ∀ i < m, a i ∈ U ∧ b i ∈ U) :
    |Q.val (isotopyWord Q (letters a b m).prod y)| ≤ C + m * (8 * C + 6 * C2) := by
  have h1 := val_list Q (letters a b m) hL hU
  rw [letters_length] at h1
  have h2 : |((letters a b m).map (fun a => Q.val (isotopyWord Q a y))).sum| ≤ m * (4 * C + 2 * C2)
    := by
    have key : ∀ m', m' ≤ m → |((letters a b m').map (fun a => Q.val (isotopyWord Q a y))).sum| ≤
        m' * (4 * C + 2 * C2) := by
      have hmem : ∀ i < m, (a i)⁻¹ ∈ letters a b m ∧ (b i)⁻¹ ∈ letters a b m := by
        clear h1 hL hU hU2
        induction m with
        | zero => intro i hi; omega
        | succ m ih =>
          intro i hi
          rcases Nat.lt_or_ge i m with h | h
          · have := ih i h
            simp [letters, this.1, this.2]
          · obtain rfl : i = m := by omega
            simp [letters]
      intro m' hm'
      induction m' with
      | zero => simp [letters]
      | succ m' ih =>
        have h3 := ih (by omega)
        have hinv : ∀ c, c⁻¹ ∈ letters a b m → c ∈ U →
            |Q.val (isotopyWord Q c⁻¹ y) + Q.val (isotopyWord Q c y)| ≤ 2 * C + C2 := by
          intro c hc hcU
          have h4 := val_mul_letter Q (hL _ hc) hcU
          rw [inv_mul_cancel, isotopyWord_one] at h4
          have h5 := val_one Q
          rw [abs_le] at *
          constructor <;> linarith [h4.1, h4.2, h5.1, h5.2]
        have h4 := hinv (a m') (hmem m' (by omega)).1 (hU2 m' (by omega)).1
        have h5 := hinv (b m') (hmem m' (by omega)).2 (hU2 m' (by omega)).2
        simp only [letters, List.map_cons, List.sum_cons]
        push_cast
        rw [abs_le] at *
        constructor <;> nlinarith [h3.1, h3.2, h4.1, h4.2, h5.1, h5.2]
    exact key m le_rfl
  push_cast at h1
  rw [abs_le] at *
  constructor <;> nlinarith [h1.1, h1.2, h2.1, h2.2]

end

/-! ### Choice of the points -/

section

open Set MeasureTheory

/-- Simultaneous approximation: arbitrarily large multiples of finitely many reals are close to
integers. -/
private lemma dirichlet {ι : Type*} [Finite ι] (a : ι → ℝ) {η : ℝ} (hη : 0 < η) (N0 : ℕ) :
    ∃ q : ℕ, N0 ≤ q ∧ 1 ≤ q ∧ ∀ s, |q * a s - round (q * a s)| < η := by
  have := Fintype.ofFinite ι
  set x : ℕ → ι → ℝ := fun q s => Int.fract (q * a s) with hx
  have hmem : ∀ q, x q ∈ Set.pi univ (fun _ : ι => Icc (0 : ℝ) 1) := fun q s _ =>
    ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩
  have hK : IsCompact (Set.pi univ (fun _ : ι => Icc (0 : ℝ) 1)) :=
    isCompact_univ_pi (fun _ => isCompact_Icc)
  obtain ⟨z, -, φ, hφ, hlim⟩ := hK.tendsto_subseq hmem
  have hc := hlim.cauchySeq
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff'.1 hc η hη
  have h1 := hN (N + N0 + 1) (by omega)
  have h2 : φ N + (N0 + 1) ≤ φ (N + N0 + 1) := by
    have := hφ.add_le_nat (N0 + 1) N
    rw [show N + N0 + 1 = N0 + 1 + N by omega]
    omega
  refine ⟨φ (N + N0 + 1) - φ N, by omega, by omega, fun s => ?_⟩
  have h3 : |x (φ (N + N0 + 1)) s - x (φ N) s| < η := by
    have := (dist_pi_lt_iff hη).1 h1 s
    rwa [Real.dist_eq] at this
  refine lt_of_le_of_lt (round_le _ (⌊(φ (N + N0 + 1) : ℝ) * a s⌋ - ⌊(φ N : ℝ) * a s⌋)) ?_
  convert h3 using 2
  simp only [hx, Int.fract]
  push_cast [Nat.cast_sub (show φ N ≤ φ (N + N0 + 1) by omega)]
  ring

/-- Points chosen one after the other, avoiding null sets. -/
private lemma choose_points {μ : Measure ℂ} (bad : ℂ → Set ℂ) (hbad : ∀ p, μ (bad p) = 0)
    (bad0 : Set ℂ)
    (hbad0 : μ bad0 = 0) (n : ℕ) (P : Fin n → Set ℂ) (hP : ∀ l, μ (P l) ≠ 0) :
    ∃ y : Fin n → ℂ, (∀ l, y l ∈ P l ∧ y l ∉ bad0) ∧ ∀ l l', l < l' → y l' ∉ bad (y l) := by
  induction n with
  | zero => exact ⟨Fin.elim0, fun l => l.elim0, fun l => l.elim0⟩
  | succ n ih =>
    obtain ⟨y, h1, h2⟩ := ih (fun l => P l.castSucc) (fun l => hP _)
    have h3 : (P (Fin.last n) \ (bad0 ∪ ⋃ l, bad (y l))).Nonempty := by
      rw [nonempty_iff_ne_empty]
      intro h4
      have h5 : μ (bad0 ∪ ⋃ l, bad (y l)) = 0 :=
        measure_union_null hbad0 (measure_iUnion_null (fun l => hbad _))
      exact hP (Fin.last n) (measure_mono_null (sdiff_eq_empty.1 h4) h5)
    obtain ⟨z, hz1, hz2⟩ := h3
    refine ⟨Fin.snoc y z, fun l => ?_, fun l l' hl => ?_⟩
    · refine Fin.lastCases ?_ (fun l => ?_) l
      · simp only [Fin.snoc_last]
        exact ⟨hz1, fun h => hz2 (Or.inl h)⟩
      · simp only [Fin.snoc_castSucc]
        exact h1 l
    · revert hl
      refine Fin.lastCases ?_ (fun l' => ?_) l'
      · intro hl
        obtain ⟨l0, rfl⟩ : ∃ l0 : Fin n, l = l0.castSucc :=
          ⟨l.castLT hl, by simp⟩
        simp only [Fin.snoc_last, Fin.snoc_castSucc]
        exact fun h => hz2 (Or.inr (mem_iUnion.2 ⟨l0, h⟩))
      · intro hl
        obtain ⟨l0, rfl⟩ : ∃ l0 : Fin n, l = l0.castSucc :=
          ⟨l.castLT (hl.trans (Fin.castSucc_lt_last _)), by simp⟩
        simp only [Fin.snoc_castSucc]
        exact h2 l0 l' (by simpa using hl)

open scoped Classical in
/-- Selection of a finite set of points with prescribed statistics. -/
private theorem selection {μ : Measure ℂ} [IsProbabilityMeasure μ] {R : ℕ} (A : Fin R → Set ℂ)
    (hA : ∀ i, MeasurableSet (A i)) {ε : ℝ} (hε : 0 < ε) (N0 : ℕ) (bad : ℂ → Set ℂ)
    (hbad : ∀ p, μ (bad p) = 0) (bad0 : Set ℂ) (hbad0 : μ bad0 = 0) :
    ∃ n : ℕ, N0 ≤ n ∧ 1 ≤ n ∧ ∃ y : Fin n → ℂ, (∀ l, y l ∉ bad0) ∧
      (∀ l l', l < l' → y l' ∉ bad (y l)) ∧
      (∀ i, |((Finset.univ.filter (fun l => y l ∈ A i)).card : ℝ) - n * μ.real (A i)| ≤ n * ε) ∧
      ∀ i j, μ (A i) = μ (A j) → (Finset.univ.filter (fun l => y l ∈ A i)).card =
        (Finset.univ.filter (fun l => y l ∈ A j)).card := by
  -- atoms
  set P : (Fin R → Bool) → Set ℂ := fun s => {z | ∀ i, (z ∈ A i ↔ s i = true)} with hP
  have hPm : ∀ s, MeasurableSet (P s) := by
    intro s
    have : P s = ⋂ i, (if s i = true then A i else (A i)ᶜ) := by
      ext z
      simp only [hP, mem_ofPred_eq, mem_iInter]
      refine forall_congr' (fun i => ?_)
      by_cases h : s i = true <;> simp [h]
    rw [this]
    refine MeasurableSet.iInter (fun i => ?_)
    split_ifs
    · exact hA i
    · exact (hA i).compl
  have hPd : Pairwise (fun s s' => Disjoint (P s) (P s')) := by
    intro s s' hss
    rw [Set.disjoint_left]
    intro z hz hz'
    apply hss
    funext i
    have h1 := hz i
    have h2 := hz' i
    by_cases h : z ∈ A i
    · rw [h1.1 h, h2.1 h]
    · have h3 : s i = false := by simpa using fun h4 => h (h1.2 h4)
      have h4 : s' i = false := by simpa using fun h4 => h (h2.2 h4)
      rw [h3, h4]
  have hreal : ∀ i, μ.real (A i) = ∑ s ∈ Finset.univ.filter (fun s : Fin R → Bool => s i = true),
      μ.real (P s) := by
    intro i
    have h1 : A i = ⋃ s ∈ Finset.univ.filter (fun s : Fin R → Bool => s i = true), P s := by
      ext z
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_iUnion, exists_prop]
      constructor
      · intro hz
        exact ⟨fun j => decide (z ∈ A j), by simpa using hz, fun j => by simp⟩
      · rintro ⟨s, h1, h2⟩
        exact (h2 i).2 h1
    conv_lhs => rw [h1]
    exact measureReal_biUnion_finset (fun s _ s' _ h => hPd h) (fun s _ => hPm s)
  have htot : ∑ s, μ.real (P s) = 1 := by
    have h1 : (⋃ s ∈ (Finset.univ : Finset (Fin R → Bool)), P s) = univ := by
      ext z
      simp only [Finset.mem_univ, iUnion_true, mem_iUnion, mem_univ, iff_true]
      exact ⟨fun j => decide (z ∈ A j), fun j => by simp⟩
    have h2 := measureReal_biUnion_finset (μ := μ) (s := (Finset.univ : Finset (Fin R → Bool)))
      (f := P) (fun s _ s' _ h => hPd h) (fun s _ => hPm s)
    rw [h1] at h2
    rw [← h2]; simp
  -- the integers
  set S : ℝ := (Fintype.card (Fin R → Bool) : ℝ) with hS
  have hSpos : 0 < S := by
    rw [hS]; exact_mod_cast Fintype.card_pos
  set η := min (ε / (4 * S)) (1 / (4 * S)) with hη
  have hηpos : 0 < η := lt_min (by positivity) (by positivity)
  have hη1 : S * η ≤ ε / 4 := by
    calc S * η ≤ S * (ε / (4 * S)) := by gcongr; exact min_le_left _ _
      _ = ε / 4 := by field_simp
  have hη2 : S * η ≤ 1 / 4 := by
    calc S * η ≤ S * (1 / (4 * S)) := by gcongr; exact min_le_right _ _
      _ = 1 / 4 := by field_simp
  obtain ⟨q, hq1, hq2, hq3⟩ := dirichlet (fun s => μ.real (P s)) hηpos (N0 + 1)
  set N : (Fin R → Bool) → ℕ := fun s => (round ((q : ℝ) * μ.real (P s))).toNat with hN
  have hNr : ∀ s, |(N s : ℝ) - q * μ.real (P s)| < η := by
    intro s
    have h1 : 0 ≤ round ((q : ℝ) * μ.real (P s)) := by
      rw [round_eq]
      apply Int.floor_nonneg.2
      have : 0 ≤ (q : ℝ) * μ.real (P s) := by positivity
      linarith
    have h2 : (N s : ℝ) = round ((q : ℝ) * μ.real (P s)) := by
      have : ((N s : ℤ) : ℝ) = ((round ((q : ℝ) * μ.real (P s)) : ℤ) : ℝ) := by
        rw [hN, Int.toNat_of_nonneg h1]
      exact_mod_cast this
    rw [h2, abs_sub_comm]
    exact hq3 s
  have hN0 : ∀ s, 0 < N s → μ (P s) ≠ 0 := by
    intro s hs h0
    have : μ.real (P s) = 0 := by simp [Measure.real, h0]
    rw [hN] at hs
    simp [this] at hs
  have hsum : ∀ T : Finset (Fin R → Bool), |((∑ s ∈ T, N s : ℕ) : ℝ) -
      q * ∑ s ∈ T, μ.real (P s)| ≤ S * η := by
    intro T
    push_cast
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc _ ≤ ∑ s ∈ T, η := Finset.sum_le_sum (fun s _ => (hNr s).le)
      _ = T.card * η := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ S * η := by
        have : (T.card : ℝ) ≤ S := by rw [hS]; exact_mod_cast Finset.card_le_univ T
        gcongr
  set n := ∑ s, N s with hn
  have hnq : |(n : ℝ) - q| ≤ S * η := by
    have := hsum Finset.univ
    rwa [htot, mul_one] at this
  have hn1 : N0 + 1 ≤ n := by
    have h1 := (abs_le.1 hnq).1
    have h2 : ((N0 + 1 : ℕ) : ℝ) ≤ q := by exact_mod_cast hq1
    have h3 : ((N0 + 1 : ℕ) : ℝ) < ((n + 1 : ℕ) : ℝ) := by push_cast at h2 ⊢; linarith
    have h4 : N0 + 1 < n + 1 := by exact_mod_cast h3
    omega
  set e : Fin n ≃ (Σ s, Fin (N s)) := (Fintype.equivFinOfCardEq (by simp [hn])).symm with he
  obtain ⟨y, hy1, hy2⟩ := choose_points bad hbad bad0 hbad0 n (fun l => P (e l).1)
    (fun l => hN0 _ (lt_of_le_of_lt (Nat.zero_le _) (e l).2.2))
  have hcount : ∀ i, (Finset.univ.filter (fun l => y l ∈ A i)).card =
      ∑ s ∈ Finset.univ.filter (fun s : Fin R → Bool => s i = true), N s := by
    intro i
    have h1 : (Finset.univ.filter (fun l => y l ∈ A i)) =
        Finset.univ.filter (fun l => (e l).1 i = true) :=
      Finset.filter_congr (fun l _ => (hy1 l).1 i)
    rw [h1]
    have h2 : (Finset.univ.filter (fun l => (e l).1 i = true)).card =
        (Finset.univ.filter (fun x : Σ s, Fin (N s) => x.1 i = true)).card := by
      refine Finset.card_equiv e (fun l => ?_)
      simp
    rw [h2]
    have h3 : (Finset.univ.filter (fun x : Σ s, Fin (N s) => x.1 i = true)) =
        (Finset.univ.filter (fun s : Fin R → Bool => s i = true)).sigma
          (fun s => (Finset.univ : Finset (Fin (N s)))) := by
      ext x
      simp
    rw [h3, Finset.card_sigma]
    simp
  refine ⟨n, by omega, by omega, y, fun l => (hy1 l).2, hy2, fun i => ?_, fun i j hij => ?_⟩
  · rw [hcount, hreal]
    have h1 := hsum (Finset.univ.filter (fun s : Fin R → Bool => s i = true))
    have h2 : 0 ≤ μ.real (A i) := measureReal_nonneg
    have h3 : μ.real (A i) ≤ 1 := measureReal_le_one
    rw [← hreal] at h1 ⊢
    have h4 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
    have h5 : |((n : ℝ) - q) * μ.real (A i)| ≤ S * η := by
      rw [abs_mul, abs_of_nonneg h2]
      calc _ ≤ |(n : ℝ) - q| * 1 := by gcongr
        _ ≤ _ := by rw [mul_one]; exact hnq
    have h6 : ε ≤ n * ε := by nlinarith
    rw [abs_le] at h1 h5 ⊢
    constructor <;> nlinarith [h1.1, h1.2, h5.1, h5.2]
  · rw [hcount, hcount]
    have h1 := hsum (Finset.univ.filter (fun s : Fin R → Bool => s i = true))
    have h2 := hsum (Finset.univ.filter (fun s : Fin R → Bool => s j = true))
    rw [← hreal] at h1 h2
    have h3 : μ.real (A i) = μ.real (A j) := by simp [Measure.real, hij]
    rw [h3] at h1
    set x := ∑ s ∈ Finset.univ.filter (fun s : Fin R → Bool => s i = true), N s
    set x' := ∑ s ∈ Finset.univ.filter (fun s : Fin R → Bool => s j = true), N s
    have h4 : |(x : ℝ) - x'| < 1 := by
      rw [abs_le] at h1 h2
      rw [abs_lt]
      constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
    have h5 : |(x : ℤ) - x'| < 1 := by exact_mod_cast h4
    rw [abs_lt] at h5
    omega

end

/-! ### One point that turns around others -/

section

variable {B : Type*} [Group B] {s : ℕ → B}
variable {ι : Type*} [DecidableEq ι]

/-- `leftWord s p k = s (p+k-1) * ... * s p`. -/
private def leftWord (s : ℕ → B) (p : ℕ) : ℕ → B
  | 0 => 1
  | k + 1 => s (p + k) * leftWord s p k

private lemma loopWord_eq (p q : ℕ) : loopWord s p q = leftWord s p q * rightWord s p q := by
  induction q with
  | zero => simp [loopWord, leftWord]
  | succ q ih => rw [loopWord, ih, leftWord, rightWord_succ]; group

/-- Removing the last points does not contribute. -/
private lemma sortWord_last (H X D : List ι) (hnd : (X ++ D).Nodup) :
    sortWord s (D.reverse ++ H) (X ++ D) = sortWord s H X := by
  induction D using List.reverseRecOn with
  | nil => simp
  | append_singleton D d ih =>
    have hd : d ∉ X ++ D := by
      have h1 : (X ++ D ++ [d]).Nodup := by rwa [List.append_assoc]
      intro h
      exact (List.nodup_append.1 h1).2.2 d h d (by simp) rfl
    have hnd' : (X ++ D).Nodup := by
      have h1 : (X ++ D ++ [d]).Nodup := by rwa [List.append_assoc]
      exact (List.nodup_append.1 h1).1
    have e1 : (X ++ (D ++ [d])).idxOf d = (X ++ D).length := by
      rw [← List.append_assoc, List.idxOf_append_of_notMem hd]; simp
    have e2 : (X ++ (D ++ [d])).erase d = X ++ D := by
      rw [← List.append_assoc, List.erase_append_right _ hd]; simp
    rw [List.reverse_append, List.reverse_singleton, List.singleton_append, List.cons_append,
      sortWord,
      e1, e2, ih hnd']
    have e3 : (X ++ (D ++ [d])).length - 1 - (X ++ D).length = 0 := by simp
    rw [e3, rightWord_zero, one_mul]

/-- The points `I` pass below the point `l` to the right of it. -/
private lemma sortWord_pass (H A I : List ι) (l : ι) (hnd : (A ++ (I ++ [l])).Nodup) :
    sortWord s (I.reverse ++ H) (A ++ (I ++ [l])) = leftWord s A.length I.length *
      sortWord s H (A ++ [l]) := by
  induction I using List.reverseRecOn with
  | nil => simp [leftWord]
  | append_singleton I d ih =>
    have h1 : (A ++ I ++ (d :: [l])).Nodup := by simpa using hnd
    have hd : d ∉ A ++ I := by
      intro h
      exact (List.nodup_append.1 h1).2.2 d h d (by simp) rfl
    have hnd' : (A ++ (I ++ [l])).Nodup := by
      refine hnd.sublist ?_
      simp
    have e1 : (A ++ (I ++ [d] ++ [l])).idxOf d = A.length + I.length := by
      have : A ++ (I ++ [d] ++ [l]) = (A ++ I) ++ (d :: [l]) := by simp
      rw [this, List.idxOf_append_of_notMem hd]; simp
    have e2 : (A ++ (I ++ [d] ++ [l])).erase d = A ++ (I ++ [l]) := by
      have : A ++ (I ++ [d] ++ [l]) = (A ++ I) ++ (d :: [l]) := by simp
      rw [this, List.erase_append_right _ hd]; simp
    rw [List.reverse_append, List.reverse_singleton, List.singleton_append, List.cons_append,
      sortWord,
      e1, e2, ih hnd']
    have e3 : (A ++ (I ++ [d] ++ [l])).length - 1 - (A.length + I.length) = 1 := by
      simp; omega
    rw [e3, rightWord_succ, rightWord_zero, one_mul, List.length_append, List.length_singleton,
      leftWord, add_zero,
      mul_assoc]

/-- The point `l` passes below the points `I` to the right of them. -/
private lemma sortWord_cons_pass (H A I : List ι) (l : ι) (hl : l ∉ A) :
    sortWord s (l :: H) (A ++ (l :: I)) = rightWord s A.length I.length * sortWord s H (A ++ I) :=
      by
  have e1 : (A ++ (l :: I)).idxOf l = A.length := by
    rw [List.idxOf_append_of_notMem hl]; simp
  have e2 : (A ++ (l :: I)).erase l = A ++ I := by
    rw [List.erase_append_right _ hl]; simp
  have e3 : (A ++ (l :: I)).length - 1 - A.length = I.length := by simp
  rw [sortWord, e1, e2, e3]

/-- `l` passes above the points of `I` from their right to their left. -/
private lemma swapWord_over (A I E : List ι) (l : ι) (hnd : (A ++ (I ++ (l :: E))).Nodup) :
    swapWord s (E.reverse ++ (I.reverse ++ (l :: A.reverse))) (A ++ (I ++ (l :: E)))
      (A ++ (l :: (I ++ E))) = leftWord s A.length I.length := by
  have hnd2 : (A ++ (l :: (I ++ E))).Nodup := by
    refine (List.Perm.nodup_iff ?_).1 hnd
    exact List.Perm.append_left A List.perm_middle
  have h1 : sortWord s (E.reverse ++ (I.reverse ++ (l :: A.reverse))) (A ++ (I ++ (l :: E))) =
      leftWord s A.length I.length := by
    have e : A ++ (I ++ (l :: E)) = (A ++ (I ++ [l])) ++ E := by simp
    rw [e] at hnd ⊢
    rw [sortWord_last _ _ _ hnd, sortWord_pass _ _ _ _ (List.nodup_append.1 hnd).1]
    have h2 : sortWord s (l :: A.reverse) (A ++ [l]) = 1 := by
      have hl : l ∉ A := by
        have h3 := (List.nodup_append.1 hnd).1
        intro h
        exact (List.nodup_append.1 h3).2.2 l h l (by simp) rfl
      have h4 := sortWord_cons_pass (s := s) A.reverse A [] l hl
      rw [h4]
      have h5 := sortWord_last (s := s) ([] : List ι) ([] : List ι) A (by
        simpa using (List.nodup_append.1 (List.nodup_append.1 hnd).1).1)
      simp only [List.append_nil, List.nil_append] at h5 ⊢
      rw [h5]; simp [sortWord]
    rw [h2, mul_one]
  have h2 : sortWord s (E.reverse ++ (I.reverse ++ (l :: A.reverse))) (A ++ (l :: (I ++ E))) = 1 :=
    by
    have e : A ++ (l :: (I ++ E)) = ((A ++ [l]) ++ I) ++ E := by simp
    rw [e] at hnd2 ⊢
    rw [sortWord_last _ _ _ hnd2, sortWord_last _ _ _ (List.nodup_append.1 hnd2).1]
    have hnd3 := (List.nodup_append.1 (List.nodup_append.1 hnd2).1).1
    have hl : l ∉ A := fun h => (List.nodup_append.1 hnd3).2.2 l h l (by simp) rfl
    rw [show A ++ [l] = A ++ (l :: []) from rfl, sortWord_cons_pass _ _ _ _ hl]
    have h5 := sortWord_last (s := s) ([] : List ι) ([] : List ι) A (by
      simpa using (List.nodup_append.1 hnd3).1)
    simp only [List.append_nil, List.nil_append] at h5 ⊢
    rw [h5]; simp [sortWord]
  rw [swapWord, h1, h2, inv_one, mul_one]

/-- `l` passes below the points of `I` from their left to their right. -/
private lemma swapWord_under (A I E : List ι) (l : ι) (hnd : (A ++ (I ++ (l :: E))).Nodup) :
    swapWord s (E.reverse ++ (l :: (I.reverse ++ A.reverse))) (A ++ (l :: (I ++ E)))
      (A ++ (I ++ (l :: E))) = rightWord s A.length I.length := by
  have hnd2 : (A ++ (l :: (I ++ E))).Nodup := by
    refine (List.Perm.nodup_iff ?_).1 hnd
    exact List.Perm.append_left A List.perm_middle
  have hAI : (A ++ I).Nodup := by
    refine hnd.sublist ?_
    rw [← List.append_assoc]
    exact List.sublist_append_left _ _
  have hA : sortWord s A.reverse A = 1 := by
    have h5 := sortWord_last (s := s) ([] : List ι) ([] : List ι) A (by
      simpa using (List.nodup_append.1 hnd).1)
    simp only [List.append_nil, List.nil_append] at h5
    rw [h5]; simp [sortWord]
  have hl : l ∉ A := fun h => (List.nodup_append.1 hnd2).2.2 l h l (by simp) rfl
  have h1 : sortWord s (E.reverse ++ (l :: (I.reverse ++ A.reverse))) (A ++ (l :: (I ++ E))) =
      rightWord s A.length I.length := by
    have e : A ++ (l :: (I ++ E)) = (A ++ (l :: I)) ++ E := by simp
    rw [e] at hnd2 ⊢
    rw [sortWord_last _ _ _ hnd2, sortWord_cons_pass _ _ _ _ hl, sortWord_last _ _ _ hAI, hA,
      mul_one]
  have h2 : sortWord s (E.reverse ++ (l :: (I.reverse ++ A.reverse))) (A ++ (I ++ (l :: E))) = 1 :=
    by
    have e : A ++ (I ++ (l :: E)) = ((A ++ I) ++ (l :: [])) ++ E := by simp
    rw [e] at hnd ⊢
    have hl2 : l ∉ A ++ I := by
      have h3 := (List.nodup_append.1 hnd).1
      intro h
      exact (List.nodup_append.1 h3).2.2 l h l (by simp) rfl
    rw [sortWord_last _ _ _ hnd, sortWord_cons_pass _ _ _ _ hl2]
    simp only [List.append_nil, List.length_nil, rightWord_zero, one_mul]
    rw [sortWord_last _ _ _ hAI, hA]
  rw [swapWord, h1, h2, inv_one, mul_one]

private lemma pairwise_idxOf {H : List ι} (h : H.Nodup) :
    H.Pairwise (fun a b => H.idxOf a < H.idxOf b) := by
  rw [List.pairwise_iff_getElem]
  intro i j hi hj hij
  rwa [h.idxOf_getElem, h.idxOf_getElem]

end

section

variable {B : Type*} [Group B] {s : ℕ → B} {N : ℕ}
variable {ι : Type*} [DecidableEq ι] [Fintype ι]

/-- `z'` is obtained from `z` by moving the point `l` to the left. -/
private structure MoveLeft (z z' : Config ι) (l : ι) : Prop where
  same : ∀ a, a ≠ l → z.1 a = z'.1 a
  left : horKey z'.1 l ≤ horKey z.1 l

section

variable {z z' : Config ι} {l : ι}

omit [DecidableEq ι] [Fintype ι] in
private lemma MoveLeft.horKey_same (h : MoveLeft z z' l) {a : ι} (ha : a ≠ l) : horKey z.1 a =
    horKey z'.1 a := by
  unfold horKey; rw [h.same a ha]

open Classical in
/-- The three groups of labels. -/
private noncomputable def grpA (z z' : Config ι) (l : ι) : List ι :=
  (sortBy (horKey z.1)).filter (fun a => a ≠ l ∧ horKey z'.1 a < horKey z'.1 l)

open Classical in
/-- The labels passed by `l`. -/
private noncomputable def grpI (z z' : Config ι) (l : ι) : List ι :=
  (sortBy (horKey z.1)).filter (fun a => a ≠ l ∧ horKey z.1 a < horKey z.1 l ∧ horKey z'.1 l <
    horKey z'.1 a)

open Classical in
/-- The labels on the right. -/
private noncomputable def grpE (z : Config ι) (l : ι) : List ι :=
  (sortBy (horKey z.1)).filter (fun a => a ≠ l ∧ horKey z.1 l < horKey z.1 a)

private lemma mem_grpA {a : ι} : a ∈ grpA z z' l ↔ a ≠ l ∧ horKey z'.1 a < horKey z'.1 l := by
  simp [grpA, mem_sortBy]

private lemma mem_grpI {a : ι} :
    a ∈ grpI z z' l ↔ a ≠ l ∧ horKey z.1 a < horKey z.1 l ∧ horKey z'.1 l < horKey z'.1 a := by
  simp [grpI, mem_sortBy]

private lemma mem_grpE {a : ι} : a ∈ grpE z l ↔ a ≠ l ∧ horKey z.1 l < horKey z.1 a := by
  simp [grpE, mem_sortBy]

omit [DecidableEq ι] in
private lemma pairwise_filter (p : ι → Bool) :
    ((sortBy (horKey z.1)).filter p).Pairwise (fun a b => horKey z.1 a < horKey z.1 b) :=
  (sortBy_lt (horKey_inj z.2)).sublist List.filter_sublist

private lemma MoveLeft.nodup (h : MoveLeft z z' l) :
    (grpA z z' l ++ (grpI z z' l ++ (l :: grpE z l))).Nodup := by
  have hn : ∀ p : ι → Bool, ((sortBy (horKey z.1)).filter p).Nodup := fun p =>
    (sortBy_nodup _).sublist List.filter_sublist
  rw [List.nodup_append]
  refine ⟨hn _, ?_, ?_⟩
  · rw [List.nodup_append]
    refine ⟨hn _, ?_, ?_⟩
    · rw [List.nodup_cons]
      exact ⟨fun h1 => (mem_grpE.1 h1).1 rfl, hn _⟩
    · intro a ha b hb hab
      subst hab
      have h1 := mem_grpI.1 ha
      rcases List.mem_cons.1 hb with h2 | h2
      · exact h1.1 h2
      · exact lt_asymm h1.2.1 (mem_grpE.1 h2).2
  · intro a ha b hb hab
    subst hab
    have h1 := mem_grpA.1 ha
    rcases List.mem_append.1 hb with h2 | h2
    · exact lt_asymm h1.2 (mem_grpI.1 h2).2.2
    · rcases List.mem_cons.1 h2 with h3 | h3
      · exact h1.1 h3
      · have h4 := (mem_grpE.1 h3).2
        rw [h.horKey_same h1.1] at h4
        exact lt_irrefl _ (h1.2.trans_le (h.left.trans h4.le))

private lemma mem_groups (a : ι) :
    a ∈ grpA z z' l ++ (grpI z z' l ++ (l :: grpE z l)) := by
  by_cases ha : a = l
  · simp [ha]
  · rcases lt_or_gt_of_ne ((horKey_inj z.2).ne ha) with h1 | h1
    · rcases lt_or_gt_of_ne ((horKey_inj z'.2).ne ha) with h2 | h2
      · exact List.mem_append_left _ (mem_grpA.2 ⟨ha, h2⟩)
      · exact List.mem_append_right _ (List.mem_append_left _ (mem_grpI.2 ⟨ha, h1, h2⟩))
    · exact List.mem_append_right _ (List.mem_append_right _
        (List.mem_cons_of_mem _ (mem_grpE.2 ⟨ha, h1⟩)))

omit [DecidableEq ι] in
private lemma perm_univ {L : List ι} (hn : L.Nodup) (hm : ∀ a, a ∈ L) : L.Perm Finset.univ.toList :=
    by
  rw [List.perm_ext_iff_of_nodup hn (Finset.nodup_toList _)]
  intro a
  simp [hm a]

private lemma MoveLeft.sortBy_z (h : MoveLeft z z' l) :
    sortBy (horKey z.1) = grpA z z' l ++ (grpI z z' l ++ (l :: grpE z l)) := by
  symm
  refine sorted_unique (horKey_inj z.2) (perm_univ h.nodup mem_groups) ?_
  rw [List.pairwise_append]
  refine ⟨pairwise_filter _, ?_, ?_⟩
  · rw [List.pairwise_append]
    refine ⟨pairwise_filter _, ?_, ?_⟩
    · rw [List.pairwise_cons]
      exact ⟨fun a ha => (mem_grpE.1 ha).2, pairwise_filter _⟩
    · intro a ha b hb
      have h1 := mem_grpI.1 ha
      rcases List.mem_cons.1 hb with h2 | h2
      · rw [h2]; exact h1.2.1
      · exact h1.2.1.trans (mem_grpE.1 h2).2
  · intro a ha b hb
    have h1 := mem_grpA.1 ha
    have h5 : horKey z.1 a < horKey z.1 l := by
      rw [h.horKey_same h1.1]; exact h1.2.trans_le h.left
    rcases List.mem_append.1 hb with h2 | h2
    · have h3 := mem_grpI.1 h2
      rw [h.horKey_same h1.1, h.horKey_same h3.1]
      exact h1.2.trans h3.2.2
    · rcases List.mem_cons.1 h2 with h3 | h3
      · rw [h3]; exact h5
      · exact h5.trans (mem_grpE.1 h3).2

private lemma MoveLeft.sortBy_z' (h : MoveLeft z z' l) :
    sortBy (horKey z'.1) = grpA z z' l ++ (l :: (grpI z z' l ++ grpE z l)) := by
  symm
  have hperm : (grpA z z' l ++ (grpI z z' l ++ (l :: grpE z l))).Perm
      (grpA z z' l ++ (l :: (grpI z z' l ++ grpE z l))) :=
    List.Perm.append_left _ List.perm_middle
  have hp : ∀ (L : List ι), (∀ a ∈ L, a ≠ l) → L.Pairwise (fun a b => horKey z.1 a < horKey z.1 b) →
      L.Pairwise (fun a b => horKey z'.1 a < horKey z'.1 b) := by
    intro L hL hp
    refine hp.imp_of_mem ?_
    intro a b ha hb hab
    rwa [← h.horKey_same (hL a ha), ← h.horKey_same (hL b hb)]
  refine sorted_unique (horKey_inj z'.2) (perm_univ (hperm.nodup_iff.1 h.nodup)
    (fun a => hperm.mem_iff.1 (mem_groups a))) ?_
  have hA := hp (grpA z z' l) (fun a ha => (mem_grpA.1 ha).1) (pairwise_filter _)
  have hI := hp (grpI z z' l) (fun a ha => (mem_grpI.1 ha).1) (pairwise_filter _)
  have hE := hp (grpE z l) (fun a ha => (mem_grpE.1 ha).1) (pairwise_filter _)
  have hlE : ∀ b ∈ grpE z l, horKey z'.1 l < horKey z'.1 b := by
    intro b hb
    have h1 := mem_grpE.1 hb
    rw [← h.horKey_same h1.1]
    exact h.left.trans_lt h1.2
  rw [List.pairwise_append]
  refine ⟨hA, ?_, ?_⟩
  · rw [List.pairwise_cons]
    refine ⟨?_, ?_⟩
    · intro b hb
      rcases List.mem_append.1 hb with h2 | h2
      · exact (mem_grpI.1 h2).2.2
      · exact hlE b h2
    · rw [List.pairwise_append]
      refine ⟨hI, hE, ?_⟩
      intro a ha b hb
      have h1 := mem_grpI.1 ha
      have h2 := mem_grpE.1 hb
      rw [← h.horKey_same h1.1, ← h.horKey_same h2.1]
      exact h1.2.1.trans h2.2
  · intro a ha b hb
    have h1 := mem_grpA.1 ha
    rcases List.mem_cons.1 hb with h2 | h2
    · rw [h2]; exact h1.2
    · rcases List.mem_append.1 h2 with h3 | h3
      · exact h1.2.trans (mem_grpI.1 h3).2.2
      · exact h1.2.trans (hlE b h3)

/-- `l` passes above the points of `grpI`. -/
private lemma crossing_over (hs : BraidRel N s) (hN : Fintype.card ι ≤ N) (h : MoveLeft z z' l)
    (hh : ∀ b ∈ grpI z z' l, verKey z.1 b < verKey z.1 l) :
    crossing s z z' = leftWord s (grpA z z' l).length (grpI z z' l).length := by
  set H := (grpE z l).reverse ++ ((grpI z z' l).reverse ++ (l :: (grpA z z' l).reverse)) with hH
  have hperm : H.Perm (grpA z z' l ++ (grpI z z' l ++ (l :: grpE z l))) := by
    rw [hH]
    refine (List.Perm.append (List.reverse_perm _) (List.Perm.append (List.reverse_perm _)
      (List.Perm.cons _ (List.reverse_perm _)))).trans ?_
    rw [← Multiset.coe_eq_coe]
    simp only [← Multiset.coe_add, ← Multiset.cons_coe, Multiset.add_cons]
    congr 1
    abel
  have hnd := hperm.nodup_iff.2 h.nodup
  have hmem : ∀ a, a ∈ H := fun a => hperm.mem_iff.2 (mem_groups a)
  have hinj : Function.Injective (fun a => H.idxOf a) := by
    intro a b hab
    exact (List.idxOf_inj (hmem a)).1 hab
  have hsrt : sortBy (fun a => H.idxOf a) = H :=
    (sorted_unique hinj (perm_univ hnd hmem) (pairwise_idxOf hnd)).symm
  rw [crossing, swapWord_sortBy_congr hs hN (horKey_inj z.2) (horKey_inj z'.2) (verKey_inj z.2)
    hinj, hsrt, h.sortBy_z,
    h.sortBy_z', swapWord_over _ _ _ _ h.nodup]
  have hpw := pairwise_idxOf hnd
  have hIl : ∀ b ∈ grpI z z' l, H.idxOf b < H.idxOf l := by
    intro b hb
    have h1 := (List.pairwise_append.1 (List.pairwise_append.1 hpw).2.1).2.2
    exact h1 b (List.mem_reverse.2 hb) l (by simp)
  have key : ∀ b, b ≠ l → ((verKey z.1 b < verKey z.1 l ↔ H.idxOf b < H.idxOf l) ∨
      (horKey z.1 b < horKey z.1 l ↔ horKey z'.1 b < horKey z'.1 l)) := by
    intro b hb
    rcases List.mem_append.1 (mem_groups b) with h2 | h2
    · right
      have h3 := mem_grpA.1 h2
      have : horKey z.1 b < horKey z.1 l := by rw [h.horKey_same hb]; exact h3.2.trans_le h.left
      simp [this, h3.2]
    · rcases List.mem_append.1 h2 with h3 | h3
      · left
        simp [hh b h3, hIl b h3]
      · rcases List.mem_cons.1 h3 with h4 | h4
        · exact absurd h4 hb
        · right
          have h5 := mem_grpE.1 h4
          have h6 : horKey z'.1 l < horKey z'.1 b := by
            rw [← h.horKey_same hb]; exact h.left.trans_lt h5.2
          simp [h5.2.not_gt, h6.not_gt]
  intro a b hab
  by_cases ha : a = l
  · subst ha
    rcases key b hab.symm with h1 | h1
    · left
      have e1 : verKey z.1 a < verKey z.1 b ↔ ¬ verKey z.1 b < verKey z.1 a :=
        ⟨fun h => lt_asymm h, fun h => lt_of_le_of_ne (not_lt.1 h) ((verKey_inj z.2).ne hab)⟩
      have e2 : H.idxOf a < H.idxOf b ↔ ¬ H.idxOf b < H.idxOf a :=
        ⟨fun h => lt_asymm h, fun h => lt_of_le_of_ne (not_lt.1 h) (hinj.ne hab)⟩
      rw [e1, e2, h1]
    · right
      have e1 : ∀ x : Config ι, horKey x.1 a < horKey x.1 b ↔ ¬ horKey x.1 b < horKey x.1 a :=
        fun x =>
        ⟨fun h => lt_asymm h, fun h => lt_of_le_of_ne (not_lt.1 h) ((horKey_inj x.2).ne hab)⟩
      rw [e1, e1, h1]
  · by_cases hb : b = l
    · subst hb; exact key a hab
    · right
      rw [h.horKey_same ha, h.horKey_same hb]

/-- `l` passes below the points of `grpI`, back to the right. -/
private lemma crossing_under (hs : BraidRel N s) (hN : Fintype.card ι ≤ N) (h : MoveLeft z z' l)
    (hh : ∀ b ∈ grpI z z' l, verKey z'.1 l < verKey z'.1 b) :
    crossing s z' z = rightWord s (grpA z z' l).length (grpI z z' l).length := by
  set H := (grpE z l).reverse ++ (l :: ((grpI z z' l).reverse ++ (grpA z z' l).reverse)) with hH
  have hperm : H.Perm (grpA z z' l ++ (grpI z z' l ++ (l :: grpE z l))) := by
    rw [hH]
    refine (List.Perm.append (List.reverse_perm _) (List.Perm.cons _
      (List.Perm.append (List.reverse_perm _) (List.reverse_perm _)))).trans ?_
    rw [← Multiset.coe_eq_coe]
    simp only [← Multiset.coe_add, ← Multiset.cons_coe, Multiset.add_cons]
    congr 1
    abel
  have hnd := hperm.nodup_iff.2 h.nodup
  have hmem : ∀ a, a ∈ H := fun a => hperm.mem_iff.2 (mem_groups a)
  have hinj : Function.Injective (fun a => H.idxOf a) := by
    intro a b hab
    exact (List.idxOf_inj (hmem a)).1 hab
  have hsrt : sortBy (fun a => H.idxOf a) = H :=
    (sorted_unique hinj (perm_univ hnd hmem) (pairwise_idxOf hnd)).symm
  rw [crossing, swapWord_sortBy_congr hs hN (horKey_inj z'.2) (horKey_inj z.2) (verKey_inj z'.2)
    hinj, hsrt, h.sortBy_z,
    h.sortBy_z', swapWord_under _ _ _ _ h.nodup]
  have hpw := pairwise_idxOf hnd
  have hIl : ∀ b ∈ grpI z z' l, H.idxOf l < H.idxOf b := by
    intro b hb
    have h1 := (List.pairwise_cons.1 (List.pairwise_append.1 hpw).2.1).1
    exact h1 b (List.mem_append_left _ (List.mem_reverse.2 hb))
  have key : ∀ b, b ≠ l → ((verKey z'.1 b < verKey z'.1 l ↔ H.idxOf b < H.idxOf l) ∨
      (horKey z'.1 b < horKey z'.1 l ↔ horKey z.1 b < horKey z.1 l)) := by
    intro b hb
    rcases List.mem_append.1 (mem_groups b) with h2 | h2
    · right
      have h3 := mem_grpA.1 h2
      have : horKey z.1 b < horKey z.1 l := by rw [h.horKey_same hb]; exact h3.2.trans_le h.left
      simp [this, h3.2]
    · rcases List.mem_append.1 h2 with h3 | h3
      · left
        simp [(hh b h3).not_gt, (hIl b h3).not_gt]
      · rcases List.mem_cons.1 h3 with h4 | h4
        · exact absurd h4 hb
        · right
          have h5 := mem_grpE.1 h4
          have h6 : horKey z'.1 l < horKey z'.1 b := by
            rw [← h.horKey_same hb]; exact h.left.trans_lt h5.2
          simp [h5.2.not_gt, h6.not_gt]
  intro a b hab
  by_cases ha : a = l
  · subst ha
    rcases key b hab.symm with h1 | h1
    · left
      have e1 : verKey z'.1 a < verKey z'.1 b ↔ ¬ verKey z'.1 b < verKey z'.1 a :=
        ⟨fun h => lt_asymm h, fun h => lt_of_le_of_ne (not_lt.1 h) ((verKey_inj z'.2).ne hab)⟩
      have e2 : H.idxOf a < H.idxOf b ↔ ¬ H.idxOf b < H.idxOf a :=
        ⟨fun h => lt_asymm h, fun h => lt_of_le_of_ne (not_lt.1 h) (hinj.ne hab)⟩
      rw [e1, e2, h1]
    · right
      have e1 : ∀ x : Config ι, horKey x.1 a < horKey x.1 b ↔ ¬ horKey x.1 b < horKey x.1 a :=
        fun x =>
        ⟨fun h => lt_asymm h, fun h => lt_of_le_of_ne (not_lt.1 h) ((horKey_inj x.2).ne hab)⟩
      rw [e1, e1, h1]
  · by_cases hb : b = l
    · subst hb; exact key a hab
    · right
      rw [h.horKey_same ha, h.horKey_same hb]

end

end

section

open Set

/-- Labels inside a disc, given by their radii, and labels outside. -/
private structure RadialData (n : ℕ) where
  /-- the inner labels -/
  Inside : Fin n → Prop
  ρ : Fin n → ℝ
  o : Fin n → ℂ
  r' : ℝ
  r'_le : r' ≤ 1
  ρ_pos : ∀ l, Inside l → 0 < ρ l
  ρ_lt : ∀ l, Inside l → ρ l < r'
  ρ_inj : ∀ l l', Inside l → Inside l' → ρ l = ρ l' → l = l'
  o_out : ∀ l, ¬ Inside l → r' ≤ ‖o l‖
  o_im : ∀ l l', ¬ Inside l → ¬ Inside l' → (o l).im = (o l').im → l = l'

namespace RadialData

variable {n : ℕ} (R : RadialData n)

/-- The sign of the real part. -/
private noncomputable def side (z : ℂ) : ℝ := if 0 ≤ z.re then 1 else -1

open Classical in
/-- Inner labels at the angles `α`, outer labels moved away horizontally by `s`. -/
private noncomputable def pos (s : ℝ) (α : Fin n → ℝ) (l : Fin n) : ℂ :=
  if R.Inside l then (R.ρ l : ℂ) * Complex.exp ((α l : ℂ) * Complex.I)
  else R.o l + ((max s 0 * side (R.o l) : ℝ) : ℂ)

variable {R}

private lemma pos_in {l : Fin n} (hl : R.Inside l) (s : ℝ) (α : Fin n → ℝ) :
    R.pos s α l = (R.ρ l : ℂ) * Complex.exp ((α l : ℂ) * Complex.I) := by
  simp [pos, hl]

private lemma pos_out {l : Fin n} (hl : ¬ R.Inside l) (s : ℝ) (α : Fin n → ℝ) :
    R.pos s α l = R.o l + ((max s 0 * side (R.o l) : ℝ) : ℂ) := by
  simp [pos, hl]

private lemma norm_pos_in {l : Fin n} (hl : R.Inside l) (s : ℝ) (α : Fin n → ℝ) : ‖R.pos s α l‖ =
    R.ρ l := by
  rw [pos_in hl, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
    Real.norm_of_nonneg (R.ρ_pos l hl).le]

private lemma pos_out_re {l : Fin n} (hl : ¬ R.Inside l) (s : ℝ) (α : Fin n → ℝ) :
    (R.pos s α l).re = (R.o l).re + max s 0 * side (R.o l) := by
  rw [pos_out hl, Complex.add_re, Complex.ofReal_re]

private lemma pos_out_im {l : Fin n} (hl : ¬ R.Inside l) (s : ℝ) (α : Fin n → ℝ) :
    (R.pos s α l).im = (R.o l).im := by
  rw [pos_out hl, Complex.add_im, Complex.ofReal_im, add_zero]

private lemma norm_pos_out {l : Fin n} (hl : ¬ R.Inside l) (s : ℝ) (α : Fin n → ℝ) :
    R.r' ≤ ‖R.pos s α l‖ := by
  refine (R.o_out l hl).trans ?_
  have h0 : (0 : ℝ) ≤ max s 0 := le_max_right _ _
  have h1 : ‖R.o l‖ ^ 2 ≤ ‖R.pos s α l‖ ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply,
      Complex.normSq_apply, pos_out_re hl, pos_out_im hl]
    unfold side
    split_ifs with h
    · nlinarith
    · rw [not_le] at h
      nlinarith
  exact abs_le_of_sq_le_sq' h1 (norm_nonneg _) |>.2

private lemma pos_inj (s : ℝ) (α : Fin n → ℝ) : Function.Injective (R.pos s α) := by
  intro l l' h
  by_cases hl : R.Inside l
  · by_cases hl' : R.Inside l'
    · apply R.ρ_inj l l' hl hl'
      rw [← norm_pos_in hl s α, ← norm_pos_in hl' s α, h]
    · exfalso
      have h1 := norm_pos_out hl' s α
      rw [← h, norm_pos_in hl] at h1
      exact absurd (R.ρ_lt l hl) (not_lt.2 h1)
  · by_cases hl' : R.Inside l'
    · exfalso
      have h1 := norm_pos_out hl s α
      rw [h, norm_pos_in hl'] at h1
      exact absurd (R.ρ_lt l' hl') (not_lt.2 h1)
    · apply R.o_im l l' hl hl'
      rw [← pos_out_im hl s α, ← pos_out_im hl' s α, h]

variable (R)

/-- The family of configurations. -/
private noncomputable def P (x : ℝ × (Fin n → ℝ)) : Config (Fin n) :=
    ⟨R.pos x.1 x.2, pos_inj x.1 x.2⟩

private lemma P_cont : Continuous R.P := by
  refine Continuous.subtype_mk (continuous_pi (fun l => ?_)) _
  by_cases hl : R.Inside l
  · simp only [pos_in hl]
    fun_prop
  · simp only [pos_out hl]
    fun_prop

private lemma P_periodic (s : ℝ) (α : Fin n → ℝ) (j : Fin n → ℤ) :
    R.P (s, fun l => α l + 2 * Real.pi * j l) = R.P (s, α) := by
  apply Subtype.ext
  funext l
  change R.pos s _ l = R.pos s α l
  by_cases hl : R.Inside l
  · rw [pos_in hl, pos_in hl]
    congr 1
    push_cast
    rw [add_mul, Complex.exp_add, show 2 * (Real.pi : ℂ) * (j l : ℂ) * Complex.I =
      (j l : ℂ) * (2 * Real.pi * Complex.I) by ring, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  · rw [pos_out hl, pos_out hl]

/-- One inner label at angle `β`, the others at angle `0`, the outer ones moved away. -/
private noncomputable def oneMoved (l : Fin n) (β : ℝ) : Config (Fin n) :=
    R.P (1, β • Pi.single l 1)

variable {R}

private lemma oneMoved_self {l : Fin n} (hl : R.Inside l) (β : ℝ) :
    ((R.oneMoved l β).1 l) = (R.ρ l : ℂ) * Complex.exp ((β : ℂ) * Complex.I) := by
  change R.pos 1 _ l = _
  rw [pos_in hl]; simp

private lemma oneMoved_self_re {l : Fin n} (hl : R.Inside l) (β : ℝ) :
    ((R.oneMoved l β).1 l).re = R.ρ l * Real.cos β := by
  rw [oneMoved_self hl, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]

private lemma oneMoved_self_im {l : Fin n} (hl : R.Inside l) (β : ℝ) :
    ((R.oneMoved l β).1 l).im = R.ρ l * Real.sin β := by
  rw [oneMoved_self hl, Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im]

private lemma oneMoved_ne {l a : Fin n} (ha : a ≠ l) (β β' : ℝ) : (R.oneMoved l β).1 a =
    (R.oneMoved l β').1 a := by
  change R.pos 1 _ a = R.pos 1 _ a
  by_cases h : R.Inside a
  · rw [pos_in h, pos_in h]; simp [ha]
  · rw [pos_out h, pos_out h]

private lemma oneMoved_in {l a : Fin n} (ha : a ≠ l) (h : R.Inside a) (β : ℝ) :
    (R.oneMoved l β).1 a = (R.ρ a : ℂ) := by
  change R.pos 1 _ a = _
  rw [pos_in h]; simp [ha]

/-- Position of a label relative to `l`. -/
private inductive Rel (R : RadialData n) (l a : Fin n) : Prop
  | left (h : ¬ R.Inside a) (h' : (R.o a).re < 0) (h2 : ∀ β, ((R.oneMoved l β).1 a).re ≤ -1)
  | right (h : ∀ β, R.ρ l < ((R.oneMoved l β).1 a).re) (h' : (¬ R.Inside a ∧ 0 ≤ (R.o a).re) ∨
      (R.Inside a ∧ R.ρ l < R.ρ a))
  | inner (h : R.Inside a) (h' : R.ρ a < R.ρ l)

private lemma rel {l : Fin n} (hl : R.Inside l) {a : Fin n} (ha : a ≠ l) : Rel R l a := by
  by_cases h : R.Inside a
  · rcases lt_trichotomy (R.ρ a) (R.ρ l) with h1 | h1 | h1
    · exact Rel.inner h h1
    · exact absurd (R.ρ_inj a l h hl h1) ha
    · exact Rel.right (fun β => by rw [oneMoved_in ha h]; simpa using h1) (Or.inr ⟨h, h1⟩)
  · have h2 : ∀ β, ((R.oneMoved l β).1 a).re = (R.o a).re + side (R.o a) := by
      intro β
      change (R.pos 1 _ a).re = _
      rw [pos_out_re h]; simp
    have h3 := R.ρ_lt l hl
    have h4 := R.r'_le
    by_cases h5 : 0 ≤ (R.o a).re
    · refine Rel.right (fun β => ?_) (Or.inl ⟨h, h5⟩)
      rw [h2, side, ite_eq_left h5]; linarith
    · rw [not_le] at h5
      refine Rel.left h h5 (fun β => ?_)
      rw [h2, side, ite_eq_right (not_le.2 h5)]; linarith

private lemma re_bounds {l : Fin n} (hl : R.Inside l) (β : ℝ) :
    -1 < ((R.oneMoved l β).1 l).re ∧ ((R.oneMoved l β).1 l).re ≤ R.ρ l := by
  rw [oneMoved_self_re hl]
  have h1 := R.ρ_pos l hl
  have h2 := R.ρ_lt l hl
  have h3 := R.r'_le
  have h4 := Real.neg_one_le_cos β
  have h5 := Real.cos_le_one β
  constructor <;> nlinarith

/-- A set of angles on which the braid is given by a single transition. -/
private def GoodAngles (R : RadialData n) (l : Fin n) (J : Set ℝ) : Prop :=
  ∀ a, a ≠ l → (∀ β ∈ J, verKey (R.oneMoved l β).1 a < verKey (R.oneMoved l β).1 l) ∨
    (∀ β ∈ J, verKey (R.oneMoved l β).1 l < verKey (R.oneMoved l β).1 a) ∨
    (∀ β ∈ J, horKey (R.oneMoved l β).1 a < horKey (R.oneMoved l β).1 l) ∨
    (∀ β ∈ J, horKey (R.oneMoved l β).1 l < horKey (R.oneMoved l β).1 a)

private lemma GoodAngles.good {l : Fin n} {J : Set ℝ} (h : GoodAngles R l J) :
    Good (R.oneMoved l '' J) := by
  intro a b hab
  have hc : ∀ a, a ≠ l → ∀ β β', horKey (R.oneMoved l β).1 a = horKey (R.oneMoved l β').1 a := by
    intro a ha β β'
    unfold horKey; rw [oneMoved_ne ha β β']
  by_cases ha : a = l
  · subst ha
    rcases h b hab.symm with h1 | h1 | h1 | h1
    · left
      rintro _ ⟨β, hβ, rfl⟩ _ ⟨β', hβ', rfl⟩
      simp [(h1 β hβ).not_gt, (h1 β' hβ').not_gt]
    · left
      rintro _ ⟨β, hβ, rfl⟩ _ ⟨β', hβ', rfl⟩
      simp [h1 β hβ, h1 β' hβ']
    · right
      rintro _ ⟨β, hβ, rfl⟩ _ ⟨β', hβ', rfl⟩
      simp [(h1 β hβ).not_gt, (h1 β' hβ').not_gt]
    · right
      rintro _ ⟨β, hβ, rfl⟩ _ ⟨β', hβ', rfl⟩
      simp [h1 β hβ, h1 β' hβ']
  · by_cases hb : b = l
    · subst hb
      rcases h a hab with h1 | h1 | h1 | h1
      · left
        rintro _ ⟨β, hβ, rfl⟩ _ ⟨β', hβ', rfl⟩
        simp [h1 β hβ, h1 β' hβ']
      · left
        rintro _ ⟨β, hβ, rfl⟩ _ ⟨β', hβ', rfl⟩
        simp [(h1 β hβ).not_gt, (h1 β' hβ').not_gt]
      · right
        rintro _ ⟨β, hβ, rfl⟩ _ ⟨β', hβ', rfl⟩
        simp [h1 β hβ, h1 β' hβ']
      · right
        rintro _ ⟨β, hβ, rfl⟩ _ ⟨β', hβ', rfl⟩
        simp [(h1 β hβ).not_gt, (h1 β' hβ').not_gt]
    · right
      rintro _ ⟨β, hβ, rfl⟩ _ ⟨β', hβ', rfl⟩
      rw [hc a ha β β', hc b hb β β']

end RadialData

end

section

open Set

namespace RadialData

variable {n K : ℕ} {θ C : ℝ} {R : RadialData n} (Q : BraidQuasi n K θ C)

/-- Holonomy when the label `l` turns from the angle `β` to the angle `β'`. -/
private noncomputable def turn (R : RadialData n) (l : Fin n) (β β' : ℝ) : Q.𝒢 :=
  segWord Q R.P (1, β • Pi.single l 1) (1, β' • Pi.single l 1)

private lemma turn_trans (l : Fin n) (β β' β'' : ℝ) :
    turn Q R l β β' * turn Q R l β' β'' = turn Q R l β β'' :=
  segWord_trans Q convex_univ R.P_cont.continuousOn (mem_univ _) (mem_univ _) (mem_univ _)

private lemma turn_good {l : Fin n} {β β' : ℝ} (hββ : β ≤ β') (h : GoodAngles R l (Icc β β')) :
    turn Q R l β β' = crossing Q.s (R.oneMoved l β) (R.oneMoved l β') := by
  have h1 : ∀ t : ℝ, R.P ((1, β • Pi.single l 1) + t • ((1, β' • Pi.single l 1) -
      (1, β • Pi.single l 1))) = R.oneMoved l (β + t * (β' - β)) := by
    intro t
    unfold oneMoved
    congr 1
    refine Prod.ext ?_ ?_
    · simp
    · funext a
      simp only [Prod.snd_add, Prod.smul_snd, Prod.snd_sub, Pi.add_apply, Pi.smul_apply,
        Pi.sub_apply, smul_eq_mul]
      ring
  rw [turn, segWord]
  simp only [h1]
  have h2 := holonomy_of_mulOn (c := crossing Q.s) (p := fun t => R.oneMoved l (β + t * (β' - β)))
    (h.good.mulOn Q.braid (by simp)) (fun t ht => ⟨_, ⟨?_, ?_⟩, rfl⟩)
  · rw [pathWord, h2]; simp
  · nlinarith [ht.1, mul_nonneg ht.1 (sub_nonneg.2 hββ)]
  · nlinarith [ht.2, mul_le_mul_of_nonneg_right ht.2 (sub_nonneg.2 hββ)]

private lemma crossing_eq_one {B : Type*} [Group B] {s : ℕ → B} {z z' : Config (Fin n)}
    (h : ∀ a b, horKey z.1 a < horKey z.1 b → horKey z'.1 a < horKey z'.1 b) : crossing s z z' =
      1 := by
  have h1 : sortBy (horKey z.1) = sortBy (horKey z'.1) := by
    refine sorted_unique (horKey_inj z'.2) (sortBy_perm _) ?_
    exact (sortBy_lt (horKey_inj z.2)).imp (fun {a b} hab => h a b hab)
  rw [crossing, h1, swapWord_self]

private lemma oneMoved_order {l : Fin n} {β β' : ℝ} (h : ∀ a, a ≠ l →
    (horKey (R.oneMoved l β).1 a < horKey (R.oneMoved l β).1 l ∧ horKey (R.oneMoved l β').1 a <
      horKey (R.oneMoved l β').1 l) ∨
    (horKey (R.oneMoved l β).1 l < horKey (R.oneMoved l β).1 a ∧ horKey (R.oneMoved l β').1 l <
      horKey (R.oneMoved l β').1 a)) (a b : Fin n)
    (hab : horKey (R.oneMoved l β).1 a < horKey (R.oneMoved l β).1 b) :
      horKey (R.oneMoved l β').1 a < horKey (R.oneMoved l β').1 b := by
  have hc : ∀ a, a ≠ l → horKey (R.oneMoved l β).1 a = horKey (R.oneMoved l β').1 a := by
    intro a ha
    unfold horKey; rw [oneMoved_ne ha β β']
  by_cases ha : a = l
  · subst ha
    have hb : b ≠ a := by rintro rfl; exact lt_irrefl _ hab
    rcases h b hb with h1 | h1
    · exact absurd hab (lt_asymm h1.1)
    · exact h1.2
  · by_cases hb : b = l
    · subst hb
      rcases h a ha with h1 | h1
      · exact h1.2
      · exact absurd hab (lt_asymm h1.1)
    · rwa [← hc a ha, ← hc b hb]

private lemma length_filter_sortBy {α : Type*} [LinearOrder α] (f : Fin n → α) (p : Fin n → Prop)
    [DecidablePred p] : ((sortBy f).filter (fun a => decide (p a))).length =
      (Finset.univ.filter p).card := by
  have h1 : ((sortBy f).filter (fun a => decide (p a))).toFinset = Finset.univ.filter p := by
    ext a
    simp [mem_sortBy]
  rw [← h1, List.toFinset_card_of_nodup ((sortBy_nodup _).sublist List.filter_sublist)]

open Classical in
/-- The number of outer labels on the left. -/
private noncomputable def leftCount (R : RadialData n) : ℕ :=
    (Finset.univ.filter (fun a => ¬ R.Inside a ∧ (R.o a).re < 0)).card

open Classical in
/-- The number of inner labels closer to the centre than `l`. -/
private noncomputable def rankOf (R : RadialData n) (l : Fin n) : ℕ :=
  (Finset.univ.filter (fun a => R.Inside a ∧ R.ρ a < R.ρ l)).card

private lemma horKey_of_re {z : Fin n → ℂ} {a b : Fin n} (h : (z a).re < (z b).re) : horKey z a <
    horKey z b :=
  horKey_lt.2 (Or.inl h)

private lemma horKey_left {l a : Fin n} (hl : R.Inside l) (h2 : ∀ β, ((R.oneMoved l β).1 a).re ≤ -1)
    (β : ℝ) :
    horKey (R.oneMoved l β).1 a < horKey (R.oneMoved l β).1 l :=
  horKey_of_re ((h2 β).trans_lt (re_bounds hl β).1)

private lemma horKey_right {l a : Fin n} (hl : R.Inside l)
    (h : ∀ β, R.ρ l < ((R.oneMoved l β).1 a).re) (β : ℝ) :
    horKey (R.oneMoved l β).1 l < horKey (R.oneMoved l β).1 a :=
  horKey_of_re ((re_bounds hl β).2.trans_lt (h β))

private lemma horKey_inner_left {l a : Fin n} (hl : R.Inside l) (ha : a ≠ l) (h : R.Inside a)
    {β : ℝ}
    (hβ : Real.cos β < 0) : horKey (R.oneMoved l β).1 l < horKey (R.oneMoved l β).1 a := by
  apply horKey_of_re
  rw [oneMoved_self_re hl, oneMoved_in ha h, Complex.ofReal_re]
  have h1 := R.ρ_pos l hl
  have h2 := R.ρ_pos a h
  nlinarith

private lemma horKey_inner_right {l a : Fin n} (hl : R.Inside l) (ha : a ≠ l) (h : R.Inside a)
    {β : ℝ}
    (hβ : R.ρ a < R.ρ l * Real.cos β) : horKey (R.oneMoved l β).1 a < horKey (R.oneMoved l β).1 l :=
      by
  apply horKey_of_re
  rwa [oneMoved_self_re hl, oneMoved_in ha h, Complex.ofReal_re]

private lemma exists_eps (l : Fin n) : ∃ ε : ℝ, 0 < ε ∧ ε < Real.pi / 2 ∧
    ∀ a, R.Inside a → R.ρ a < R.ρ l → R.ρ a < R.ρ l * Real.cos ε := by
  classical
  have h1 : ∀ᶠ ε in nhds (0 : ℝ), ∀ a, R.Inside a → R.ρ a < R.ρ l → R.ρ a < R.ρ l * Real.cos ε := by
    rw [Filter.eventually_all]
    intro a
    by_cases h2 : R.Inside a ∧ R.ρ a < R.ρ l
    · have hc : Continuous (fun ε : ℝ => R.ρ l * Real.cos ε) := by fun_prop
      have h3 := (isOpen_lt continuous_const hc).mem_nhds
        (show R.ρ a < R.ρ l * Real.cos 0 by simpa using h2.2)
      filter_upwards [h3] with ε hε _ _
      exact hε
    · exact Filter.Eventually.of_forall (fun ε h3 h4 => absurd ⟨h3, h4⟩ h2)
  obtain ⟨δ, hδ, h2⟩ := Metric.eventually_nhds_iff.1 h1
  have hpi := Real.pi_pos
  refine ⟨min (δ / 2) (Real.pi / 4), by positivity, ?_, h2 ?_⟩
  · exact lt_of_le_of_lt (min_le_right _ _) (by linarith)
  · rw [Real.dist_eq, sub_zero, abs_of_pos (by positivity)]
    exact lt_of_le_of_lt (min_le_left _ _) (by linarith)

private lemma cos_neg' {ε β : ℝ} (hε2 : ε < Real.pi / 2)
    (hβ : β ∈ Icc (Real.pi - ε) (Real.pi + ε)) : Real.cos β < 0 :=
  Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [hβ.1]) (by linarith [hβ.2])

private lemma cos_ge {ε β : ℝ} (hε2 : ε < Real.pi / 2)
    (hβ : β ∈ Icc (2 * Real.pi - ε) (2 * Real.pi)) : Real.cos ε ≤ Real.cos β := by
  have hpi := Real.pi_pos
  rw [← Real.cos_two_pi_sub β]
  exact Real.cos_le_cos_of_nonneg_of_le_pi (by linarith [hβ.2]) (by linarith) (by linarith [hβ.1])

private lemma goodA1 {l : Fin n} (hl : R.Inside l) {ε : ℝ} (hε : 0 < ε) :
    GoodAngles R l (Icc 0 (Real.pi - ε)) := by
  intro a ha
  rcases rel hl ha with ⟨h, h', h2⟩ | ⟨h, h'⟩ | ⟨h, h'⟩
  · exact Or.inr (Or.inr (Or.inl (fun β _ => horKey_left hl h2 β)))
  · exact Or.inr (Or.inr (Or.inr (fun β _ => horKey_right hl h β)))
  · left
    intro β hβ
    rw [verKey_lt, oneMoved_in ha h, oneMoved_self_im hl, oneMoved_self_re hl, Complex.ofReal_im,
      Complex.ofReal_re]
    rcases hβ.1.eq_or_lt with h4 | h4
    · right; rw [← h4]; simpa using h'
    · left
      exact mul_pos (R.ρ_pos l hl) (Real.sin_pos_of_pos_of_lt_pi h4 (by linarith [hβ.2]))

private lemma goodA2 {l : Fin n} (hl : R.Inside l) {ε : ℝ} (hε2 : ε < Real.pi / 2) :
    GoodAngles R l (Icc (Real.pi - ε) (Real.pi + ε)) := by
  intro a ha
  rcases rel hl ha with ⟨h, h', h2⟩ | ⟨h, h'⟩ | ⟨h, h'⟩
  · exact Or.inr (Or.inr (Or.inl (fun β _ => horKey_left hl h2 β)))
  · exact Or.inr (Or.inr (Or.inr (fun β _ => horKey_right hl h β)))
  · exact Or.inr (Or.inr (Or.inr (fun β hβ => horKey_inner_left hl ha h (cos_neg' hε2 hβ))))

private lemma sin_neg' {ε β : ℝ} (hε : 0 < ε) (hβ : β ∈ Icc (Real.pi + ε) (2 * Real.pi - ε)) :
    Real.sin β < 0 := by
  rw [← Real.sin_sub_two_pi]
  exact Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [hβ.2]) (by linarith [hβ.1])

private lemma goodA3 {l : Fin n} (hl : R.Inside l) {ε : ℝ} (hε : 0 < ε) :
    GoodAngles R l (Icc (Real.pi + ε) (2 * Real.pi - ε)) := by
  intro a ha
  rcases rel hl ha with ⟨h, h', h2⟩ | ⟨h, h'⟩ | ⟨h, h'⟩
  · exact Or.inr (Or.inr (Or.inl (fun β _ => horKey_left hl h2 β)))
  · exact Or.inr (Or.inr (Or.inr (fun β _ => horKey_right hl h β)))
  · right; left
    intro β hβ
    rw [verKey_lt, oneMoved_in ha h, oneMoved_self_im hl, Complex.ofReal_im]
    left
    have := sin_neg' hε hβ
    have := R.ρ_pos l hl
    nlinarith

private lemma goodA4 {l : Fin n} (hl : R.Inside l) {ε : ℝ} (hε2 : ε < Real.pi / 2)
    (hε3 : ∀ a, R.Inside a → R.ρ a < R.ρ l → R.ρ a < R.ρ l * Real.cos ε) :
    GoodAngles R l (Icc (2 * Real.pi - ε) (2 * Real.pi)) := by
  intro a ha
  rcases rel hl ha with ⟨h, h', h2⟩ | ⟨h, h'⟩ | ⟨h, h'⟩
  · exact Or.inr (Or.inr (Or.inl (fun β _ => horKey_left hl h2 β)))
  · exact Or.inr (Or.inr (Or.inr (fun β _ => horKey_right hl h β)))
  · right; right; left
    intro β hβ
    refine horKey_inner_right hl ha h ((hε3 a h h').trans_le ?_)
    exact mul_le_mul_of_nonneg_left (cos_ge hε2 hβ) (R.ρ_pos l hl).le

private lemma turn2 {l : Fin n} (hl : R.Inside l) {ε : ℝ} (hε : 0 < ε) (hε2 : ε < Real.pi / 2) :
    turn Q R l (Real.pi - ε) (Real.pi + ε) = 1 := by
  rw [turn_good Q (by linarith) (goodA2 hl hε2)]
  refine crossing_eq_one (oneMoved_order (fun a ha => ?_))
  rcases rel hl ha with ⟨h, h', h2⟩ | ⟨h, h'⟩ | ⟨h, h'⟩
  · exact Or.inl ⟨horKey_left hl h2 _, horKey_left hl h2 _⟩
  · exact Or.inr ⟨horKey_right hl h _, horKey_right hl h _⟩
  · exact Or.inr ⟨horKey_inner_left hl ha h (cos_neg' hε2 ⟨le_rfl, by linarith⟩),
      horKey_inner_left hl ha h (cos_neg' hε2 ⟨by linarith, le_rfl⟩)⟩

private lemma turn4 {l : Fin n} (hl : R.Inside l) {ε : ℝ} (hε : 0 < ε) (hε2 : ε < Real.pi / 2)
    (hε3 : ∀ a, R.Inside a → R.ρ a < R.ρ l → R.ρ a < R.ρ l * Real.cos ε) :
    turn Q R l (2 * Real.pi - ε) (2 * Real.pi) = 1 := by
  rw [turn_good Q (by linarith) (goodA4 hl hε2 hε3)]
  refine crossing_eq_one (oneMoved_order (fun a ha => ?_))
  rcases rel hl ha with ⟨h, h', h2⟩ | ⟨h, h'⟩ | ⟨h, h'⟩
  · exact Or.inl ⟨horKey_left hl h2 _, horKey_left hl h2 _⟩
  · exact Or.inr ⟨horKey_right hl h _, horKey_right hl h _⟩
  · refine Or.inl ⟨horKey_inner_right hl ha h ((hε3 a h h').trans_le ?_),
      horKey_inner_right hl ha h ((hε3 a h h').trans_le ?_)⟩
    · exact mul_le_mul_of_nonneg_left (cos_ge hε2 ⟨le_rfl, by linarith⟩) (R.ρ_pos l hl).le
    · exact mul_le_mul_of_nonneg_left (cos_ge hε2 ⟨by linarith, le_rfl⟩) (R.ρ_pos l hl).le

private lemma groups {l : Fin n} (hl : R.Inside l) {β β' : ℝ}
    (h1 : ∀ a, R.Inside a → R.ρ a < R.ρ l → R.ρ a < R.ρ l * Real.cos β) (h2 : Real.cos β' < 0) :
    (grpA (R.oneMoved l β) (R.oneMoved l β') l).length = leftCount R ∧
      (grpI (R.oneMoved l β) (R.oneMoved l β') l).length = rankOf R l ∧
      (∀ a ∈ grpI (R.oneMoved l β) (R.oneMoved l β') l, a ≠ l ∧ R.Inside a ∧ R.ρ a < R.ρ l) := by
  classical
  have mA : ∀ a, (a ≠ l ∧ horKey (R.oneMoved l β').1 a < horKey (R.oneMoved l β').1 l) ↔
      (¬ R.Inside a ∧ (R.o a).re < 0) := by
    intro a
    constructor
    · rintro ⟨ha, h3⟩
      rcases rel hl ha with ⟨h, h', _⟩ | ⟨h, _⟩ | ⟨h, _⟩
      · exact ⟨h, h'⟩
      · exact absurd h3 (lt_asymm (horKey_right hl h _))
      · exact absurd h3 (lt_asymm (horKey_inner_left hl ha h h2))
    · rintro ⟨h3, h4⟩
      have ha : a ≠ l := by rintro rfl; exact h3 hl
      refine ⟨ha, ?_⟩
      rcases rel hl ha with ⟨_, _, h5⟩ | ⟨_, h5⟩ | ⟨h5, _⟩
      · exact horKey_left hl h5 _
      · rcases h5 with h5 | h5
        · exact absurd h5.2 (not_le.2 h4)
        · exact absurd h5.1 h3
      · exact absurd h5 h3
  have mI : ∀ a, (a ≠ l ∧ horKey (R.oneMoved l β).1 a < horKey (R.oneMoved l β).1 l ∧
      horKey (R.oneMoved l β').1 l < horKey (R.oneMoved l β').1 a) ↔ (R.Inside a ∧ R.ρ a < R.ρ l) :=
        by
    intro a
    constructor
    · rintro ⟨ha, h3, h4⟩
      rcases rel hl ha with ⟨_, _, h5⟩ | ⟨h5, _⟩ | ⟨h5, h6⟩
      · exact absurd h4 (lt_asymm (horKey_left hl h5 _))
      · exact absurd h3 (lt_asymm (horKey_right hl h5 _))
      · exact ⟨h5, h6⟩
    · rintro ⟨h3, h4⟩
      have ha : a ≠ l := by rintro rfl; exact lt_irrefl _ h4
      exact ⟨ha, horKey_inner_right hl ha h3 (h1 a h3 h4), horKey_inner_left hl ha h3 h2⟩
  refine ⟨?_, ?_, ?_⟩
  · rw [grpA, length_filter_sortBy, leftCount]
    congr 1
    exact Finset.filter_congr (fun a _ => mA a)
  · rw [grpI, length_filter_sortBy, rankOf]
    congr 1
    exact Finset.filter_congr (fun a _ => mI a)
  · intro a ha
    have h3 := mem_grpI.1 ha
    exact ⟨h3.1, (mI a).1 h3⟩

private lemma moveLeft {l : Fin n} (hl : R.Inside l) {β β' : ℝ} (h : Real.cos β' < Real.cos β) :
    MoveLeft (R.oneMoved l β) (R.oneMoved l β') l := by
  refine ⟨fun a ha => oneMoved_ne ha β β', le_of_lt ?_⟩
  have h1 : ((R.oneMoved l β').1 l).re < ((R.oneMoved l β).1 l).re := by
    rw [oneMoved_self_re hl, oneMoved_self_re hl]
    exact mul_lt_mul_of_pos_left h (R.ρ_pos l hl)
  unfold horKey
  exact Prod.Lex.toLex_lt_toLex.2 (Or.inl h1)

private lemma turn1 {l : Fin n} (hl : R.Inside l) {ε : ℝ} (hε : 0 < ε) (hε2 : ε < Real.pi / 2) :
    turn Q R l 0 (Real.pi - ε) = leftWord Q.s (leftCount R) (rankOf R l) := by
  have hpi := Real.pi_pos
  have c1 : Real.cos (Real.pi - ε) < 0 := cos_neg' hε2 ⟨le_rfl, by linarith⟩
  have hN : Fintype.card (Fin n) ≤ n := by simp
  rw [turn_good Q (by linarith) (goodA1 hl hε)]
  obtain ⟨e1, e2, e3⟩ := groups hl (β := 0) (β' := Real.pi - ε) (fun a _ h => by simpa using h) c1
  have hlt : Real.cos (Real.pi - ε) < Real.cos 0 := by rw [Real.cos_zero]; linarith
  have hm : MoveLeft (R.oneMoved l 0) (R.oneMoved l (Real.pi - ε)) l := moveLeft hl hlt
  have hh : ∀ b ∈ grpI (R.oneMoved l 0) (R.oneMoved l (Real.pi - ε)) l,
      verKey (R.oneMoved l 0).1 b < verKey (R.oneMoved l 0).1 l := by
    intro b hb
    obtain ⟨h1, h2, h3⟩ := e3 b hb
    rw [verKey_lt, oneMoved_in h1 h2, oneMoved_self_im hl, oneMoved_self_re hl, Complex.ofReal_im,
      Complex.ofReal_re]
    right; simpa using h3
  have key := crossing_over Q.braid hN hm hh
  rw [e1, e2] at key
  exact key

private lemma turn3 {l : Fin n} (hl : R.Inside l) {ε : ℝ} (hε : 0 < ε) (hε2 : ε < Real.pi / 2)
    (hε3 : ∀ a, R.Inside a → R.ρ a < R.ρ l → R.ρ a < R.ρ l * Real.cos ε) :
    turn Q R l (Real.pi + ε) (2 * Real.pi - ε) = rightWord Q.s (leftCount R) (rankOf R l) := by
  have hpi := Real.pi_pos
  have c2 : Real.cos (Real.pi + ε) < 0 := cos_neg' hε2 ⟨by linarith, le_rfl⟩
  have c3 : 0 < Real.cos ε := Real.cos_pos_of_mem_Ioo ⟨by linarith, hε2⟩
  have c4 : Real.cos (2 * Real.pi - ε) = Real.cos ε := Real.cos_two_pi_sub ε
  have hN : Fintype.card (Fin n) ≤ n := by simp
  rw [turn_good Q (by linarith) (goodA3 hl hε)]
  obtain ⟨e1, e2, e3⟩ := groups hl (β := 2 * Real.pi - ε) (β' := Real.pi + ε)
    (fun a h h' => by rw [c4]; exact hε3 a h h') c2
  have hlt : Real.cos (Real.pi + ε) < Real.cos (2 * Real.pi - ε) := by rw [c4]; linarith
  have hm : MoveLeft (R.oneMoved l (2 * Real.pi - ε)) (R.oneMoved l (Real.pi + ε)) l :=
    moveLeft hl hlt
  have hh : ∀ b ∈ grpI (R.oneMoved l (2 * Real.pi - ε)) (R.oneMoved l (Real.pi + ε)) l,
      verKey (R.oneMoved l (Real.pi + ε)).1 l < verKey (R.oneMoved l (Real.pi + ε)).1 b := by
    intro b hb
    obtain ⟨h1, h2, h3⟩ := e3 b hb
    rw [verKey_lt, oneMoved_in h1 h2, oneMoved_self_im hl, Complex.ofReal_im]
    left
    have h4 : Real.sin (Real.pi + ε) < 0 := sin_neg' hε ⟨le_rfl, by linarith⟩
    have h5 := R.ρ_pos l hl
    nlinarith
  have key := crossing_under Q.braid hN hm hh
  rw [e1, e2] at key
  exact key

/-- A full turn of an inner label is a Jucys-Murphy element. -/
private theorem turn_full {l : Fin n} (hl : R.Inside l) :
    turn Q R l 0 (2 * Real.pi) = loopWord Q.s (leftCount R) (rankOf R l) := by
  obtain ⟨ε, hε, hε2, hε3⟩ := exists_eps (R := R) l
  rw [← turn_trans Q l 0 (Real.pi - ε) (2 * Real.pi),
    ← turn_trans Q l (Real.pi - ε) (Real.pi + ε) (2 * Real.pi),
    ← turn_trans Q l (Real.pi + ε) (2 * Real.pi - ε) (2 * Real.pi), turn1 Q hl hε hε2,
    turn2 Q hl hε hε2, turn3 Q hl hε hε2 hε3, turn4 Q hl hε hε2 hε3, one_mul, mul_one,
      ← loopWord_eq]

end RadialData

end

/-! ### Rotations and twists -/

section

open Set

variable {n K : ℕ} {θ C : ℝ} (Q : BraidQuasi n K θ C)

/-- Holonomy along the image of a path only depends on the end points. -/
private lemma pathWord_path {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] {P : E → Config (Fin n)} (hP' : Continuous P)
    {x : ℝ → E} (hx : ContinuousOn x (Icc 0 1)) :
    pathWord Q (fun t => P (x t)) = segWord Q P (x 0) (x 1) := by
  have hcont : ContinuousOn (fun p : ℝ × ℝ =>
      P ((1 - p.2) • x p.1 + p.2 • (x 0 + p.1 • (x 1 - x 0)))) (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) :=
        by
    refine hP'.comp_continuousOn ?_
    have h1 : ContinuousOn (fun p : ℝ × ℝ => x p.1) (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) :=
      hx.comp continuousOn_fst (fun p hp => hp.1)
    refine ContinuousOn.add (ContinuousOn.smul (by fun_prop) h1) ?_
    exact Continuous.continuousOn (by fun_prop)
  have h := pathWord_square Q (F := fun t r => P ((1 - r) • x t + r • (x 0 + t • (x 1 - x 0))))
    hcont
  have e1 : (fun t : ℝ => P ((1 - (0 : ℝ)) • x t + (0 : ℝ) • (x 0 + t • (x 1 - x 0)))) =
      fun t => P (x t) := by
    funext t; congr 1; simp
  have e2 : (fun r : ℝ => P ((1 - r) • x 1 + r • (x 0 + (1 : ℝ) • (x 1 - x 0)))) =
      fun _ => P (x 1) := by
    funext r; congr 1; module
  have e3 : (fun r : ℝ => P ((1 - r) • x 0 + r • (x 0 + (0 : ℝ) • (x 1 - x 0)))) =
      fun _ => P (x 0) := by
    funext r; congr 1; module
  have e4 : (fun t : ℝ => P ((1 - (1 : ℝ)) • x t + (1 : ℝ) • (x 0 + t • (x 1 - x 0)))) =
      fun t => P (x 0 + t • (x 1 - x 0)) := by
    funext t; congr 1; simp
  rw [e1, e2, e3, e4, pathWord_const, pathWord_const, mul_one, one_mul] at h
  exact h

namespace RadialData

variable {R : RadialData n}

private lemma pos_ne {l l' : Fin n} (h : l ≠ l') (s : ℝ) (α α' : Fin n → ℝ) :
    R.pos s α l ≠ R.pos s α' l' := by
  intro heq
  apply h
  by_cases hl : R.Inside l
  · by_cases hl' : R.Inside l'
    · apply R.ρ_inj l l' hl hl'
      rw [← norm_pos_in hl s α, ← norm_pos_in hl' s α', heq]
    · exfalso
      have h1 := norm_pos_out hl' s α'
      rw [← heq, norm_pos_in hl] at h1
      exact absurd (R.ρ_lt l hl) (not_lt.2 h1)
  · by_cases hl' : R.Inside l'
    · exfalso
      have h1 := norm_pos_out hl s α
      rw [heq, norm_pos_in hl'] at h1
      exact absurd (R.ρ_lt l' hl') (not_lt.2 h1)
    · apply R.o_im l l' hl hl'
      rw [← pos_out_im hl s α, ← pos_out_im hl' s α', heq]

private lemma pos_osc (l : Fin n) (α α' : Fin n → ℝ) :
    |(R.pos 0 α l).re - (R.pos 0 α' l).re| ≤ |α l - α' l| := by
  by_cases hl : R.Inside l
  · rw [pos_in hl, pos_in hl, Complex.re_ofReal_mul, Complex.re_ofReal_mul,
      Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_re, ← mul_sub, abs_mul,
      abs_of_pos (R.ρ_pos l hl)]
    have h1 : |Real.cos (α l) - Real.cos (α' l)| ≤ |α l - α' l| := by
      have := Real.lipschitzWith_cos.dist_le_mul (α l) (α' l)
      simpa [Real.dist_eq] using this
    have h2 : R.ρ l ≤ 1 := (R.ρ_lt l hl).le.trans R.r'_le
    calc _ ≤ 1 * |Real.cos (α l) - Real.cos (α' l)| := by gcongr
      _ ≤ _ := by rw [one_mul]; exact h1
  · rw [pos_out hl, pos_out hl, sub_self, abs_zero]; positivity

private lemma pos_cont (l : Fin n) (a b : Fin n → ℝ) :
    Continuous (fun t : ℝ => R.pos 0 (fun l => a l + t * (b l - a l)) l) := by
  by_cases hl : R.Inside l
  · simp only [pos_in hl]; fun_prop
  · simp only [pos_out hl]; fun_prop

/-- One small rotation step. -/
private lemma rot_step {w : ℝ} (hw : 0 < w) (a b : Fin n → ℝ) (hab : ∀ l, |b l - a l| < w / 4)
    (hK : ∀ x : ℝ, (Finset.univ.filter
      (fun l => (R.pos 0 a l).re ∈ Icc x (x + 2 * w))).card ≤ K) :
    |Q.val (segWord Q R.P (0, a) (0, b))| ≤ 3 * C := by
  refine two_stage Q (fun l t => R.pos 0 (fun l => a l + t * (b l - a l)) l) (fun l => l) hw
    (fun l => pos_cont l a b) (fun l l' h h' => absurd h' h) ?_ ?_ ?_ _ ?_
  · intro l l' h t _ t' _
    exact pos_ne h 0 _ _
  · intro l l' h t ht t' ht'
    subst h
    refine (pos_osc l _ _).trans_lt ?_
    have h1 : |t - t'| ≤ 1 := by
      rw [abs_le]; constructor <;> linarith [ht.1, ht.2, ht'.1, ht'.2]
    have h2 : a l + t * (b l - a l) - (a l + t' * (b l - a l)) = (t - t') * (b l - a l) := by ring
    rw [h2, abs_mul]
    refine lt_of_le_of_lt ?_ (hab l)
    calc _ ≤ 1 * |b l - a l| := by gcongr
      _ = _ := one_mul _
  · intro x
    simpa using hK x
  · intro t _
    funext l
    change R.pos _ _ l = R.pos 0 _ l
    congr 1
    · simp

/-- A bounded number of small rotation steps. -/
private lemma rot_bound {w : ℝ} (hw : 0 < w) (a : ℕ → Fin n → ℝ) (M : ℕ)
    (hstep : ∀ i < M, ∀ l, |a (i + 1) l - a i l| < w / 4)
    (hK : ∀ i < M, ∀ x : ℝ, (Finset.univ.filter
      (fun l => (R.pos 0 (a i) l).re ∈ Icc x (x + 2 * w))).card ≤ K) :
    |Q.val (segWord Q R.P (0, a 0) (0, a M))| ≤ C + M * (C + 3 * C) := by
  have h := segWord_steps Q convex_univ R.P_cont.continuousOn (fun i => ((0 : ℝ), a i)) M
    (fun _ _ => mem_univ _)
  rw [← h]
  exact val_prod Q _ M (fun i hi => rot_step Q hw (a i) (a (i + 1)) (hstep i hi) (hK i hi))

end RadialData

end

section

open Set

/-- Profiles of twists. -/
private structure TwistProfile (ψ : ℝ → ℝ) : Prop where
  cont : ContinuousOn ψ (Ioi 0)
  out : ∀ ρ, 1 ≤ ρ → ψ ρ = 0

/-- The twist with angle `ψ` on the circle of radius `ρ`. -/
private noncomputable def twistMap (ψ : ℝ → ℝ) (z : ℂ) : ℂ := z *
    Complex.exp ((ψ ‖z‖ : ℂ) * Complex.I)

private lemma twistMap_norm (ψ : ℝ → ℝ) (z : ℂ) : ‖twistMap ψ z‖ = ‖z‖ := by
  rw [twistMap, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one]

private lemma twistMap_add (ψ ψ' : ℝ → ℝ) (z : ℂ) : twistMap ψ (twistMap ψ' z) =
    twistMap (fun ρ => ψ ρ + ψ' ρ) z := by
  unfold twistMap
  have := twistMap_norm ψ' z
  unfold twistMap at this
  rw [this, mul_assoc, ← Complex.exp_add]
  congr 2
  push_cast
  ring

private lemma TwistProfile.neg {ψ : ℝ → ℝ} (h : TwistProfile ψ) : TwistProfile (fun ρ => -ψ ρ) :=
  ⟨h.cont.neg, fun ρ hρ => by rw [h.out ρ hρ, neg_zero]⟩

private lemma TwistProfile.add {ψ ψ' : ℝ → ℝ} (h : TwistProfile ψ) (h' : TwistProfile ψ') :
    TwistProfile (fun ρ => ψ ρ + ψ' ρ) :=
  ⟨h.cont.add h'.cont, fun ρ hρ => by rw [h.out ρ hρ, h'.out ρ hρ, add_zero]⟩

private lemma twistMap_cont {ψ : ℝ → ℝ} (h : ContinuousOn ψ (Ioi 0)) : Continuous (twistMap ψ) := by
  rw [continuous_iff_continuousAt]
  intro z
  by_cases hz : z = 0
  · subst hz
    have h1 : twistMap ψ 0 = 0 := by simp [twistMap]
    rw [ContinuousAt, h1]
    refine squeeze_zero_norm (a := fun z : ℂ => ‖z‖) (fun z => (twistMap_norm ψ z).le) ?_
    have := (continuous_norm (E := ℂ)).tendsto 0
    simpa using this
  · have hpos : 0 < ‖z‖ := norm_pos_iff.2 hz
    have h1 : ContinuousAt (fun z : ℂ => ψ ‖z‖) z :=
      ContinuousAt.comp (f := fun z : ℂ => ‖z‖) (g := ψ) (h.continuousAt (Ioi_mem_nhds hpos))
        continuous_norm.continuousAt
    refine continuousAt_id.mul ?_
    exact (Complex.continuous_exp.continuousAt).comp
      (((Complex.continuous_ofReal.continuousAt).comp h1).mul continuousAt_const)

/-- The twist as a homeomorphism supported in the unit disc. -/
private noncomputable def twist (ψ : ℝ → ℝ) (h : TwistProfile ψ) : DiscHomeo where
  f :=
    { toFun := twistMap ψ
      invFun := twistMap (fun ρ => -ψ ρ)
      left_inv := fun z => by rw [twistMap_add]; simp [twistMap]
      right_inv := fun z => by rw [twistMap_add]; simp [twistMap]
      continuous_toFun := twistMap_cont h.cont
      continuous_invFun := twistMap_cont h.neg.cont }
  out := fun z hz => by
    change twistMap ψ z = z
    simp [twistMap, h.out _ hz]

private lemma twist_f {ψ : ℝ → ℝ} (h : TwistProfile ψ) (z : ℂ) : (twist ψ h).f z = twistMap ψ z :=
    rfl

private lemma twist_mul {ψ ψ' : ℝ → ℝ} (h : TwistProfile ψ) (h' : TwistProfile ψ') :
    twist ψ h * twist ψ' h' = twist _ (h.add h') := DiscHomeo.ext' (fun z => twistMap_add ψ ψ' z)

private lemma twist_inv {ψ : ℝ → ℝ} (h : TwistProfile ψ) : (twist ψ h)⁻¹ = twist _ h.neg :=
    DiscHomeo.ext' (fun _ => rfl)

/-- The angle in `[0, 2π)`. -/
private noncomputable def reduceAngle (x : ℝ) : ℝ := x - 2 * Real.pi * ⌊x / (2 * Real.pi)⌋

private lemma reduceAngle_nonneg (x : ℝ) : 0 ≤ reduceAngle x := by
  have h : 0 < 2 * Real.pi := by positivity
  have h1 := Int.floor_le (x / (2 * Real.pi))
  rw [le_div_iff₀ h] at h1
  unfold reduceAngle; linarith

private lemma reduceAngle_lt (x : ℝ) : reduceAngle x < 2 * Real.pi := by
  have h : 0 < 2 * Real.pi := by positivity
  have h1 := Int.lt_floor_add_one (x / (2 * Real.pi))
  rw [div_lt_iff₀ h] at h1
  unfold reduceAngle; linarith

private lemma exp_reduceAngle (x : ℝ) : Complex.exp ((reduceAngle x : ℂ) * Complex.I) =
    Complex.exp ((x : ℂ) * Complex.I) := by
  unfold reduceAngle
  push_cast
  rw [sub_mul, Complex.exp_sub, show 2 * (Real.pi : ℂ) * (⌊x / (2 * Real.pi)⌋ : ℂ) * Complex.I =
      (⌊x / (2 * Real.pi)⌋ : ℂ) * (2 * Real.pi * Complex.I) by ring,
    Complex.exp_int_mul_two_pi_mul_I, div_one]

/-- The angle of a point. -/
private noncomputable def polarAngle (z : ℂ) : ℝ := reduceAngle (Complex.arg z)

private lemma polarAngle_spec (z : ℂ) : z = (‖z‖ : ℂ) * Complex.exp ((polarAngle z : ℂ) * Complex.I)
    := by
  rw [polarAngle, exp_reduceAngle, Complex.norm_mul_exp_arg_mul_I]

variable {n K : ℕ} {θ C : ℝ}

/-- Configurations in general position. -/
private structure GeneralPosition (y : Config (Fin n)) : Prop where
  ne : ∀ l, y.1 l ≠ 0
  nrm : ∀ l l', ‖y.1 l‖ = ‖y.1 l'‖ → l = l'
  im : ∀ l l', (y.1 l).im = (y.1 l').im → l = l'

/-- The radial data of a configuration. -/
private noncomputable def radialData (y : Config (Fin n)) (hy : GeneralPosition y) (r' : ℝ)
    (hr' : r' ≤ 1) : RadialData n where
  Inside := fun l => ‖y.1 l‖ < r'
  ρ := fun l => ‖y.1 l‖
  o := y.1
  r' := r'
  r'_le := hr'
  ρ_pos := fun l _ => norm_pos_iff.2 (hy.ne l)
  ρ_lt := fun _ h => h
  ρ_inj := fun l l' _ _ h => hy.nrm l l' h
  o_out := fun _ h => not_lt.1 h
  o_im := fun l l' _ _ h => hy.im l l' h

/-- The angle travelled at time `t`. -/
private noncomputable def turnedAngle (ψ : ℝ → ℝ) (ρ t : ℝ) : ℝ := if t ≤ 0 then 0 else ψ (ρ / t)

private lemma turnedAngle_cont {ψ : ℝ → ℝ} (h : TwistProfile ψ) {ρ : ℝ} (hρ : 0 < ρ) :
    Continuous (turnedAngle ψ ρ) := by
  rw [continuous_iff_continuousAt]
  intro t
  rcases lt_or_ge t ρ with ht | ht
  · have : turnedAngle ψ ρ =ᶠ[nhds t] fun _ => 0 := by
      filter_upwards [Iio_mem_nhds ht] with t' ht'
      unfold turnedAngle
      split_ifs with h1
      · rfl
      · apply h.out
        rw [not_le] at h1
        rw [le_div_iff₀ h1, one_mul]
        exact le_of_lt ht'
    exact continuousAt_const.congr this.symm
  · have ht0 : 0 < t := hρ.trans_le ht
    have : turnedAngle ψ ρ =ᶠ[nhds t] fun t' => ψ (ρ / t') := by
      filter_upwards [Ioi_mem_nhds ht0] with t' ht'
      exact ite_eq_right (not_le.2 ht')
    refine ContinuousAt.congr ?_ this.symm
    refine ContinuousAt.comp (f := fun t' : ℝ => ρ / t') (g := ψ)
      (h.cont.continuousAt (Ioi_mem_nhds (div_pos hρ ht0))) ?_
    exact continuousAt_const.div continuousAt_id ht0.ne'

variable (Q : BraidQuasi n K θ C)

/-- The braid of a twist as a holonomy in the family of configurations. -/
private lemma isotopyWord_twist {ψ : ℝ → ℝ} (h : TwistProfile ψ) (y : Config (Fin n))
    (hy : GeneralPosition y) {r' : ℝ} (hr' : r' ≤ 1)
    (hψ : ∀ ρ, r' ≤ ρ → ψ ρ = 0) :
    isotopyWord Q (twist ψ h) y = segWord Q (radialData y hy r' hr').P
      (0, fun l => polarAngle (y.1 l))
      (0, fun l => polarAngle (y.1 l) + ψ ‖y.1 l‖) := by
  set R := radialData y hy r' hr' with hR
  set x : ℝ → ℝ × (Fin n → ℝ) := fun t => (0, fun l => polarAngle (y.1 l) + turnedAngle ψ ‖y.1 l‖ t)
    with hx
  have hxc : Continuous x := by
    refine continuous_const.prodMk (continuous_pi (fun l => ?_))
    exact continuous_const.add (turnedAngle_cont h (norm_pos_iff.2 (hy.ne l)))
  have h1 := pathWord_path Q R.P_cont (x := x) hxc.continuousOn
  have e0 : x 0 = (0, fun l => polarAngle (y.1 l)) := by simp [hx, turnedAngle]
  have e1 : x 1 = (0, fun l => polarAngle (y.1 l) + ψ ‖y.1 l‖) := by
    simp [hx, turnedAngle, show ¬ (1 : ℝ) ≤ 0 by norm_num]
  rw [e0, e1] at h1
  rw [← h1, isotopyWord]
  refine pathWord_congr Q (fun t ht => ?_)
  apply Subtype.ext
  funext l
  change (twist ψ h).isotopy t (y.1 l) =
    R.pos 0 (fun l => polarAngle (y.1 l) + turnedAngle ψ ‖y.1 l‖ t) l
  have hal : (twist ψ h).isotopy t (y.1 l) =
      y.1 l * Complex.exp ((turnedAngle ψ ‖y.1 l‖ t : ℂ) * Complex.I) := by
    unfold DiscHomeo.isotopy turnedAngle
    split_ifs with h2
    · simp
    · rw [not_le] at h2
      have h0 : (t : ℂ) ≠ 0 := by exact_mod_cast h2.ne'
      rw [twist_f, twistMap, ← mul_assoc, mul_inv_cancel_left₀ h0, norm_mul, norm_inv,
        Complex.norm_real,
        Real.norm_of_nonneg h2.le, inv_mul_eq_div]
  rw [hal]
  by_cases hl : R.Inside l
  · rw [RadialData.pos_in hl]
    have h3 : (R.ρ l : ℂ) = (‖y.1 l‖ : ℂ) := rfl
    rw [h3]
    conv_lhs => rw [polarAngle_spec (y.1 l)]
    push_cast
    rw [add_mul, Complex.exp_add, mul_assoc]
    congr 3
    rw [← polarAngle_spec]
  · rw [RadialData.pos_out hl]
    have h3 : r' ≤ ‖y.1 l‖ := not_lt.1 hl
    have h4 : turnedAngle ψ ‖y.1 l‖ t = 0 := by
      unfold turnedAngle
      split_ifs with h2
      · rfl
      · rw [not_le] at h2
        apply hψ
        rw [le_div_iff₀ h2]
        nlinarith [ht.2, norm_nonneg (y.1 l)]
    rw [h4]
    simp only [max_self, zero_mul, Complex.ofReal_zero, Complex.exp_zero, mul_one, add_zero]
    rfl

end

section

open Set

variable {n K : ℕ} {θ C : ℝ} (Q : BraidQuasi n K θ C)

namespace RadialData

variable {R : RadialData n}

private lemma segWord_periodic (s s' : ℝ) (α α' : Fin n → ℝ) (j : Fin n → ℤ) :
    segWord Q R.P (s, fun l => α l + 2 * Real.pi * j l) (s', fun l => α' l + 2 * Real.pi * j l) =
      segWord Q R.P (s, α) (s', α') := by
  refine pathWord_congr Q (fun t _ => ?_)
  have h := R.P_periodic (s + t * (s' - s)) (fun l => α l + t * (α' l - α l)) j
  have e1 : (s, fun l => α l + 2 * Real.pi * j l) + t • ((s', fun l => α' l + 2 * Real.pi * j l) -
      (s, fun l => α l + 2 * Real.pi * j l)) =
      (s + t * (s' - s), fun l => α l + t * (α' l - α l) + 2 * Real.pi * j l) := by
    refine Prod.ext (by simp) ?_
    funext l
    simp only [Prod.snd_add, Prod.smul_snd, Prod.snd_sub, Pi.add_apply, Pi.smul_apply,
      Pi.sub_apply, smul_eq_mul]
    ring
  have e2 : (s, α) + t • ((s', α') - (s, α)) =
      (s + t * (s' - s), fun l => α l + t * (α' l - α l)) := by
    refine Prod.ext (by simp) ?_
    funext l
    simp
  rw [e1, e2, h]

private lemma turn_shift (l : Fin n) (β β' : ℝ) (j : ℤ) :
    turn Q R l (β + 2 * Real.pi * j) (β' + 2 * Real.pi * j) = turn Q R l β β' := by
  classical
  have h := segWord_periodic Q (R := R) 1 1 (β • Pi.single l 1) (β' • Pi.single l 1)
    (fun a => if a = l then j else 0)
  rw [turn, turn, ← h]
  congr 2
  · funext a
    by_cases ha : a = l
    · subst ha; simp
    · simp [ha]
  · funext a
    by_cases ha : a = l
    · subst ha; simp
    · simp [ha]

private lemma turn_self (l : Fin n) (β : ℝ) : turn Q R l β β = 1 := segWord_self Q _

private lemma turn_nat (l : Fin n) (k : ℕ) :
    turn Q R l 0 (2 * Real.pi * k) = turn Q R l 0 (2 * Real.pi) ^ k := by
  induction k with
  | zero => simp [turn_self]
  | succ k ih =>
    have h := turn_shift Q (R := R) l 0 (2 * Real.pi) (k : ℤ)
    have e1 : (0 : ℝ) + 2 * Real.pi * ((k : ℤ) : ℝ) = 2 * Real.pi * k := by push_cast; ring
    have e2 : 2 * Real.pi + 2 * Real.pi * ((k : ℤ) : ℝ) = 2 * Real.pi * ((k + 1 : ℕ) : ℝ) := by
      push_cast; ring
    rw [e1, e2] at h
    rw [← turn_trans Q l 0 (2 * Real.pi * k), ih, pow_succ, h]

private lemma turn_int (l : Fin n) (j : ℤ) :
    turn Q R l 0 (2 * Real.pi * j) = turn Q R l 0 (2 * Real.pi) ^ j := by
  cases j with
  | ofNat k => simpa using turn_nat Q l k
  | negSucc k =>
    rw [zpow_negSucc, ← turn_nat Q l (k + 1), eq_inv_iff_mul_eq_one]
    have h := turn_shift Q (R := R) l (2 * Real.pi * (Int.negSucc k)) 0 (k + 1 : ℕ)
    have e1 : 2 * Real.pi * ((Int.negSucc k : ℤ) : ℝ) + 2 * Real.pi * (((k + 1 : ℕ) : ℤ) : ℝ) = 0 :=
      by
      push_cast [Int.negSucc_eq]; ring
    have e2 : (0 : ℝ) + 2 * Real.pi * (((k + 1 : ℕ) : ℤ) : ℝ) = 2 * Real.pi * ((k + 1 : ℕ) : ℝ) :=
      by
      push_cast; ring
    rw [e1, e2] at h
    rw [h, turn_trans, turn_self]

/-- Full turns of the labels of a list. -/
private lemma prod_turns (j : Fin n → ℤ) (L : List (Fin n)) (hL : L.Nodup) :
    segWord Q R.P (1, 0) (1, fun l => if l ∈ L then 2 * Real.pi * j l else 0) =
      (L.map (fun l => turn Q R l 0 (2 * Real.pi) ^ j l)).prod := by
  induction L using List.reverseRecOn with
  | nil =>
    simp only [List.not_mem_nil, ite_false, List.map_nil, List.prod_nil]
    exact segWord_self Q _
  | append_singleton L l ih =>
    have hl : l ∉ L := fun h => (List.nodup_append.1 hL).2.2 l h l (by simp) rfl
    rw [List.map_append, List.prod_append, ← ih (List.nodup_append.1 hL).1,
      ← segWord_trans Q convex_univ R.P_cont.continuousOn (mem_univ _)
        (mem_univ (1, fun l => if l ∈ L then 2 * Real.pi * j l else 0)) (mem_univ _)]
    congr 1
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
    rw [← turn_int, turn]
    have h := segWord_periodic Q (R := R) 1 1 ((0 : ℝ) • Pi.single l 1)
      ((2 * Real.pi * (j l : ℝ)) • Pi.single l 1) (fun a => if a ∈ L then j a else 0)
    rw [← h]
    congr 2
    · funext a
      by_cases ha : a ∈ L <;> simp [ha]
    · funext a
      by_cases ha : a = l
      · subst ha; simp [hl]
      · by_cases hb : a ∈ L <;> simp [ha, hb]

open Classical in
/-- The inner labels by increasing radius. -/
private noncomputable def innerList (R : RadialData n) : List (Fin n) :=
    (sortBy R.ρ).filter (fun l => R.Inside l)

private lemma mem_innerList {l : Fin n} : l ∈ innerList R ↔ R.Inside l := by
    simp [innerList, mem_sortBy]

private lemma innerList_nodup : (innerList R).Nodup := (sortBy_nodup _).sublist List.filter_sublist

private lemma innerList_sorted (hρ : Function.Injective R.ρ) :
    (innerList R).Pairwise (fun a b => R.ρ a < R.ρ b) :=
  (sortBy_lt hρ).sublist List.filter_sublist

private lemma innerList_rankOf (hρ : Function.Injective R.ρ) {q : ℕ} (hq : q < (innerList R).length)
    :
    rankOf R (innerList R)[q] = q := by
  classical
  have hs := List.pairwise_iff_getElem.1 (innerList_sorted hρ)
  have hmono : ∀ i j (hi : i < (innerList R).length) (hj : j < (innerList R).length),
      (R.ρ (innerList R)[i] < R.ρ (innerList R)[j] ↔ i < j) := by
    intro i j hi hj
    constructor
    · intro h
      by_contra hcon
      rw [not_lt] at hcon
      rcases hcon.eq_or_lt with h1 | h1
      · subst h1; exact lt_irrefl _ h
      · exact lt_asymm h (hs j i hj hi h1)
    · exact hs i j hi hj
  rw [rankOf]
  conv_rhs => rw [← Finset.card_range q]
  symm
  refine Finset.card_bij (fun i hi => (innerList R)[i]'((Finset.mem_range.1 hi).trans hq)) ?_ ?_ ?_
  · intro i hi
    have hi' := Finset.mem_range.1 hi
    refine Finset.mem_filter.2 ⟨Finset.mem_univ _, mem_innerList.1 (List.getElem_mem _), ?_⟩
    exact (hmono i q (hi'.trans hq) hq).2 hi'
  · intro i hi j hj h
    exact (innerList_nodup.getElem_inj_iff).1 h
  · intro a ha
    obtain ⟨h1, h2⟩ := (Finset.mem_filter.1 ha).2
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem (mem_innerList.2 h1)
    exact ⟨i, Finset.mem_range.2 ((hmono i q hi hq).1 h2), rfl⟩

/-- The exponents by rank. -/
private noncomputable def rankExp (R : RadialData n) (j : Fin n → ℤ) (q : ℕ) : ℤ :=
  if h : q < (innerList R).length then j (innerList R)[q] else 0

/-- Full turns of the inner labels, in terms of Jucys-Murphy elements. -/
private theorem turns_eq (hρ : Function.Injective R.ρ) (j : Fin n → ℤ)
    (hj : ∀ l, ¬ R.Inside l → j l = 0) :
    segWord Q R.P (1, 0) (1, fun l => 2 * Real.pi * j l) =
      loopProd Q.s (leftCount R) (rankExp R j) (innerList R).length := by
  have h := prod_turns Q (R := R) j (innerList R) innerList_nodup
  have e1 : (fun l => if l ∈ innerList R then 2 * Real.pi * (j l : ℝ) else 0) =
      fun l => 2 * Real.pi * (j l : ℝ) := by
    funext l
    split_ifs with h1
    · rfl
    · rw [hj l (fun h2 => h1 (mem_innerList.2 h2))]; simp
  rw [e1] at h
  rw [h, loopProd]
  congr 1
  refine List.ext_getElem (by simp) (fun q h1 h2 => ?_)
  have hq : q < (innerList R).length := by simpa using h1
  simp only [List.getElem_map, List.getElem_range]
  rw [turn_full Q (mem_innerList.1 (List.getElem_mem hq)), innerList_rankOf hρ hq, rankExp,
    dite_eq_left hq]

private lemma innerList_length : (innerList R).length = by
    classical exact (Finset.univ.filter (fun l => R.Inside l)).card := by
  classical
  rw [innerList, length_filter_sortBy]

open Classical in
/-- Rank and radius. -/
private lemma rank_iff (hρ : Function.Injective R.ρ) {q : ℕ} (hq : q < (innerList R).length) (x : ℝ)
    :
    (Finset.univ.filter (fun l => R.Inside l ∧ R.ρ l < x)).card ≤ q ↔ x ≤ R.ρ (innerList R)[q] := by
  have h1 := innerList_rankOf hρ hq
  rw [rankOf] at h1
  have hin : R.Inside (innerList R)[q] := mem_innerList.1 (List.getElem_mem hq)
  constructor
  · intro h
    by_contra hcon
    rw [not_le] at hcon
    have h2 : (Finset.univ.filter (fun a => R.Inside a ∧ R.ρ a < R.ρ (innerList R)[q])).card <
        (Finset.univ.filter (fun l => R.Inside l ∧ R.ρ l < x)).card := by
      apply Finset.card_lt_card
      rw [Finset.ssubset_iff_of_subset
        (Finset.monotone_filter_right _ (fun a _ ha => ⟨ha.1, ha.2.trans hcon⟩))]
      exact ⟨(innerList R)[q], by simp [hin, hcon], by simp⟩
    omega
  · intro h
    conv_rhs => rw [← h1]
    exact Finset.card_le_card
      (Finset.monotone_filter_right _ (fun a _ ha => ⟨ha.1, ha.2.trans_le h⟩))

end RadialData

end

section

open Set

variable {n K : ℕ} {θ C : ℝ} (Q : BraidQuasi n K θ C)

open scoped Classical in
/-- All rotated vertical strips and all annuli of width `2 w` contain few points. -/
private structure LightStrips (z : Fin n → ℂ) (w : ℝ) (M1 E1 : ℕ) : Prop where
  strip : ∀ i < M1, ∀ x : ℝ, (Finset.univ.filter (fun l =>
    (z l * Complex.exp ((-(2 * Real.pi / M1 * i) : ℝ) * Complex.I)).re ∈ Icc x (x + 2 * w))).card ≤
      E1
  ann : ∀ x : ℝ, (Finset.univ.filter (fun l => ‖z l‖ ∈ Icc x (x + 2 * w))).card ≤ E1

private lemma LightStrips.strip0 {z : Fin n → ℂ} {w : ℝ} {M1 E1 : ℕ} (h : LightStrips z w M1 E1)
    (hM : 0 < M1) (x : ℝ) :
    (Finset.univ.filter (fun l => (z l).re ∈ Icc x (x + 2 * w))).card ≤ E1 := by
  classical
  have := h.strip 0 hM x
  simpa using this

/-- Rotating all inner points to the positive real axis has a bounded value. -/
private lemma rot_back (y : Config (Fin n)) (hy : GeneralPosition y) {r' : ℝ} (hr' : r' ≤ 1)
    {w : ℝ} (hw : 0 < w)
    {M1 E1 : ℕ} (hM1 : 0 < M1) (hτ : 2 * Real.pi / M1 < w / 4) (hE : 3 * E1 ≤ K)
    (z : Fin n → ℂ) (hz : LightStrips z w M1 E1) (hyl : LightStrips y.1 w M1 E1)
      (hzn : ∀ l, ‖z l‖ = ‖y.1 l‖)
    (φ : Fin n → ℝ) (hφ0 : ∀ l, 0 ≤ φ l) (hφ1 : ∀ l, φ l ≤ 2 * Real.pi)
    (hφ : ∀ l, z l = (‖z l‖ : ℂ) * Complex.exp ((φ l : ℂ) * Complex.I)) :
    |Q.val (segWord Q (radialData y hy r' hr').P (0, φ) (0, 0))| ≤ C + M1 * (C + 3 * C) := by
  classical
  set R := radialData y hy r' hr' with hR
  have hM1' : (0 : ℝ) < M1 := by exact_mod_cast hM1
  set τ := 2 * Real.pi / M1 with hτ'
  have hτ0 : 0 < τ := by positivity
  set a : ℕ → Fin n → ℝ := fun i l => max (φ l - τ * i) 0 with ha
  have h := RadialData.rot_bound Q (R := R) hw a M1 ?_ ?_
  · have e0 : a 0 = φ := by
      funext l; simp [ha, hφ0 l]
    have e1 : a M1 = 0 := by
      funext l
      have : τ * M1 = 2 * Real.pi := by rw [hτ']; field_simp
      simp only [ha, this, Pi.zero_apply]
      exact max_eq_right (by linarith [hφ1 l])
    rwa [e0, e1] at h
  · intro i _ l
    refine lt_of_le_of_lt ?_ hτ
    simp only [ha]
    have h1 := abs_max_sub_max_le_abs (φ l - τ * ((i + 1 : ℕ) : ℝ)) (φ l - τ * i) 0
    refine h1.trans ?_
    have : φ l - τ * ((i + 1 : ℕ) : ℝ) - (φ l - τ * i) = -τ := by push_cast; ring
    rw [this, abs_neg, abs_of_pos hτ0]
  · intro i hi x
    refine le_trans ?_ hE
    have hsub : (Finset.univ.filter (fun l => (R.pos 0 (a i) l).re ∈ Icc x (x + 2 * w))) ⊆
        (Finset.univ.filter (fun l => (z l * Complex.exp ((-(2 * Real.pi / M1 * i) : ℝ) *
          Complex.I)).re ∈ Icc x (x + 2 * w))) ∪
        ((Finset.univ.filter (fun l => ‖z l‖ ∈ Icc x (x + 2 * w))) ∪
        (Finset.univ.filter (fun l => (y.1 l).re ∈ Icc x (x + 2 * w)))) := by
      intro l hl
      have hl' := (Finset.mem_filter.1 hl).2
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      by_cases hin : R.Inside l
      · rw [RadialData.pos_in hin] at hl'
        have hρ : R.ρ l = ‖z l‖ := (hzn l).symm
        rw [hρ] at hl'
        by_cases h1 : 0 ≤ φ l - τ * i
        · left
          have e1 : a i l = φ l - τ * i := max_eq_left h1
          rw [e1] at hl'
          convert hl' using 2
          conv_lhs => rw [hφ l]
          rw [mul_assoc, ← Complex.exp_add]
          congr 2
          rw [hτ']
          push_cast; ring
        · right; left
          have e1 : a i l = 0 := max_eq_right (not_le.1 h1).le
          rw [e1] at hl'
          simpa using hl'
      · right; right
        have ho : R.o l = y.1 l := rfl
        rw [RadialData.pos_out hin, ho] at hl'
        simpa using hl'
    refine (Finset.card_le_card hsub).trans ?_
    refine (Finset.card_union_le _ _).trans ?_
    have h1 := hz.strip i hi x
    have h2 := hz.ann x
    have h3 := hyl.strip0 hM1 x
    have h4 := Finset.card_union_le (Finset.univ.filter (fun l => ‖z l‖ ∈ Icc x (x + 2 * w)))
      (Finset.univ.filter (fun l => (y.1 l).re ∈ Icc x (x + 2 * w)))
    have h5 : (Finset.univ.filter (fun l => (z l * Complex.exp ((-(2 * Real.pi / M1 * i) : ℝ) *
          Complex.I)).re ∈ Icc x (x + 2 * w))).card ≤ E1 := by convert h1
    have h6 : (Finset.univ.filter (fun l => ‖z l‖ ∈ Icc x (x + 2 * w))).card ≤ E1 := by convert h2
    have h7 : (Finset.univ.filter (fun l => (y.1 l).re ∈ Icc x (x + 2 * w))).card ≤ E1 := by
      convert h3
    omega

/-- One turn of a ring with few points has a bounded value. -/
private lemma rot_ring (y : Config (Fin n)) (hy : GeneralPosition y) {r' : ℝ} (hr' : r' ≤ 1)
    {w : ℝ} (hw : 0 < w)
    {M1 E1 : ℕ} (hM1 : 0 < M1) (hτ : 2 * Real.pi / M1 < w / 4) (rg : Finset (Fin n))
    (hE : rg.card + 2 * E1 ≤ K) (hyl : LightStrips y.1 w M1 E1) :
    |Q.val (segWord Q (radialData y hy r' hr').P (0, 0)
      (0, fun l => if l ∈ rg then 2 * Real.pi else 0))| ≤
      C + M1 * (C + 3 * C) := by
  classical
  set R := radialData y hy r' hr' with hR
  have hM1' : (0 : ℝ) < M1 := by exact_mod_cast hM1
  set τ := 2 * Real.pi / M1 with hτ'
  have hτ0 : 0 < τ := by positivity
  set a : ℕ → Fin n → ℝ := fun i l => if l ∈ rg then τ * i else 0 with ha
  have h := RadialData.rot_bound Q (R := R) hw a M1 ?_ ?_
  · have e0 : a 0 = 0 := by
      funext l; simp [ha]
    have e1 : a M1 = fun l => if l ∈ rg then 2 * Real.pi else 0 := by
      funext l
      have : τ * M1 = 2 * Real.pi := by rw [hτ']; field_simp
      simp only [ha, this]
    rwa [e0, e1] at h
  · intro i _ l
    simp only [ha]
    split_ifs
    · have : τ * ((i + 1 : ℕ) : ℝ) - τ * i = τ := by push_cast; ring
      rw [this, abs_of_pos hτ0]; exact hτ
    · simpa using hw
  · intro i hi x
    refine le_trans ?_ hE
    have hsub : (Finset.univ.filter (fun l => (R.pos 0 (a i) l).re ∈ Icc x (x + 2 * w))) ⊆
        rg ∪ ((Finset.univ.filter (fun l => ‖y.1 l‖ ∈ Icc x (x + 2 * w))) ∪
        (Finset.univ.filter (fun l => (y.1 l).re ∈ Icc x (x + 2 * w)))) := by
      intro l hl
      have hl' := (Finset.mem_filter.1 hl).2
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      by_cases hlr : l ∈ rg
      · exact Or.inl hlr
      · right
        by_cases hin : R.Inside l
        · left
          rw [RadialData.pos_in hin] at hl'
          have hρ : R.ρ l = ‖y.1 l‖ := rfl
          have e1 : a i l = 0 := by simp [ha, hlr]
          rw [hρ, e1] at hl'
          simpa using hl'
        · right
          have ho : R.o l = y.1 l := rfl
          rw [RadialData.pos_out hin, ho] at hl'
          simpa using hl'
    refine (Finset.card_le_card hsub).trans ?_
    refine (Finset.card_union_le _ _).trans ?_
    have h2 := hyl.ann x
    have h3 := hyl.strip0 hM1 x
    have h4 := Finset.card_union_le (Finset.univ.filter (fun l => ‖y.1 l‖ ∈ Icc x (x + 2 * w)))
      (Finset.univ.filter (fun l => (y.1 l).re ∈ Icc x (x + 2 * w)))
    have h6 : (Finset.univ.filter (fun l => ‖y.1 l‖ ∈ Icc x (x + 2 * w))).card ≤ E1 := by
      convert h2
    have h7 : (Finset.univ.filter (fun l => (y.1 l).re ∈ Icc x (x + 2 * w))).card ≤ E1 := by
      convert h3
    omega

private lemma val_conj (X G : Q.𝒢) : |Q.val (X * G * X⁻¹) - Q.val G| ≤ 4 * C := by
  have h1 := Q.quasi (X * G) X⁻¹
  have h2 := Q.quasi X G
  have h3 := val_inv Q X
  rw [abs_le] at *
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2, h3.1, h3.2]

private lemma val_sandwich (A Y B : Q.𝒢) {B1 : ℝ} (hA : |Q.val A| ≤ B1) (hB : |Q.val B| ≤ B1) :
    |Q.val (A * Y * B⁻¹) - Q.val Y| ≤ 4 * C + 2 * B1 := by
  have h1 := Q.quasi (A * Y) B⁻¹
  have h2 := Q.quasi A Y
  have h3 := val_inv Q B
  rw [abs_le] at *
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2, h3.1, h3.2, hA.1, hA.2, hB.1, hB.2]

/-- Full turns seen from outside: conjugation by the move of the outer points. -/
private lemma turns_conj (R : RadialData n) (j : Fin n → ℤ) :
    segWord Q R.P (0, 0) (0, fun l => 2 * Real.pi * j l) =
      segWord Q R.P (0, 0) (1, 0) * segWord Q R.P (1, 0) (1, fun l => 2 * Real.pi * j l) *
        (segWord Q R.P (0, 0) (1, 0))⁻¹ := by
  have h1 := segWord_trans Q convex_univ R.P_cont.continuousOn (mem_univ ((0 : ℝ), (0 : Fin n → ℝ)))
    (mem_univ ((1 : ℝ), (0 : Fin n → ℝ))) (mem_univ ((0 : ℝ), fun l => 2 * Real.pi * (j l : ℝ)))
  have h2 := segWord_trans Q convex_univ R.P_cont.continuousOn (mem_univ ((1 : ℝ), (0 : Fin n → ℝ)))
    (mem_univ ((1 : ℝ), fun l => 2 * Real.pi * (j l : ℝ)))
    (mem_univ ((0 : ℝ), fun l => 2 * Real.pi * (j l : ℝ)))
  have h3 := RadialData.segWord_periodic Q (R := R) 1 0 0 0 j
  have h4 := segWord_symm Q convex_univ R.P_cont.continuousOn (mem_univ ((0 : ℝ), (0 : Fin n → ℝ)))
    (mem_univ ((1 : ℝ), (0 : Fin n → ℝ)))
  have e : (fun l => (0 : Fin n → ℝ) l + 2 * Real.pi * (j l : ℝ)) =
      fun l => 2 * Real.pi * (j l : ℝ) := by funext l; simp
  rw [e] at h3
  rw [← h1, ← h2, h3, h4, mul_assoc]

end

section

open Set

variable {n K : ℕ} {θ C : ℝ} (Q : BraidQuasi n K θ C)

private lemma floor_bound {T : ℤ} {φ η : ℝ} (hφ0 : 0 ≤ φ) (hφ1 : φ < 2 * Real.pi)
    (hη : η ∈ Icc (0 : ℝ) 1) :
    |⌊(φ + 2 * Real.pi * T * η) / (2 * Real.pi)⌋| ≤ |T| := by
  have hpi : 0 < 2 * Real.pi := by positivity
  have h1 : (φ + 2 * Real.pi * T * η) / (2 * Real.pi) = φ / (2 * Real.pi) + T * η := by
    field_simp
  have h2 : 0 ≤ φ / (2 * Real.pi) := by positivity
  have h3 : φ / (2 * Real.pi) < 1 := (div_lt_one hpi).2 hφ1
  rw [h1, abs_le]
  rcases le_or_gt 0 T with hT | hT
  · have hT' : (0 : ℝ) ≤ T := by exact_mod_cast hT
    rw [abs_of_nonneg hT]
    constructor
    · have : (0 : ℤ) ≤ ⌊φ / (2 * Real.pi) + T * η⌋ :=
        Int.floor_nonneg.2 (by have := mul_nonneg hT' hη.1; linarith)
      omega
    · have : ⌊φ / (2 * Real.pi) + T * η⌋ < T + 1 := by
        rw [Int.floor_lt]
        push_cast
        have := mul_le_mul_of_nonneg_left hη.2 hT'
        linarith
      omega
  · have hT' : (T : ℝ) ≤ 0 := by exact_mod_cast hT.le
    rw [abs_of_neg hT]
    constructor
    · have : T ≤ ⌊φ / (2 * Real.pi) + T * η⌋ := by
        rw [Int.le_floor]
        have := mul_le_mul_of_nonpos_left hη.2 hT'
        linarith
      omega
    · have : ⌊φ / (2 * Real.pi) + T * η⌋ < 1 := by
        rw [Int.floor_lt]
        push_cast
        have := mul_nonpos_of_nonpos_of_nonneg hT' hη.1
        linarith
      omega

/-- The number of full turns of the label `l`. -/
private noncomputable def fullTurns (ψ : ℝ → ℝ) (y : Config (Fin n)) (l : Fin n) : ℤ :=
  ⌊(polarAngle (y.1 l) + ψ ‖y.1 l‖) / (2 * Real.pi)⌋

private lemma reduceAngle_fullTurns (ψ : ℝ → ℝ) (y : Config (Fin n)) (l : Fin n) :
    reduceAngle (polarAngle (y.1 l) + ψ ‖y.1 l‖) + 2 * Real.pi * (fullTurns ψ y l : ℝ) =
      polarAngle (y.1 l) + ψ ‖y.1 l‖ := by
  unfold reduceAngle fullTurns; ring

private lemma twistMap_reduceAngle (ψ : ℝ → ℝ) (z : ℂ) :
    twistMap ψ z = (‖z‖ : ℂ) * Complex.exp ((reduceAngle (polarAngle z + ψ ‖z‖) : ℂ) * Complex.I) :=
      by
  rw [exp_reduceAngle]
  have h : twistMap ψ z = ((‖z‖ : ℂ) * Complex.exp ((polarAngle z : ℂ) * Complex.I)) *
      Complex.exp ((ψ ‖z‖ : ℂ) * Complex.I) := by
    rw [← polarAngle_spec z, twistMap]
  rw [h, mul_assoc, ← Complex.exp_add]
  congr 2
  push_cast; ring

/-- Decomposition of the braid of a twist into full turns and bounded rotations. -/
private lemma isotopyWord_dec {ψ : ℝ → ℝ} (h : TwistProfile ψ) (y : Config (Fin n))
    (hy : GeneralPosition y) {r' : ℝ} (hr' : r' ≤ 1)
    (hψ0 : ∀ ρ, r' ≤ ρ → ψ ρ = 0) {w : ℝ} (hw : 0 < w) {M1 E1 : ℕ} (hM1 : 0 < M1)
    (hτ : 2 * Real.pi / M1 < w / 4) (hl : LightStrips y.1 w M1 E1)
      (hl' : LightStrips ((twist ψ h).onConfig y).1 w M1 E1)
    (hE : 3 * E1 ≤ K) :
    |Q.val (isotopyWord Q (twist ψ h) y) - Q.val (segWord Q (radialData y hy r' hr').P (0, 0)
      (0, fun l => 2 * Real.pi * fullTurns ψ y l))| ≤ 4 * C + 2 * (C + M1 * (C + 3 * C)) := by
  set R := radialData y hy r' hr' with hR
  have hU := convex_univ (𝕜 := ℝ) (E := ℝ × (Fin n → ℝ))
  have hPc := R.P_cont.continuousOn (s := univ)
  set φ' : Fin n → ℝ := fun l => reduceAngle (polarAngle (y.1 l) + ψ ‖y.1 l‖) with hφ'
  have hdec : isotopyWord Q (twist ψ h) y = segWord Q R.P (0, fun l => polarAngle (y.1 l)) (0, 0) *
      segWord Q R.P (0, 0) (0, fun l => 2 * Real.pi * fullTurns ψ y l) *
        (segWord Q R.P (0, φ') (0, 0))⁻¹ := by
    rw [isotopyWord_twist Q h y hy hr' hψ0]
    have h1 := segWord_trans Q hU hPc (mem_univ ((0 : ℝ), fun l => polarAngle (y.1 l)))
      (mem_univ ((0 : ℝ), (0 : Fin n → ℝ)))
        (mem_univ ((0 : ℝ), fun l => polarAngle (y.1 l) + ψ ‖y.1 l‖))
    have h2 := segWord_trans Q hU hPc (mem_univ ((0 : ℝ), (0 : Fin n → ℝ)))
      (mem_univ ((0 : ℝ), fun l => 2 * Real.pi * (fullTurns ψ y l : ℝ)))
      (mem_univ ((0 : ℝ), fun l => polarAngle (y.1 l) + ψ ‖y.1 l‖))
    have h3 := RadialData.segWord_periodic Q (R := R) 0 0 0 φ' (fullTurns ψ y)
    have e1 : (fun l => (0 : Fin n → ℝ) l + 2 * Real.pi * (fullTurns ψ y l : ℝ)) =
        fun l => 2 * Real.pi * (fullTurns ψ y l : ℝ) := by funext l; simp
    have e2 : (fun l => φ' l + 2 * Real.pi * (fullTurns ψ y l : ℝ)) =
        fun l => polarAngle (y.1 l) + ψ ‖y.1 l‖ := by
      funext l; exact reduceAngle_fullTurns ψ y l
    rw [e1, e2] at h3
    have h4 := segWord_symm Q hU hPc (mem_univ ((0 : ℝ), φ')) (mem_univ ((0 : ℝ), (0 : Fin n → ℝ)))
    rw [← h1, ← h2, h3, h4, mul_assoc]
  rw [hdec]
  refine val_sandwich Q _ _ _ ?_ ?_
  · exact rot_back Q y hy hr' hw hM1 hτ hE y.1 hl hl (fun _ => rfl)
      _ (fun l => reduceAngle_nonneg _)
      (fun l => (reduceAngle_lt _).le) (fun l => polarAngle_spec _)
  · exact rot_back Q y hy hr' hw hM1 hτ hE ((twist ψ h).onConfig y).1 hl' hl
      (fun l => twistMap_norm ψ _) φ'
      (fun l => reduceAngle_nonneg _) (fun l => (reduceAngle_lt _).le) (fun l => by
        have e1 : ((twist ψ h).onConfig y).1 l = twistMap ψ (y.1 l) := rfl
        rw [e1, twistMap_norm]; exact twistMap_reduceAngle ψ _)

section ranks

variable (y : Config (Fin n)) (hy : GeneralPosition y) {r' : ℝ} (hr' : r' ≤ 1)

private lemma radialData_inj : Function.Injective (radialData y hy r' hr').ρ := fun l l' h =>
    hy.nrm l l' h

open scoped Classical in
private lemma radialData_len : (RadialData.innerList (radialData y hy r' hr')).length =
    (Finset.univ.filter (fun l => ‖y.1 l‖ < r')).card := by
  rw [RadialData.innerList_length]; rfl

open scoped Classical in
private lemma radialData_rank {x : ℝ} (hx : x ≤ r')
    {q : ℕ} (hq : q < (RadialData.innerList (radialData y hy r' hr')).length) :
    ((Finset.univ.filter (fun l => ‖y.1 l‖ < x)).card ≤ q ↔
      x ≤ ‖y.1 (RadialData.innerList (radialData y hy r' hr'))[q]‖) := by
  have h := RadialData.rank_iff (radialData_inj y hy hr') hq x
  have h1 : (Finset.univ.filter (fun l => ‖y.1 l‖ < x)) = (Finset.univ.filter (fun l =>
      (radialData y hy r' hr').Inside l ∧ (radialData y hy r' hr').ρ l < x)) := by
    refine Finset.filter_congr (fun l _ => ?_)
    exact ⟨fun h1 => ⟨h1.trans_le hx, h1⟩, fun h1 => h1.2⟩
  rw [h1]
  exact h

private lemma radialData_in {q : ℕ}
    (hq : q < (RadialData.innerList (radialData y hy r' hr')).length) :
    ‖y.1 (RadialData.innerList (radialData y hy r' hr'))[q]‖ < r' :=
      RadialData.mem_innerList.1 (List.getElem_mem hq)

open scoped Classical in
private lemma radialData_leftCount : RadialData.leftCount (radialData y hy r' hr') +
    (Finset.univ.filter (fun l => ‖y.1 l‖ < r')).card ≤ n := by
  rw [RadialData.leftCount, ← Finset.card_union_of_disjoint]
  · refine (Finset.card_le_univ _).trans ?_
    simp
  · rw [Finset.disjoint_filter]
    intro l _ h1 h2
    exact h1.1 h2

end ranks

/-- Value of the full turns in terms of Jucys-Murphy elements. -/
private lemma turns_val (y : Config (Fin n)) (hy : GeneralPosition y) {r' : ℝ} (hr' : r' ≤ 1)
    (j : Fin n → ℤ)
    (hj : ∀ l, r' ≤ ‖y.1 l‖ → j l = 0) {N1 : ℕ}
    (hN1 : (RadialData.innerList (radialData y hy r' hr')).length = N1) :
    |Q.val (segWord Q (radialData y hy r' hr').P (0, 0) (0, fun l => 2 * Real.pi * j l)) -
      Q.val (loopProd Q.s (RadialData.leftCount (radialData y hy r' hr'))
        (RadialData.rankExp (radialData y hy r' hr') j) N1)| ≤ 4 * C := by
  rw [turns_conj, RadialData.turns_eq Q (radialData_inj y hy hr')
    j (fun l hl => hj l (not_lt.1 hl)), hN1]
  exact val_conj Q _ _

open scoped Classical in
/-- One turn of the ring, in terms of Jucys-Murphy elements. -/
private lemma ring_val (y : Config (Fin n)) (hy : GeneralPosition y) {r r' : ℝ} (hr2 : r ≤ r')
    (hr' : r' ≤ 1)
    {w : ℝ} (hw : 0 < w) {M1 E1 : ℕ} (hM1 : 0 < M1) (hτ : 2 * Real.pi / M1 < w / 4)
    (hl : LightStrips y.1 w M1 E1) {k M : ℕ}
    (hk : (Finset.univ.filter (fun l => ‖y.1 l‖ < r)).card = k)
    (hN1 : (Finset.univ.filter (fun l => ‖y.1 l‖ < r')).card = k + M) (hring : M + 2 * E1 ≤ K) :
    |Q.val (loopTail Q.s (RadialData.leftCount (radialData y hy r' hr')) (fun _ => 1) k M)| ≤
      C + M1 * (C + 3 * C) + 4 * C := by
  set rg : Finset (Fin n) := Finset.univ.filter (fun l => r ≤ ‖y.1 l‖ ∧ ‖y.1 l‖ < r') with hrg
  have hrgc : rg.card = M := by
    have h1 : rg = (Finset.univ.filter (fun l => ‖y.1 l‖ < r')) \
        (Finset.univ.filter (fun l => ‖y.1 l‖ < r)) := by
      ext l
      simp only [hrg, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff, not_lt]
      exact and_comm
    rw [h1, Finset.card_sdiff_of_subset, hk, hN1]
    · omega
    · exact Finset.monotone_filter_right _ (fun l _ h1 => lt_of_lt_of_le h1 hr2)
  set jr : Fin n → ℤ := fun l => if l ∈ rg then 1 else 0 with hjr
  have hjr0 : ∀ l, r' ≤ ‖y.1 l‖ → jr l = 0 := by
    intro l hl
    simp only [hjr]
    rw [ite_eq_right]
    intro h1
    exact absurd (Finset.mem_filter.1 h1).2.2 (not_lt.2 hl)
  have h1 := rot_ring Q y hy hr' hw hM1 hτ rg (by rw [hrgc]; exact hring) hl
  have e1 : (fun l => if l ∈ rg then 2 * Real.pi else 0) =
      fun l => 2 * Real.pi * ((jr l : ℤ) : ℝ) := by
    funext l
    simp only [hjr]
    split_ifs <;> simp
  rw [e1] at h1
  have hlen := (radialData_len y hy hr').trans hN1
  have h2 := turns_val Q y hy hr' jr hjr0 hlen
  have h3 : loopProd Q.s (RadialData.leftCount (radialData y hy r' hr'))
    (RadialData.rankExp (radialData y hy r' hr') jr) (k + M) =
      loopTail Q.s (RadialData.leftCount (radialData y hy r' hr')) (fun _ => 1) k M := by
    rw [loopProd_add, loopProd_stop (k := 0) _ _ (Nat.zero_le k)]
    · rw [show loopProd Q.s (RadialData.leftCount (radialData y hy r' hr'))
        (RadialData.rankExp (radialData y hy r' hr') jr) 0 = 1 from rfl,
        one_mul, loopTail, loopTail]
      congr 1
      refine List.map_congr_left (fun q hq => ?_)
      rw [List.mem_range] at hq
      have hq' : k + q < (RadialData.innerList (radialData y hy r' hr')).length := by omega
      have h3 : jr (RadialData.innerList (radialData y hy r' hr'))[k + q] = 1 := by
        simp only [hjr]
        rw [ite_eq_left]
        refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_, radialData_in y hy hr' hq'⟩
        exact (radialData_rank y hy hr' hr2 hq').1 (by omega)
      rw [RadialData.rankExp, dite_eq_left hq', h3]
    · intro q _ hq
      have hq' : q < (RadialData.innerList (radialData y hy r' hr')).length := by omega
      rw [RadialData.rankExp, dite_eq_left hq']
      simp only [hjr]
      rw [ite_eq_right]
      intro h3
      have h4 := (radialData_rank y hy hr' hr2 hq').2 (Finset.mem_filter.1 h3).2.1
      omega
  rw [h3] at h2
  rw [abs_le] at *
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]

private lemma fullTurns_out {ψ : ℝ → ℝ} (y : Config (Fin n)) {r' : ℝ} (hψ0 : ∀ ρ, r' ≤ ρ → ψ ρ = 0)
    (l : Fin n)
    (hl : r' ≤ ‖y.1 l‖) : fullTurns ψ y l = 0 := by
  have hpi : 0 < 2 * Real.pi := by positivity
  rw [fullTurns, hψ0 _ hl, add_zero, Int.floor_eq_zero_iff]
  exact ⟨div_nonneg (reduceAngle_nonneg _) hpi.le, (div_lt_one hpi).2 (reduceAngle_lt _)⟩

private lemma fullTurns_core {ψ : ℝ → ℝ} (y : Config (Fin n)) {T : ℤ} (l : Fin n)
    (hl : ψ ‖y.1 l‖ = 2 * Real.pi * T) : fullTurns ψ y l = T := by
  have hpi : 0 < 2 * Real.pi := by positivity
  rw [fullTurns, hl, Int.floor_eq_iff]
  have e1 : (polarAngle (y.1 l) + 2 * Real.pi * T) / (2 * Real.pi) = polarAngle (y.1 l)
    / (2 * Real.pi) + T := by
    field_simp
  rw [e1]
  have h4 : 0 ≤ polarAngle (y.1 l) / (2 * Real.pi) := div_nonneg (reduceAngle_nonneg _) hpi.le
  have h5 : polarAngle (y.1 l) / (2 * Real.pi) < 1 := (div_lt_one hpi).2 (reduceAngle_lt _)
  constructor <;> linarith

open scoped Classical in
/-- Lower bound for the value of a twist on a configuration in general position. -/
private theorem twist_bound_of_config {ψ : ℝ → ℝ} (h : TwistProfile ψ) (y : Config (Fin n))
    (hy : GeneralPosition y) {r_in r r' : ℝ}
    (hr1 : r_in ≤ r) (hr2 : r ≤ r') (hr' : r' ≤ 1) (T : ℤ) (hψ0 : ∀ ρ, r' ≤ ρ → ψ ρ = 0)
    (hψ1 : ∀ ρ, r_in ≤ ρ → ρ < r → ψ ρ = 2 * Real.pi * T)
    (hψ2 : ∀ ρ, r ≤ ρ → ρ < r' → ∃ η ∈ Icc (0 : ℝ) 1, ψ ρ = 2 * Real.pi * T * η)
    {w : ℝ} (hw : 0 < w) {M1 E1 : ℕ} (hM1 : 0 < M1) (hτ : 2 * Real.pi / M1 < w / 4)
    (hl : LightStrips y.1 w M1 E1) (hl' : LightStrips ((twist ψ h).onConfig y).1 w M1 E1)
      (hE : 3 * E1 ≤ K)
    {kin k M : ℕ} (hkin : (Finset.univ.filter (fun l => ‖y.1 l‖ < r_in)).card = kin)
    (hk : (Finset.univ.filter (fun l => ‖y.1 l‖ < r)).card = k)
    (hN1 : (Finset.univ.filter (fun l => ‖y.1 l‖ < r')).card = k + M)
    (hM : 0 < M) (hring : M + 2 * E1 ≤ K) (hkinK : kin ≤ K) (hN1K : k + M ≤ 2 * K)
    (hk2 : 2 ≤ k) (hkθ1 : 1 < k * θ) (hkθ : ∀ m : ℤ, 0.3 ≤ |k * θ - m|)
    (hMθ : (M : ℝ) * θ ≤ 0.1)
    (hbig : (C + M1 * (C + 3 * C) + 4 * C) + C < (M : ℝ) * Real.pi) :
    (|T| : ℝ) ≤ |Q.val (isotopyWord Q (twist ψ h) y)| + 2 * (C + M1 * (C + 3 * C)) + 13 * C := by
  have h1 := isotopyWord_dec Q h y hy hr' hψ0 hw hM1 hτ hl hl' hE
  have hlen := (radialData_len y hy hr').trans hN1
  have h2 := turns_val Q y hy hr' (fullTurns ψ y) (fullTurns_out y hψ0) hlen
  have h3 := ring_val Q y hy hr2 hr' hw hM1 hτ hl hk hN1 hring
  have hpn := radialData_leftCount y hy hr'
  rw [hN1] at hpn
  have hev := Q.eval (RadialData.leftCount (radialData y hy r' hr'))
    k M kin hM ?_ hpn hkinK hN1K hk2 hkθ1 _ h3 hbig hkθ
    hMθ T (RadialData.rankExp (radialData y hy r' hr') (fullTurns ψ y)) ?_ ?_
  · have h4 := abs_le.1 h1
    have h5 := abs_le.1 h2
    have h6 := abs_le.1 (le_refl |Q.val (isotopyWord Q (twist ψ h) y)|)
    have h7 : |Q.val (loopProd Q.s (RadialData.leftCount (radialData y hy r' hr'))
      (RadialData.rankExp (radialData y hy r' hr') (fullTurns ψ y))
        (k + M))| ≤ |Q.val (isotopyWord Q (twist ψ h) y)| + 2 * (C + M1 * (C + 3 * C)) + 8 * C := by
      rw [abs_le]
      constructor <;> linarith [h4.1, h4.2, h5.1, h5.2, h6.1, h6.2]
    linarith
  · rw [← hkin, ← hk]
    exact Finset.card_le_card
      (Finset.monotone_filter_right _ (fun l _ h1 => lt_of_lt_of_le h1 hr1))
  · intro q hq1 hq2
    have hq' : q < (RadialData.innerList (radialData y hy r' hr')).length := by omega
    have h1 := (radialData_rank y hy hr' (hr1.trans hr2) hq').1 (by omega)
    have h2 : ‖y.1 (RadialData.innerList (radialData y hy r' hr'))[q]‖ < r := by
      by_contra hcon
      have := (radialData_rank y hy hr' hr2 hq').2 (not_lt.1 hcon)
      omega
    rw [RadialData.rankExp, dite_eq_left hq']
    exact fullTurns_core y _ (hψ1 _ h1 h2)
  · intro q hq1 hq2
    have hq' : q < (RadialData.innerList (radialData y hy r' hr')).length := by omega
    have h1 := (radialData_rank y hy hr' hr2 hq').1 (by omega)
    obtain ⟨η, hη, h2⟩ := hψ2 _ h1 (radialData_in y hy hr' hq')
    rw [RadialData.rankExp, dite_eq_left hq', fullTurns, h2]
    exact floor_bound (reduceAngle_nonneg _) (reduceAngle_lt _) hη

end

/-! ### Area -/

section

open Set MeasureTheory ProbabilityTheory

/-- The closed unit disc. -/
private noncomputable abbrev cDisc : Set ℂ := Metric.closedBall (0 : ℂ) 1

/-- Normalised area on the unit disc. -/
private noncomputable def discArea : Measure ℂ := volume[|cDisc]

private lemma vol_cDisc : volume cDisc = ENNReal.ofReal Real.pi := by
  rw [cDisc, Complex.volume_closedBall]
  simp [ENNReal.ofReal, Real.toNNReal_of_nonneg Real.pi_pos.le, NNReal.pi]
  rfl

private lemma vol_cDisc_ne : volume cDisc ≠ 0 := by
  rw [vol_cDisc]; simp [Real.pi_pos]

private lemma vol_cDisc_ne_top : volume cDisc ≠ ⊤ := by
  rw [vol_cDisc]; exact ENNReal.ofReal_ne_top

private instance instIsProbabilityMeasureDiscArea : IsProbabilityMeasure discArea :=
    cond_isProbabilityMeasure_of_finite vol_cDisc_ne vol_cDisc_ne_top

private lemma discArea_apply (A : Set ℂ) : discArea A = (volume cDisc)⁻¹ * volume (cDisc ∩ A) :=
  cond_apply Metric.isClosed_closedBall.measurableSet _ _

private lemma discArea_real (A : Set ℂ) : discArea.real A = volume.real (cDisc ∩ A) / Real.pi := by
  rw [Measure.real, discArea_apply, ENNReal.toReal_mul, ENNReal.toReal_inv, vol_cDisc,
    ENNReal.toReal_ofReal Real.pi_pos.le, Measure.real]
  ring

private lemma discArea_null {A : Set ℂ} (h : volume A = 0) : discArea A = 0 := by
  rw [discArea_apply, measure_mono_null inter_subset_right h, mul_zero]

/-- Invariance of `discArea`. -/
private lemma discArea_preimage {f : ℂ → ℂ} (hf : MeasurePreserving f volume volume)
    (hD : f ⁻¹' cDisc = cDisc)
    {A : Set ℂ} (hA : MeasurableSet A) : discArea (f ⁻¹' A) = discArea A := by
  rw [discArea_apply, discArea_apply]
  congr 1
  conv_lhs => rw [← hD, ← preimage_inter]
  exact hf.measure_preimage
    (Metric.isClosed_closedBall.measurableSet.inter hA).nullMeasurableSet

private lemma discArea_real_preimage {f : ℂ → ℂ} (hf : MeasurePreserving f volume volume)
    (hD : f ⁻¹' cDisc = cDisc)
    {A : Set ℂ} (hA : MeasurableSet A) : discArea.real (f ⁻¹' A) = discArea.real A := by
  rw [Measure.real, discArea_preimage hf hD hA, Measure.real]

private lemma discArea_ball {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) : discArea.real {z | ‖z‖ < x} =
    x ^ 2 := by
  have e : cDisc ∩ {z : ℂ | ‖z‖ < x} = Metric.ball 0 x := by
    ext z
    simp only [mem_inter_iff, Metric.mem_closedBall, dist_zero_right, mem_ofPred_eq,
      Metric.mem_ball]
    exact ⟨fun h => h.2, fun h => ⟨h.le.trans h1, h⟩⟩
  rw [discArea_real, e, Measure.real, Complex.volume_ball, ENNReal.toReal_mul, ENNReal.toReal_pow,
    ENNReal.toReal_ofReal h0]
  simp only [ENNReal.coe_toReal, NNReal.coe_real_pi]
  have := Real.pi_pos
  field_simp

private lemma vol_closedBall_real {x : ℝ} (h0 : 0 ≤ x) :
    volume.real (Metric.closedBall (0 : ℂ) x) = x ^ 2 * Real.pi := by
  rw [Measure.real, Complex.volume_closedBall, ENNReal.toReal_mul, ENNReal.toReal_pow,
    ENNReal.toReal_ofReal h0]
  simp

private lemma vol_ball_real {x : ℝ} (h0 : 0 ≤ x) :
    volume.real (Metric.ball (0 : ℂ) x) = x ^ 2 * Real.pi := by
  rw [Measure.real, Complex.volume_ball, ENNReal.toReal_mul, ENNReal.toReal_pow,
    ENNReal.toReal_ofReal h0]
  simp

/-- Annuli of small width have small area. -/
private lemma discArea_ann {x w : ℝ} (hw : 0 < w) (hw1 : w ≤ 1) :
    discArea.real {z | ‖z‖ ∈ Icc x (x + 3 * w)} ≤ 15 * w := by
  have hpi := Real.pi_pos
  rw [discArea_real, div_le_iff₀ hpi]
  rcases le_or_gt x 0 with hx | hx
  · have hsub : cDisc ∩ {z : ℂ | ‖z‖ ∈ Icc x (x + 3 * w)} ⊆ Metric.closedBall 0 (3 * w) := by
      rintro z ⟨-, hz⟩
      rw [Metric.mem_closedBall, dist_zero_right]
      have := hz.2
      linarith
    refine (measureReal_mono hsub measure_closedBall_lt_top.ne).trans ?_
    rw [vol_closedBall_real (by positivity)]
    have h1 : (3 * w) ^ 2 ≤ 15 * w := by nlinarith
    exact mul_le_mul_of_nonneg_right h1 hpi.le
  · rcases le_or_gt x 1 with hx1 | hx1
    · have hsub : cDisc ∩ {z : ℂ | ‖z‖ ∈ Icc x (x + 3 * w)} ⊆
          Metric.closedBall 0 (x + 3 * w) \ Metric.ball 0 x := by
        rintro z ⟨-, hz⟩
        refine ⟨?_, ?_⟩
        · rw [Metric.mem_closedBall, dist_zero_right]; exact hz.2
        · rw [Metric.mem_ball, dist_zero_right, not_lt]; exact hz.1
      refine (measureReal_mono hsub
        ((measure_mono sdiff_subset).trans_lt measure_closedBall_lt_top).ne).trans ?_
      rw [measureReal_sdiff (Metric.ball_subset_closedBall.trans
        (Metric.closedBall_subset_closedBall (by linarith))) Metric.isOpen_ball.measurableSet
        measure_closedBall_lt_top.ne, vol_closedBall_real (by positivity), vol_ball_real hx.le]
      nlinarith [mul_pos hw hpi, mul_pos hx hw]
    · have hsub : cDisc ∩ {z : ℂ | ‖z‖ ∈ Icc x (x + 3 * w)} = ∅ := by
        rw [eq_empty_iff_forall_notMem]
        rintro z ⟨h1, h2⟩
        rw [Metric.mem_closedBall, dist_zero_right] at h1
        linarith [h2.1]
      rw [hsub]
      simp only [measureReal_empty]
      positivity

private lemma vol_rect (a b c d : ℝ) (hab : a ≤ b) (hcd : c ≤ d) :
    volume.real {z : ℂ | z.re ∈ Icc a b ∧ z.im ∈ Icc c d} = (b - a) * (d - c) := by
  have h := Complex.volume_preserving_equiv_real_prod.measure_preimage
    (s := Icc a b ×ˢ Icc c d) (measurableSet_Icc.prod measurableSet_Icc).nullMeasurableSet
  have e : (Complex.measurableEquivRealProd ⁻¹' (Icc a b ×ˢ Icc c d)) =
      {z : ℂ | z.re ∈ Icc a b ∧ z.im ∈ Icc c d} := rfl
  rw [e] at h
  rw [Measure.real, h, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc, Real.volume_Icc,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (by linarith), ENNReal.toReal_ofReal (by linarith)]

/-- Vertical strips of small width have small area. -/
private lemma discArea_strip {x w : ℝ} (hw : 0 < w) : discArea.real {z | z.re ∈ Icc x (x + 3 * w)} ≤
    15 * w := by
  have hpi := Real.pi_gt_three
  rw [discArea_real, div_le_iff₀ (by linarith)]
  have hsub : cDisc ∩ {z : ℂ | z.re ∈ Icc x (x + 3 * w)} ⊆
      {z : ℂ | z.re ∈ Icc x (x + 3 * w) ∧ z.im ∈ Icc (-1 : ℝ) 1} := by
    rintro z ⟨h1, h2⟩
    rw [Metric.mem_closedBall, dist_zero_right] at h1
    exact ⟨h2, abs_le.1 ((Complex.abs_im_le_norm z).trans h1)⟩
  have h1 := vol_rect x (x + 3 * w) (-1) 1 (by linarith) (by norm_num)
  have hne : volume {z : ℂ | z.re ∈ Icc x (x + 3 * w) ∧ z.im ∈ Icc (-1 : ℝ) 1} ≠ ⊤ := by
    intro h
    have h2 : volume.real {z : ℂ | z.re ∈ Icc x (x + 3 * w) ∧ z.im ∈ Icc (-1 : ℝ) 1} = 0 := by
      rw [Measure.real, h]; rfl
    rw [h1] at h2
    nlinarith
  refine (measureReal_mono hsub hne).trans ?_
  rw [h1]
  nlinarith

/-- Multiplication by a number of modulus one. -/
private lemma rot_pre (β : ℝ) :
    MeasurePreserving (fun z : ℂ => z * Complex.exp ((β : ℂ) * Complex.I))
    volume volume ∧ (fun z : ℂ => z * Complex.exp ((β : ℂ) * Complex.I)) ⁻¹' cDisc = cDisc := by
  constructor
  · have h := (rotation (Circle.exp β)).measurePreserving
    have e : (fun z : ℂ => z * Complex.exp ((β : ℂ) * Complex.I)) = rotation (Circle.exp β) := by
      funext z
      rw [rotation_apply, Circle.coe_exp, mul_comm]
    rw [e]
    exact h
  · ext z
    simp only [mem_preimage, Metric.mem_closedBall, dist_zero_right, norm_mul,
      Complex.norm_exp_ofReal_mul_I, mul_one]

/-- Area preserving. -/
private def AreaPreserving (a : DiscHomeo) : Prop := MeasurePreserving a.f volume volume

private lemma AreaPreserving.one : AreaPreserving 1 := MeasurePreserving.id _

private lemma AreaPreserving.mul {a b : DiscHomeo} (ha : AreaPreserving a) (hb : AreaPreserving b) :
    AreaPreserving (a * b) := by
  have h1 : MeasurePreserving a.f volume volume := ha
  have h2 : MeasurePreserving b.f volume volume := hb
  exact h1.comp h2

private lemma AreaPreserving.inv {a : DiscHomeo} (ha : AreaPreserving a) : AreaPreserving a⁻¹ :=
  MeasurePreserving.symm a.f.toMeasurableEquiv ha

private lemma AreaPreserving.list_prod (L : List DiscHomeo) (h : ∀ a ∈ L, AreaPreserving a) :
    AreaPreserving L.prod := by
  induction L with
  | nil => exact AreaPreserving.one
  | cons a L ih =>
    rw [List.prod_cons]
    exact (h a (by simp)).mul (ih (fun b hb => h b (by simp [hb])))

private lemma DiscHomeo.preimage_cDisc (a : DiscHomeo) : a.f ⁻¹' cDisc = cDisc := by
  ext z
  simp only [mem_preimage, Metric.mem_closedBall, dist_zero_right]
  rcases lt_or_ge ‖z‖ 1 with h | h
  · exact ⟨fun _ => h.le, fun _ => (a.norm_lt h).le⟩
  · rw [a.out z h]

private lemma DiscHomeo.norm_le (a : DiscHomeo) {z : ℂ} (hz : ‖z‖ ≤ 1) : ‖a.f z‖ ≤ 1 := by
  have h : z ∈ a.f ⁻¹' cDisc := by rw [a.preimage_cDisc]; simpa using hz
  simpa using h

/-- Null sets to be avoided. -/
private def badp (p : ℂ) : Set ℂ := {z | ‖z‖ = ‖p‖} ∪ {z | z.im = p.im}

private lemma vol_im (t : ℝ) : volume {z : ℂ | z.im = t} = 0 := by
  have h := Complex.volume_preserving_equiv_real_prod.measure_preimage
    (s := univ ×ˢ {t}) (MeasurableSet.univ.prod (measurableSet_singleton t)).nullMeasurableSet
  have e : (Complex.measurableEquivRealProd ⁻¹' (univ ×ˢ {t})) = {z : ℂ | z.im = t} := by
    ext z
    simp [Complex.measurableEquivRealProd]
  rw [e] at h
  rw [h, Measure.volume_eq_prod, Measure.prod_prod]
  simp

private lemma discArea_badp (p : ℂ) : discArea (badp p) = 0 := by
  apply discArea_null
  refine measure_union_null ?_ (vol_im _)
  have e : {z : ℂ | ‖z‖ = ‖p‖} = Metric.sphere 0 ‖p‖ := by
    ext z; simp
  rw [e]
  exact Measure.addHaar_sphere volume (0 : ℂ) ‖p‖

/-- Points outside the disc and the origin. -/
private noncomputable def bad0 : Set ℂ := {0} ∪ cDiscᶜ

private lemma discArea_bad0 : discArea bad0 = 0 := by
  refine measure_union_null (discArea_null (by simp)) ?_
  rw [discArea_apply]
  simp

/-- Selection of points for a finite family of sets. -/
private theorem select (𝒜 : Set (Set ℂ)) (hf : 𝒜.Finite) (hm : ∀ A ∈ 𝒜, MeasurableSet A) {ε : ℝ}
    (hε : 0 < ε) (N0 : ℕ) : ∃ n : ℕ, N0 ≤ n ∧ 1 ≤ n ∧ ∃ y : Config (Fin n), GeneralPosition y ∧
      (∀ l, ‖y.1 l‖ ≤ 1) ∧
      (∀ A ∈ 𝒜, |((by classical exact (Finset.univ.filter (fun l => y.1 l ∈ A)).card : ℕ) : ℝ) -
        n * discArea.real A| ≤ n * ε) ∧
      ∀ A ∈ 𝒜, ∀ A' ∈ 𝒜, discArea A = discArea A' →
        (by classical exact (Finset.univ.filter (fun l => y.1 l ∈ A)).card : ℕ) =
        (by classical exact (Finset.univ.filter (fun l => y.1 l ∈ A')).card : ℕ) := by
  classical
  have := hf.fintype
  set e := (Fintype.equivFin 𝒜) with he
  obtain ⟨n, h1, h2, y, h3, h4, h5, h6⟩ := selection (μ := discArea)
    (fun i => ((e.symm i : 𝒜) : Set ℂ))
    (fun i => hm _ (e.symm i).2) hε N0 badp discArea_badp bad0 discArea_bad0
  have hdis : ∀ l l', l ≠ l' → ‖y l‖ ≠ ‖y l'‖ ∧ (y l).im ≠ (y l').im := by
    intro l l' hl
    rcases lt_or_gt_of_ne hl with h | h
    · have h7 := h4 l l' h
      simp only [badp, mem_union, mem_ofPred_eq, not_or] at h7
      exact ⟨fun h => h7.1 h.symm, fun h => h7.2 h.symm⟩
    · have h7 := h4 l' l h
      simp only [badp, mem_union, mem_ofPred_eq, not_or] at h7
      exact h7
  have hinj : Function.Injective y := by
    intro l l' h
    by_contra hne
    exact (hdis l l' hne).1 (by rw [h])
  refine ⟨n, h1, h2, ⟨y, hinj⟩, ⟨fun l => ?_, fun l l' h => ?_, fun l l' h => ?_⟩, fun l => ?_,
    fun A hA => ?_, fun A hA A' hA' h => ?_⟩
  · intro h
    exact h3 l (Or.inl h)
  · by_contra hne; exact (hdis l l' hne).1 h
  · by_contra hne; exact (hdis l l' hne).2 h
  · by_contra h
    apply h3 l
    right
    simpa using h
  · have := h5 (e ⟨A, hA⟩)
    simpa using this
  · have := h6 (e ⟨A, hA⟩) (e ⟨A', hA'⟩) (by simpa using h)
    simpa using this

end

/-! ### The number of commutators of a twist -/

section

open Set MeasureTheory

/-- The numerical conditions. Here `X = n r²` and `Y = n (r'² - r²)`. -/
private lemma numerics {X Y : ℝ} (hX : 10000 ≤ X) (hY0 : 0 < Y) (hY1 : Y ≤ X / 20)
    {K E1 kin k N1 : ℕ}
    (hK : K = ⌊0.6 * X⌋₊) (hE1 : E1 = ⌊0.1 * X⌋₊) (hkin : (kin : ℝ) ≤ X / 2 + X / 1000)
    (hk : |(k : ℝ) - X| ≤ X / 1000) (hk' : |(k : ℝ) - X| ≤ Y / 8)
    (hN : |(N1 : ℝ) - (X + Y)| ≤ X / 1000) (hN' : |(N1 : ℝ) - (X + Y)| ≤ Y / 8) :
    3 ≤ K ∧ 3 * E1 ≤ K ∧ kin ≤ K ∧ k < N1 ∧ (N1 - k : ℕ) + 2 * E1 ≤ K ∧ N1 ≤ 2 * K ∧ 2 ≤ k ∧
      1 < k * (1.5 / X) ∧ (∀ m : ℤ, 0.3 ≤ |k * (1.5 / X) - m|) ∧
      ((N1 - k : ℕ) : ℝ) * (1.5 / X) ≤ 0.1 ∧ 3 / 4 * Y ≤ ((N1 - k : ℕ) : ℝ) ∧ 0 < 1.5 / X ∧
      1.5 / X < 1 / 2 ∧ K * (1.5 / X) < 1 ∧ X / 2 ≤ K ∧ E1 ≤ K ∧ 0.1 * X - 1 ≤ E1 := by
  have hXpos : 0 < X := by linarith
  have hK1 : (K : ℝ) ≤ 0.6 * X := by rw [hK]; exact Nat.floor_le (by positivity)
  have hK2 : 0.6 * X - 1 < K := by
    have := Nat.lt_floor_add_one (0.6 * X)
    rw [hK]; linarith
  have hE2 : (E1 : ℝ) ≤ 0.1 * X := by rw [hE1]; exact Nat.floor_le (by positivity)
  have hE3 : 0.1 * X - 1 < E1 := by
    have := Nat.lt_floor_add_one (0.1 * X)
    rw [hE1]; linarith
  rw [abs_le] at hk hk' hN hN'
  have hkN : (k : ℝ) < N1 := by linarith [hk'.2, hN'.1]
  have hkN' : k < N1 := by exact_mod_cast hkN
  have hM : ((N1 - k : ℕ) : ℝ) = N1 - k := by rw [Nat.cast_sub hkN'.le]
  have hq : (k : ℝ) * (1.5 / X) = 1.5 * (k / X) := by ring
  have hq1 : 0.999 ≤ (k : ℝ) / X := by rw [le_div_iff₀ hXpos]; linarith [hk.1]
  have hq2 : (k : ℝ) / X ≤ 1.001 := by rw [div_le_iff₀ hXpos]; linarith [hk.2]
  refine ⟨?_, ?_, ?_, hkN', ?_, ?_, ?_, ?_, ?_, ?_, ?_, by positivity, ?_, ?_, by linarith, ?_,
    hE3.le⟩
  · have : (3 : ℝ) ≤ K := by linarith
    exact_mod_cast this
  · have : (3 : ℝ) * E1 ≤ K := by linarith
    exact_mod_cast this
  · have : (kin : ℝ) ≤ K := by linarith
    exact_mod_cast this
  · have : ((N1 - k : ℕ) : ℝ) + 2 * E1 ≤ K := by rw [hM]; linarith [hN.2, hk.1]
    exact_mod_cast this
  · have : (N1 : ℝ) ≤ 2 * K := by linarith [hN.2]
    exact_mod_cast this
  · have : (2 : ℝ) ≤ k := by linarith [hk.1]
    exact_mod_cast this
  · rw [hq]; linarith
  · intro m
    rw [hq]
    rcases le_or_gt m 1 with h | h
    · have h1 : (m : ℝ) ≤ 1 := by exact_mod_cast h
      rw [le_abs]; left; linarith
    · have h1 : (2 : ℝ) ≤ m := by exact_mod_cast h
      rw [le_abs]; right; linarith
  · rw [hM, mul_div_assoc', div_le_iff₀ hXpos]
    linarith [hN.2, hk.1]
  · rw [hM]; linarith [hN'.1, hk'.2]
  · rw [div_lt_iff₀ hXpos]; linarith
  · rw [mul_div_assoc', div_lt_iff₀ hXpos]; linarith
  · have : (E1 : ℝ) ≤ K := by linarith
    exact_mod_cast this

/-- Uniform continuity for finitely many homeomorphisms. -/
private lemma unif_list (L : List DiscHomeo) {w : ℝ} (hw : 0 < w) : ∃ δ : ℝ, 0 < δ ∧ ∀ a ∈ L,
    ∀ z z' : ℂ,
    ‖z‖ ≤ 1 → ‖z'‖ ≤ 1 → dist z z' < δ → |(a.f z).re - (a.f z').re| < w := by
  induction L with
  | nil => exact ⟨1, one_pos, fun a ha => absurd ha (by simp)⟩
  | cons b L ih =>
    obtain ⟨δ, hδ, h1⟩ := ih
    have hu := (isCompact_closedBall (0 : ℂ) 1).uniformContinuousOn_of_continuous
      b.f.continuous.continuousOn
    obtain ⟨δ', hδ', h2⟩ := Metric.uniformContinuousOn_iff.1 hu w hw
    refine ⟨min δ δ', lt_min hδ hδ', fun a ha z z' hz hz' hd => ?_⟩
    rcases List.mem_cons.1 ha with h3 | h3
    · subst h3
      have h4 := h2 z (by simpa using hz) z' (by simpa using hz') (hd.trans_le (min_le_right _ _))
      rw [dist_eq_norm] at h4
      rw [← Complex.sub_re]
      exact (Complex.abs_re_le_norm _).trans_lt h4
    · exact h1 a h3 z z' hz hz' (hd.trans_le (min_le_left _ _))

private lemma gridCell_dist {h : ℝ} (hh : 0 < h) {z z' : ℂ} (hc : gridCell h z = gridCell h z') :
    dist z z' < 2 * h := by
  have h' : (⌊z.re / h⌋, ⌊z.im / h⌋) = (⌊z'.re / h⌋, ⌊z'.im / h⌋) := hc
  obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h'
  have key : ∀ a b : ℝ, ⌊a / h⌋ = ⌊b / h⌋ → |a - b| < h := by
    intro a b hab
    have h3 := Int.abs_sub_lt_one_of_floor_eq_floor hab
    rw [← sub_div, abs_div, abs_of_pos hh, div_lt_one hh] at h3
    exact h3
  have h3 := key _ _ h1
  have h4 := key _ _ h2
  rw [dist_eq_norm]
  refine (Complex.norm_le_abs_re_add_abs_im _).trans_lt ?_
  rw [Complex.sub_re, Complex.sub_im]
  linarith

/-- Every interval of length `2 w` that meets `[-1, 1]` is contained in one of finitely many
intervals of length `3 w`. -/
private lemma grid_interval {w : ℝ} (hw : 0 < w) {J : ℕ} (hJ : 1 / w + 3 ≤ J) (x t : ℝ)
    (ht : |t| ≤ 1)
    (hxt : t ∈ Icc x (x + 2 * w)) : ⌊x / w⌋ ∈ Finset.Icc (-(J : ℤ)) J ∧
      Icc x (x + 2 * w) ⊆ Icc (⌊x / w⌋ * w) (⌊x / w⌋ * w + 3 * w) := by
  have h1 := Int.floor_le (x / w)
  have h2 := Int.lt_floor_add_one (x / w)
  rw [le_div_iff₀ hw] at h1
  rw [div_lt_iff₀ hw] at h2
  rw [abs_le] at ht
  have h3 : (J : ℝ) * w ≥ 1 + 3 * w := by
    have := mul_le_mul_of_nonneg_right hJ hw.le
    have e : (1 / w + 3) * w = 1 + 3 * w := by field_simp
    linarith
  refine ⟨Finset.mem_Icc.2 ⟨?_, ?_⟩, fun s hs => ⟨h1.trans hs.1, by linarith [hs.2]⟩⟩
  · have : (-(J : ℝ)) * w < (⌊x / w⌋ + 1) * w := by linarith [hxt.2, ht.1]
    have h4 := lt_of_mul_lt_mul_right this hw.le
    have h5 : -(J : ℤ) < ⌊x / w⌋ + 1 := by exact_mod_cast h4
    omega
  · have : (⌊x / w⌋ : ℝ) * w ≤ J * w := by linarith [hxt.1, ht.2]
    have h4 := le_of_mul_le_mul_right this hw
    exact_mod_cast h4

end

section

open Set MeasureTheory

variable {n : ℕ}

open scoped Classical in
private lemma light_of_grid {w : ℝ} (hw : 0 < w) {J : ℕ} (hJ : 1 / w + 3 ≤ J) (f : Fin n → ℝ)
    (hf : ∀ l, |f l| ≤ 1) {E1 : ℕ} (h : ∀ j ∈ Finset.Icc (-(J : ℤ)) J,
      (Finset.univ.filter (fun l => f l ∈ Icc (j * w) (j * w + 3 * w))).card ≤ E1) (x : ℝ) :
    (Finset.univ.filter (fun l => f l ∈ Icc x (x + 2 * w))).card ≤ E1 := by
  rcases (Finset.univ.filter (fun l => f l ∈ Icc x (x + 2 * w))).eq_empty_or_nonempty with h1 | h1
  · rw [h1]; simp
  · obtain ⟨l, hl⟩ := h1
    obtain ⟨h2, h3⟩ := grid_interval hw hJ x (f l) (hf l) (Finset.mem_filter.1 hl).2
    refine (Finset.card_le_card ?_).trans (h _ h2)
    exact Finset.monotone_filter_right _ (fun l _ hl => h3 hl)

private lemma gridCell_range {h : ℝ} (hh : 0 < h) {J : ℕ} (hJ : 1 / h + 1 ≤ J)
    {z : ℂ} (hz : ‖z‖ ≤ 1) :
    ⌊z.re / h⌋ ∈ Finset.Icc (-(J : ℤ)) J ∧ ⌊z.im / h⌋ ∈ Finset.Icc (-(J : ℤ)) J := by
  have key : ∀ t : ℝ, |t| ≤ 1 → ⌊t / h⌋ ∈ Finset.Icc (-(J : ℤ)) J := by
    intro t ht
    rw [abs_le] at ht
    have h1 := Int.floor_le (t / h)
    have h2 := Int.lt_floor_add_one (t / h)
    have h3 : t / h ≤ 1 / h := by gcongr; exact ht.2
    have h4 : -(1 / h) ≤ t / h := by rw [← neg_div]; gcongr; exact ht.1
    refine Finset.mem_Icc.2 ⟨?_, ?_⟩
    · have : (-(J : ℝ)) < ⌊t / h⌋ + 1 := by linarith
      have h5 : -(J : ℤ) < ⌊t / h⌋ + 1 := by exact_mod_cast this
      omega
    · have : (⌊t / h⌋ : ℝ) ≤ J := by linarith
      exact_mod_cast this
  exact ⟨key _ ((Complex.abs_re_le_norm z).trans hz), key _ ((Complex.abs_im_le_norm z).trans hz)⟩

private lemma gridCell_meas (h : ℝ) (q : ℤ ×ₗ ℤ) : MeasurableSet {z : ℂ | gridCell h z = q} := by
  have e : {z : ℂ | gridCell h z = q} =
      {z : ℂ | ⌊z.re / h⌋ = (ofLex q).1} ∩ {z : ℂ | ⌊z.im / h⌋ = (ofLex q).2} := by
    ext z
    simp only [mem_ofPred_eq, mem_inter_iff]
    exact Prod.ext_iff
  rw [e]
  have h1 : Measurable fun z : ℂ => ⌊z.re / h⌋ :=
    Int.measurable_floor.comp (Complex.measurable_re.div_const h)
  have h2 : Measurable fun z : ℂ => ⌊z.im / h⌋ :=
    Int.measurable_floor.comp (Complex.measurable_im.div_const h)
  exact (h1 (measurableSet_singleton _)).inter (h2 (measurableSet_singleton _))

open scoped Classical in
/-- The configuration used for the lower bound. -/
private lemma select5 (g : DiscHomeo) (hg : AreaPreserving g) (L : List DiscHomeo)
    (hL : ∀ a ∈ L, AreaPreserving a) (U : Set DiscHomeo) (hU : U.Finite)
    (hUA : ∀ u ∈ U, AreaPreserving u) (S : Set ℝ) (hS : S.Finite) (hS1 : ∀ x ∈ S, 0 ≤ x ∧ x ≤ 1)
      {w : ℝ}
    (hw : 0 < w) (hw1 : w ≤ 1) (M1 J Jc : ℕ) (hh : ℝ) {ε : ℝ} (hε : 0 < ε) (N0 : ℕ) :
    ∃ n : ℕ, N0 ≤ n ∧ 1 ≤ n ∧ ∃ y : Config (Fin n), GeneralPosition y ∧ (∀ l, ‖y.1 l‖ ≤ 1) ∧
      (∀ x ∈ S, |((Finset.univ.filter (fun l => ‖y.1 l‖ < x)).card : ℝ) - n * x ^ 2| ≤ n * ε) ∧
      (∀ i < M1, ∀ j ∈ Finset.Icc (-(J : ℤ)) J, ((Finset.univ.filter (fun l =>
        (y.1 l * Complex.exp ((-(2 * Real.pi / M1 * i) : ℝ) * Complex.I)).re ∈
          Icc (j * w) (j * w + 3 * w))).card : ℝ) ≤ n * (15 * w) + n * ε) ∧
      (∀ i < M1, ∀ j ∈ Finset.Icc (-(J : ℤ)) J, ((Finset.univ.filter (fun l =>
        (g.f (y.1 l) * Complex.exp ((-(2 * Real.pi / M1 * i) : ℝ) * Complex.I)).re ∈
          Icc (j * w) (j * w + 3 * w))).card : ℝ) ≤ n * (15 * w) + n * ε) ∧
      (∀ j ∈ Finset.Icc (-(J : ℤ)) J, ((Finset.univ.filter (fun l =>
        ‖y.1 l‖ ∈ Icc (j * w) (j * w + 3 * w))).card : ℝ) ≤ n * (15 * w) + n * ε) ∧
      (∀ a ∈ L, ∀ j ∈ Finset.Icc (-(J : ℤ)) J, ((Finset.univ.filter (fun l =>
        (a.f (y.1 l)).re ∈ Icc (j * w) (j * w + 3 * w))).card : ℝ) ≤ n * (15 * w) + n * ε) ∧
      (∀ u ∈ U, ∀ p ∈ Finset.Icc (-(Jc : ℤ)) Jc, ∀ q ∈ Finset.Icc (-(Jc : ℤ)) Jc,
        (Finset.univ.filter (fun l => gridCell hh (y.1 l) = toLex (p, q))).card =
        (Finset.univ.filter (fun l => gridCell hh (u.f (y.1 l)) = toLex (p, q))).card) := by
  -- the sets
  set rt : ℕ → ℂ → ℂ := fun i z => z * Complex.exp ((-(2 * Real.pi / M1 * i) : ℝ) * Complex.I)
    with hrt
  set sp : ℤ → Set ℂ := fun j => {z | z.re ∈ Icc (j * w) (j * w + 3 * w)} with hsp
  set A1 : Set (Set ℂ) := (fun x : ℝ => {z : ℂ | ‖z‖ < x}) '' S with hA1
  set A2 : Set (Set ℂ) := (fun p : ℕ × ℤ => rt p.1 ⁻¹' sp p.2) ''
    (Iio M1 ×ˢ (Finset.Icc (-(J : ℤ)) J : Set ℤ)) with hA2
  set A2' : Set (Set ℂ) := (fun p : ℕ × ℤ => g.f ⁻¹' (rt p.1 ⁻¹' sp p.2)) ''
    (Iio M1 ×ˢ (Finset.Icc (-(J : ℤ)) J : Set ℤ)) with hA2'
  set A3 : Set (Set ℂ) := (fun j : ℤ => {z : ℂ | ‖z‖ ∈ Icc (j * w) (j * w + 3 * w)}) ''
    (Finset.Icc (-(J : ℤ)) J : Set ℤ) with hA3
  set A4 : Set (Set ℂ) := (fun p : DiscHomeo × ℤ => p.1.f ⁻¹' sp p.2) ''
    ({a | a ∈ L} ×ˢ (Finset.Icc (-(J : ℤ)) J : Set ℤ)) with hA4
  set A5 : Set (Set ℂ) := (fun p : DiscHomeo × (ℤ × ℤ) => p.1.f ⁻¹' {z | gridCell hh z = toLex p.2})
    ''
    ((insert 1 U) ×ˢ ((Finset.Icc (-(Jc : ℤ)) Jc ×ˢ Finset.Icc (-(Jc : ℤ)) Jc : Finset (ℤ × ℤ)) :
      Set (ℤ × ℤ))) with hA5
  have hspm : ∀ j, MeasurableSet (sp j) := fun j => Complex.measurable_re measurableSet_Icc
  have hrtm : ∀ i, Measurable (rt i) := fun i => measurable_id.mul_const _
  have hgm : ∀ u : DiscHomeo, Measurable u.f := fun u => u.f.continuous.measurable
  have hfin : (A1 ∪ (A2 ∪ (A2' ∪ (A3 ∪ (A4 ∪ A5))))).Finite := by
    refine (hS.image _).union (((finite_Iio M1).prod (Finset.finite_toSet _)).image _ |>.union
      ((((finite_Iio M1).prod (Finset.finite_toSet _)).image _).union
      (((Finset.finite_toSet _).image _).union ((((List.finite_toSet L).prod
      (Finset.finite_toSet _)).image _).union (((hU.insert 1).prod
        (Finset.finite_toSet _)).image _)))))
  have hmeas : ∀ A ∈ (A1 ∪ (A2 ∪ (A2' ∪ (A3 ∪ (A4 ∪ A5))))), MeasurableSet A := by
    rintro A (h | h | h | h | h | h)
    · obtain ⟨x, _, rfl⟩ := h
      exact measurableSet_lt measurable_norm measurable_const
    · obtain ⟨p, _, rfl⟩ := h
      exact hrtm _ (hspm _)
    · obtain ⟨p, _, rfl⟩ := h
      exact hgm _ (hrtm _ (hspm _))
    · obtain ⟨p, _, rfl⟩ := h
      exact measurable_norm measurableSet_Icc
    · obtain ⟨p, _, rfl⟩ := h
      exact hgm _ (hspm _)
    · obtain ⟨p, _, rfl⟩ := h
      exact hgm _ (gridCell_meas _ _)
  obtain ⟨n, h1, h2, y, hy, hy1, h3, h4⟩ := select _ hfin hmeas hε N0
  have hup : ∀ A ∈ (A1 ∪ (A2 ∪ (A2' ∪ (A3 ∪ (A4 ∪ A5))))), discArea.real A ≤ 15 * w →
      ∀ (p : Fin n → Prop) [DecidablePred p], (∀ l, p l ↔ y.1 l ∈ A) →
      ((Finset.univ.filter p).card : ℝ) ≤ n * (15 * w) + n * ε := by
    intro A hA hA15 p _ hp
    rw [Finset.filter_congr (fun l _ => hp l)]
    have h5 := (abs_le.1 (h3 A hA)).2
    have h6 : (n : ℝ) * discArea.real A ≤ n * (15 * w) := by gcongr
    have h7 : ((Finset.univ.filter (fun l => y.1 l ∈ A)).card : ℝ) - n * discArea.real A ≤ n * ε :=
      h5
    linarith
  have hrtn : ∀ i j, discArea.real (rt i ⁻¹' sp j) ≤ 15 * w := by
    intro i j
    have h5 := rot_pre (-(2 * Real.pi / M1 * i))
    rw [hrt, discArea_real_preimage h5.1 h5.2 (hspm j)]
    exact discArea_strip hw
  refine ⟨n, h1, h2, y, hy, hy1, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx
    have h5 := h3 {z | ‖z‖ < x} (Or.inl ⟨x, hx, rfl⟩)
    rw [discArea_ball (hS1 x hx).1 (hS1 x hx).2] at h5
    have e : (Finset.univ.filter (fun l => ‖y.1 l‖ < x)).card =
        (Finset.univ.filter (fun l => y.1 l ∈ {z : ℂ | ‖z‖ < x})).card :=
      congrArg Finset.card (Finset.filter_congr (fun l _ => Iff.rfl))
    rw [e]
    exact h5
  · intro i hi j hj
    exact hup (rt i ⁻¹' sp j) (Or.inr (Or.inl ⟨(i, j), ⟨hi, hj⟩, rfl⟩)) (hrtn i j) _
      (fun l => Iff.rfl)
  · intro i hi j hj
    refine hup (g.f ⁻¹' (rt i ⁻¹' sp j)) (Or.inr (Or.inr (Or.inl ⟨(i, j), ⟨hi, hj⟩, rfl⟩))) ?_ _
      (fun l => Iff.rfl)
    rw [discArea_real_preimage hg g.preimage_cDisc (hrtm _ (hspm _))]
    exact hrtn i j
  · intro j hj
    exact hup {z : ℂ | ‖z‖ ∈ Icc (j * w) (j * w + 3 * w)}
      (Or.inr (Or.inr (Or.inr (Or.inl ⟨j, hj, rfl⟩)))) (discArea_ann hw hw1) _ (fun l => Iff.rfl)
  · intro a ha j hj
    refine hup (a.f ⁻¹' sp j) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨(a, j), ⟨ha, hj⟩, rfl⟩)))))
      ?_
      _ (fun l => Iff.rfl)
    rw [discArea_real_preimage (hL a ha) a.preimage_cDisc (hspm _)]
    exact discArea_strip hw
  · intro u hu p hp q hq
    have hpq : (p, q) ∈ ((Finset.Icc (-(Jc : ℤ)) Jc ×ˢ Finset.Icc (-(Jc : ℤ)) Jc :
        Finset (ℤ × ℤ)) : Set (ℤ × ℤ)) := Finset.mem_coe.2 (Finset.mem_product.2 ⟨hp, hq⟩)
    have h5 := h4 ((1 : DiscHomeo).f ⁻¹' {z | gridCell hh z = toLex (p, q)})
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨(1, (p, q)), ⟨mem_insert _ _, hpq⟩, rfl⟩)))))
      (u.f ⁻¹' {z | gridCell hh z = toLex (p, q)})
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨(u, (p, q)), ⟨mem_insert_of_mem _ hu, hpq⟩,
        rfl⟩))))) (by
        rw [discArea_preimage AreaPreserving.one (DiscHomeo.preimage_cDisc 1) (gridCell_meas _ _),
          discArea_preimage (hUA u hu) u.preimage_cDisc (gridCell_meas _ _)])
    have e : (Finset.univ.filter (fun l => gridCell hh (y.1 l) = toLex (p, q))).card =
        (Finset.univ.filter (fun l => y.1 l ∈ (1 : DiscHomeo).f ⁻¹'
          {z | gridCell hh z = toLex (p, q)})).card :=
      congrArg Finset.card (Finset.filter_congr (fun l _ => Iff.rfl))
    have e' : (Finset.univ.filter (fun l => gridCell hh (u.f (y.1 l)) = toLex (p, q))).card =
        (Finset.univ.filter (fun l => y.1 l ∈ u.f ⁻¹' {z | gridCell hh z = toLex (p, q)})).card :=
      congrArg Finset.card (Finset.filter_congr (fun l _ => Iff.rfl))
    rw [e, e', h5]

end

section

open Set MeasureTheory

variable {n K : ℕ} {θ C : ℝ}

open scoped Classical in
/-- Upper bound for products of commutators on a configuration with equal counts. -/
private lemma upper (Q : BraidQuasi n K θ C) (y : Config (Fin n)) (hy1 : ∀ l, ‖y.1 l‖ ≤ 1)
    {w hh δ : ℝ}
    (hw : 0 < w) (hhp : 0 < hh) (hh1 : 2 * hh ≤ w / 4) (hh2 : 2 * hh ≤ δ) (m : ℕ)
      (a b : ℕ → DiscHomeo)
    (hδ : ∀ c ∈ letters a b m, ∀ z z' : ℂ, ‖z‖ ≤ 1 → ‖z'‖ ≤ 1 → dist z z' < δ →
      |(c.f z).re - (c.f z').re| < w / 4)
    {J Jc E1 : ℕ} (hJ : 1 / w + 3 ≤ J) (hJc : 1 / hh + 1 ≤ Jc) (hE : E1 ≤ K)
    (hs0 : ∀ j ∈ Finset.Icc (-(J : ℤ)) J, (Finset.univ.filter (fun l =>
      (y.1 l).re ∈ Icc (j * w) (j * w + 3 * w))).card ≤ E1)
    (hs : ∀ c ∈ letters a b m, ∀ j ∈ Finset.Icc (-(J : ℤ)) J, (Finset.univ.filter (fun l =>
      (c.f (y.1 l)).re ∈ Icc (j * w) (j * w + 3 * w))).card ≤ E1)
    (U : Set DiscHomeo) (hU : ∀ L' : List DiscHomeo, L' <:+ letters a b m → L'.prod ∈ U)
    (hU2 : ∀ i < m, a i ∈ U ∧ b i ∈ U)
    (hcell : ∀ u ∈ U, ∀ p ∈ Finset.Icc (-(Jc : ℤ)) Jc, ∀ q ∈ Finset.Icc (-(Jc : ℤ)) Jc,
        (Finset.univ.filter (fun l => gridCell hh (y.1 l) = toLex (p, q))).card =
        (Finset.univ.filter (fun l => gridCell hh (u.f (y.1 l)) = toLex (p, q))).card) :
    |Q.val (isotopyWord Q (letters a b m).prod y)| ≤ C + m * (8 * C + 6 * (8 * C)) := by
  refine val_commutators Q a b m (fun c hc u hu => ?_) hU hU2
  have hre : ∀ z : ℂ, ‖z‖ ≤ 1 → |z.re| ≤ 1 := fun z hz => (Complex.abs_re_le_norm z).trans hz
  refine isotopyWord_compare Q c y (u.onConfig y) (h := hh) hw hy1 (fun l => u.norm_le (hy1 l))
    ?_ ?_ ?_ ?_
  · intro k
    by_cases hk : (ofLex k).1 ∈ Finset.Icc (-(Jc : ℤ)) Jc ∧ (ofLex k).2 ∈ Finset.Icc (-(Jc : ℤ)) Jc
    · have h1 := hcell u hu _ hk.1 _ hk.2
      exact h1
    · have h1 : ∀ z : ℂ, ‖z‖ ≤ 1 → gridCell hh z ≠ k := by
        intro z hz h2
        apply hk
        rw [← h2]
        exact gridCell_range hhp hJc hz
      rw [Finset.filter_false_of_mem (fun l _ => h1 _ (hy1 l)),
        Finset.filter_false_of_mem (p := fun l => gridCell hh ((u.onConfig y).1 l) = k)
          (fun l _ => h1 _ (u.norm_le (hy1 l)))]
  · intro z z' hz hz' hc'
    have hd := gridCell_dist hhp hc'
    refine ⟨?_, hδ c hc z z' hz hz' (hd.trans_le hh2)⟩
    rw [← Complex.sub_re]
    refine (Complex.abs_re_le_norm _).trans_lt ?_
    rw [← dist_eq_norm]
    exact hd.trans_le hh1
  · intro x
    exact (light_of_grid hw hJ (fun l => (y.1 l).re) (fun l => hre _ (hy1 l)) hs0 x).trans hE
  · intro x
    exact (light_of_grid hw hJ (fun l => (c.f (y.1 l)).re) (fun l => hre _ (c.norm_le (hy1 l)))
      (hs c hc) x).trans hE

open scoped Classical in
private lemma lightStrips_of_grid (z : Fin n → ℂ) (hz : ∀ l, ‖z l‖ ≤ 1) {w : ℝ} (hw : 0 < w)
    {J M1 E1 : ℕ}
    (hJ : 1 / w + 3 ≤ J)
    (h1 : ∀ i < M1, ∀ j ∈ Finset.Icc (-(J : ℤ)) J, (Finset.univ.filter (fun l =>
        (z l * Complex.exp ((-(2 * Real.pi / M1 * i) : ℝ) * Complex.I)).re ∈
          Icc (j * w) (j * w + 3 * w))).card ≤ E1)
    (h2 : ∀ j ∈ Finset.Icc (-(J : ℤ)) J, (Finset.univ.filter (fun l =>
        ‖z l‖ ∈ Icc (j * w) (j * w + 3 * w))).card ≤ E1) : LightStrips z w M1 E1 := by
  refine ⟨fun i hi x => ?_, fun x => ?_⟩
  · refine light_of_grid hw hJ (fun l => (z l * Complex.exp ((-(2 * Real.pi / M1 * i) : ℝ) *
      Complex.I)).re) (fun l => ?_) (h1 i hi) x
    refine (Complex.abs_re_le_norm _).trans ?_
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one]
    exact hz l
  · refine light_of_grid hw hJ (fun l => ‖z l‖) (fun l => ?_) h2 x
    rw [abs_of_nonneg (norm_nonneg _)]
    exact hz l

private lemma letters_areaPreserving {a b : ℕ → DiscHomeo}
    (hab : ∀ i, AreaPreserving (a i) ∧ AreaPreserving (b i)) (m : ℕ) :
    ∀ c ∈ letters a b m, AreaPreserving c := by
  induction m with
  | zero => intro c hc; exact absurd hc (by simp [letters])
  | succ m ih =>
    intro c hc
    simp only [letters, List.mem_cons] at hc
    rcases hc with rfl | rfl | rfl | rfl | hc
    · exact (hab m).1
    · exact (hab m).2
    · exact (hab m).1.inv
    · exact (hab m).2.inv
    · exact ih c hc

private lemma suffixes_finite (L : List DiscHomeo) :
    {u : DiscHomeo | ∃ L', L' <:+ L ∧ u = L'.prod}.Finite := by
  have : {u : DiscHomeo | ∃ L', L' <:+ L ∧ u = L'.prod} ⊆ List.prod '' {L' | L' ∈ L.tails} := by
    rintro u ⟨L', h, rfl⟩
    exact ⟨L', (List.mem_tails L' L).2 h, rfl⟩
  exact ((List.finite_toSet L.tails).image _).subset this

private lemma big_aux {C Y M p : ℝ} {M1 : ℕ} (hC : 0 < C) (hp : 3 < p) (hY : 6 * C + 4 * M1 * C ≤ Y)
    (hM : 3 / 4 * Y ≤ M) : (C + M1 * (C + 3 * C) + 4 * C) + C < M * p := by
  have h1 : 0 ≤ (M1 : ℝ) * C := by positivity
  have h2 : 0 < 6 * C + 4 * M1 * C := by
    have : 4 * (M1 : ℝ) * C = 4 * (M1 * C) := by ring
    rw [this]; linarith
  have h3 : 0 < M := by linarith
  have h4 : M * 3 ≤ M * p := by gcongr
  have h5 : (C + M1 * (C + 3 * C) + 4 * C) + C = 6 * C + 4 * M1 * C := by ring
  rw [h5]
  linarith

open scoped Classical in
/-- The lower bound theorem on a configuration with good statistics. -/
private lemma twist_bound_of_statistics {r_in r r' : ℝ} (h1 : r_in ≤ r) (h2 : r < r') (h3 : r' ≤ 1)
    {S d C w ε : ℝ} (hS : S = r ^ 2) (hd : d = r' ^ 2 - r ^ 2) (hSpos : 0 < S) (hdpos : 0 < d)
    (hd1 : d ≤ S / 20) (h4 : r_in ^ 2 ≤ S / 2) (hC : C = 4 / S) (hw : w = S / 400)
    (hε1 : ε ≤ d / 8) (hε2 : ε ≤ S / 1000) {M1 J Jc : ℕ} (hM1pos : 0 < M1)
    (hτ : 2 * Real.pi / M1 < w / 4) (hJ' : 1 / w + 3 ≤ J) (T : ℤ) (ψ : ℝ → ℝ) (h : TwistProfile ψ)
    (hψ0 : ∀ ρ, r' ≤ ρ → ψ ρ = 0) (hψ1 : ∀ ρ, r_in ≤ ρ → ρ < r → ψ ρ = 2 * Real.pi * T)
    (hψ2 : ∀ ρ, r ≤ ρ → ρ < r' → ∃ η ∈ Icc (0 : ℝ) 1, ψ ρ = 2 * Real.pi * T * η)
    (m : ℕ) (a b : ℕ → DiscHomeo) (heq : twist ψ h = (letters a b m).prod) {hh δ : ℝ} (hhp : 0 < hh)
    (hh1 : 2 * hh ≤ w / 4) (hh2 : 2 * hh ≤ δ) (hJc : 1 / hh + 1 ≤ Jc)
    (hδ : ∀ c ∈ letters a b m, ∀ z z' : ℂ, ‖z‖ ≤ 1 → ‖z'‖ ≤ 1 → dist z z' < δ →
      |(c.f z).re - (c.f z').re| < w / 4)
    (U : Set DiscHomeo) (hU : ∀ L' : List DiscHomeo, L' <:+ letters a b m → L'.prod ∈ U)
    (hU2 : ∀ i < m, a i ∈ U ∧ b i ∈ U) (hn2 : 1 ≤ n) (hnS : 10000 / S ≤ n)
    (hnd : (6 * C + 4 * M1 * C) / d ≤ n) (y : Config (Fin n)) (hy : GeneralPosition y)
      (hy1 : ∀ l, ‖y.1 l‖ ≤ 1)
    (c1 : ∀ x ∈ ({r_in, r, r'} : Set ℝ),
      |((Finset.univ.filter (fun l => ‖y.1 l‖ < x)).card : ℝ) - n * x ^ 2| ≤ n * ε)
    (c2 : ∀ i < M1, ∀ j ∈ Finset.Icc (-(J : ℤ)) J, ((Finset.univ.filter (fun l =>
        (y.1 l * Complex.exp ((-(2 * Real.pi / M1 * i) : ℝ) * Complex.I)).re ∈
          Icc (j * w) (j * w + 3 * w))).card : ℝ) ≤ n * (15 * w) + n * ε)
    (c3 : ∀ i < M1, ∀ j ∈ Finset.Icc (-(J : ℤ)) J, ((Finset.univ.filter (fun l =>
        ((twist ψ h).f (y.1 l) * Complex.exp ((-(2 * Real.pi / M1 * i) : ℝ) * Complex.I)).re ∈
          Icc (j * w) (j * w + 3 * w))).card : ℝ) ≤ n * (15 * w) + n * ε)
    (c4 : ∀ j ∈ Finset.Icc (-(J : ℤ)) J, ((Finset.univ.filter (fun l =>
        ‖y.1 l‖ ∈ Icc (j * w) (j * w + 3 * w))).card : ℝ) ≤ n * (15 * w) + n * ε)
    (c5 : ∀ c ∈ (1 :: letters a b m), ∀ j ∈ Finset.Icc (-(J : ℤ)) J, ((Finset.univ.filter
        (fun l => (c.f (y.1 l)).re ∈ Icc (j * w) (j * w + 3 * w))).card : ℝ) ≤
          n * (15 * w) + n * ε)
    (c6 : ∀ u ∈ U, ∀ p ∈ Finset.Icc (-(Jc : ℤ)) Jc, ∀ q ∈ Finset.Icc (-(Jc : ℤ)) Jc,
        (Finset.univ.filter (fun l => gridCell hh (y.1 l) = toLex (p, q))).card =
        (Finset.univ.filter (fun l => gridCell hh (u.f (y.1 l)) = toLex (p, q))).card) :
    (|T| : ℝ) ≤ 56 * C * m + (C + 2 * (C + M1 * (C + 3 * C)) + 13 * C) := by
  have hpi := Real.pi_gt_three
  have hpi4 := Real.pi_le_four
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn2
  have hwpos : 0 < w := by rw [hw]; positivity
  have hCpos : 0 < C := by rw [hC]; positivity
  have hX : 10000 ≤ (n : ℝ) * S := by rwa [div_le_iff₀ hSpos] at hnS
  have hY : 6 * C + 4 * M1 * C ≤ (n : ℝ) * d := by rwa [div_le_iff₀ hdpos] at hnd
  have hY0 : 0 < (n : ℝ) * d := by positivity
  have hY1 : (n : ℝ) * d ≤ n * S / 20 := by nlinarith
  have e1 : (n : ℝ) * ε ≤ n * d / 8 := by nlinarith
  have e2 : (n : ℝ) * ε ≤ n * S / 1000 := by nlinarith
  have k1 := c1 r_in (by simp)
  have k2 := c1 r (by simp)
  have k3 := c1 r' (by simp)
  set kin := (Finset.univ.filter (fun l => ‖y.1 l‖ < r_in)).card with hkin
  set k := (Finset.univ.filter (fun l => ‖y.1 l‖ < r)).card with hk
  set N1 := (Finset.univ.filter (fun l => ‖y.1 l‖ < r')).card with hN1
  rw [← hS] at k2
  have k3' : |(N1 : ℝ) - (n * S + n * d)| ≤ n * ε := by
    have : (n : ℝ) * r' ^ 2 = n * S + n * d := by rw [hd, hS]; ring
    rwa [this] at k3
  have k1' : (kin : ℝ) ≤ n * S / 2 + n * S / 1000 := by
    have h5 := (abs_le.1 k1).2
    have h6 : (n : ℝ) * r_in ^ 2 ≤ n * (S / 2) := by gcongr
    linarith
  obtain ⟨p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, p11, p12, p13, p14, p15, p16, p17⟩ :=
    numerics hX hY0 hY1 (K := ⌊0.6 * (n * S)⌋₊) (E1 := ⌊0.1 * (n * S)⌋₊) rfl rfl k1'
      (k2.trans e2) (k2.trans e1) (k3'.trans e2) (k3'.trans e1)
  set K := ⌊0.6 * ((n : ℝ) * S)⌋₊ with hK
  set E1 := ⌊0.1 * ((n : ℝ) * S)⌋₊ with hE1
  have hCn : ((n / K : ℕ) : ℝ) * (Real.pi / 2) ≤ C := by
    have h5 : ((n / K : ℕ) : ℝ) ≤ n / K := Nat.cast_div_le
    have hKpos : (0 : ℝ) < K := by linarith
    have h6 : (n : ℝ) / K ≤ 2 / S := by
      rw [div_le_div_iff₀ hKpos hSpos]; linarith
    calc ((n / K : ℕ) : ℝ) * (Real.pi / 2) ≤ (2 / S) * 2 := by
          gcongr
          · exact h5.trans h6
          · linarith
      _ = C := by rw [hC]; ring
  obtain ⟨Q⟩ := exists_braidQuasi hn2 p1 p12 p13 p14 hCn
  have hlight : ∀ c : ℕ, (c : ℝ) ≤ n * (15 * w) + n * ε → c ≤ E1 := by
    intro c hc
    have h5 : (n : ℝ) * (15 * w) = 0.0375 * (n * S) := by rw [hw]; ring
    rw [h5] at hc
    have : (c : ℝ) ≤ E1 := by linarith
    exact_mod_cast this
  have hl1 : LightStrips y.1 w M1 E1 := lightStrips_of_grid y.1 hy1 hwpos hJ'
    (fun i hi j hj => hlight _ (c2 i hi j hj)) (fun j hj => hlight _ (c4 j hj))
  have hl2 : LightStrips ((twist ψ h).onConfig y).1 w M1 E1 := by
    refine lightStrips_of_grid (fun l => (twist ψ h).f (y.1 l))
      (fun l => (twist ψ h).norm_le (hy1 l)) hwpos hJ'
      (fun i hi j hj => hlight _ (c3 i hi j hj)) (fun j hj => ?_)
    have h5 : ∀ l, ‖(twist ψ h).f (y.1 l)‖ = ‖y.1 l‖ := fun l => twistMap_norm ψ _
    have h6 : (Finset.univ.filter (fun l => ‖(twist ψ h).f (y.1 l)‖ ∈
        Icc (j * w) (j * w + 3 * w))) = (Finset.univ.filter (fun l => ‖y.1 l‖ ∈
        Icc (j * w) (j * w + 3 * w))) := Finset.filter_congr (fun l _ => by rw [h5])
    rw [h6]
    exact hlight _ (c4 j hj)
  have hup := upper Q y hy1 hwpos hhp hh1 hh2 m a b hδ hJ' hJc p16
    (fun j hj => hlight _ (c5 1 (by simp) j hj))
    (fun c hc j hj => hlight _ (c5 c (List.mem_cons_of_mem _ hc) j hj)) U hU hU2 c6
  have hM' : N1 = k + (N1 - k) := by omega
  have hbig : (C + M1 * (C + 3 * C) + 4 * C) + C < ((N1 - k : ℕ) : ℝ) * Real.pi :=
    big_aux hCpos hpi (hY.trans' le_rfl) p11
  have hlow := twist_bound_of_config Q h y hy h1 h2.le h3 T hψ0 hψ1 hψ2 hwpos hM1pos hτ hl1 hl2 p2
    (kin := kin)
    (k := k) (M := N1 - k) rfl rfl hM' (by omega) p5 p3 (by omega) p7 p8 p9 p10 hbig
  rw [heq] at hlow
  linarith

/-- **Lower bound theorem**: the number of commutators needed for a twist grows at least linearly
with the number of turns. -/
private theorem twist_bound {r_in r r' : ℝ} (h0 : 0 < r_in) (h1 : r_in ≤ r) (h2 : r < r')
    (h3 : r' ≤ 1)
    (h4 : r_in ^ 2 ≤ r ^ 2 / 2) (h5 : r' ^ 2 ≤ 1.05 * r ^ 2) :
    ∃ A B : ℝ, 0 ≤ A ∧ ∀ (T : ℤ) (ψ : ℝ → ℝ) (h : TwistProfile ψ), (∀ ρ, r' ≤ ρ → ψ ρ = 0) →
      (∀ ρ, r_in ≤ ρ → ρ < r → ψ ρ = 2 * Real.pi * T) →
      (∀ ρ, r ≤ ρ → ρ < r' → ∃ η ∈ Icc (0 : ℝ) 1, ψ ρ = 2 * Real.pi * T * η) →
      ∀ (m : ℕ) (a b : ℕ → DiscHomeo), (∀ i, AreaPreserving (a i) ∧ AreaPreserving (b i)) →
        twist ψ h = (letters a b m).prod →
      (|T| : ℝ) ≤ A * m + B := by
  classical
  have hr : 0 < r := h0.trans_le h1
  have hpi := Real.pi_pos
  set S := r ^ 2 with hS
  set d := r' ^ 2 - r ^ 2 with hd
  have hSpos : 0 < S := by positivity
  have hS1 : S ≤ 1 := by rw [hS]; nlinarith
  have hdpos : 0 < d := by rw [hd]; nlinarith
  have hd1 : d ≤ S / 20 := by rw [hd]; linarith
  set C := 4 / S with hC
  have hCpos : 0 < C := by positivity
  set w := S / 400 with hw
  have hwpos : 0 < w := by positivity
  have hw1 : w ≤ 1 := by rw [hw]; linarith
  set M1 := ⌈8 * Real.pi / w⌉₊ + 1 with hM1
  have hM1pos : 0 < M1 := by omega
  have hτ : 2 * Real.pi / M1 < w / 4 := by
    have h6 : 8 * Real.pi / w < M1 := by
      have := Nat.le_ceil (8 * Real.pi / w)
      rw [hM1]; push_cast; linarith
    have hM1' : (0 : ℝ) < M1 := by exact_mod_cast hM1pos
    rw [div_lt_iff₀ hwpos] at h6
    rw [div_lt_iff₀ hM1']
    linarith
  set J := ⌈1 / w + 3⌉₊ with hJ
  have hJ' : 1 / w + 3 ≤ J := Nat.le_ceil _
  set ε := min (d / 8) (S / 1000) with hε
  have hεpos : 0 < ε := lt_min (by positivity) (by positivity)
  refine ⟨56 * C, C + 2 * (C + M1 * (C + 3 * C)) + 13 * C, by positivity, ?_⟩
  intro T ψ h hψ0 hψ1 hψ2 m a b hab heq
  have hAPL := letters_areaPreserving hab m
  obtain ⟨δ, hδpos, hδ⟩ := unif_list (letters a b m) (show 0 < w / 4 by positivity)
  set hh := min (δ / 2) (w / 8) with hhh
  have hhp : 0 < hh := lt_min (by positivity) (by positivity)
  have hh1 : 2 * hh ≤ w / 4 := by have := min_le_right (δ / 2) (w / 8); linarith
  have hh2 : 2 * hh ≤ δ := by have := min_le_left (δ / 2) (w / 8); linarith
  set U : Set DiscHomeo := {u | ∃ L', L' <:+ letters a b m ∧ u = L'.prod} ∪
    (a '' Iio m ∪ b '' Iio m)
    with hU
  have hUf : U.Finite := (suffixes_finite _).union
    (((finite_Iio m).image _).union ((finite_Iio m).image _))
  have hUA : ∀ u ∈ U, AreaPreserving u := by
    rintro u (⟨L', hL', rfl⟩ | ⟨i, _, rfl⟩ | ⟨i, _, rfl⟩)
    · exact AreaPreserving.list_prod _ (fun c hc => hAPL c (hL'.mem hc))
    · exact (hab i).1
    · exact (hab i).2
  have hg : AreaPreserving (twist ψ h) := by rw [heq]; exact AreaPreserving.list_prod _ hAPL
  obtain ⟨n, hn1, hn2, y, hy, hy1, c1, c2, c3, c4, c5, c6⟩ := select5 (twist ψ h) hg
    (1 :: letters a b m) (by
      intro c hc
      rcases List.mem_cons.1 hc with rfl | hc
      · exact AreaPreserving.one
      · exact hAPL c hc) U hUf hUA {r_in, r, r'} (by simp) (by
      rintro x (rfl | rfl | rfl)
      · exact ⟨h0.le, by linarith⟩
      · exact ⟨hr.le, by linarith⟩
      · exact ⟨by linarith, h3⟩) hwpos hw1 M1 J ⌈1 / hh + 1⌉₊ hh hεpos
    (⌈10000 / S⌉₊ + ⌈(6 * C + 4 * M1 * C) / d⌉₊ + 1)
  have hN : ((⌈10000 / S⌉₊ + ⌈(6 * C + 4 * M1 * C) / d⌉₊ + 1 : ℕ) : ℝ) ≤ n := by
    exact_mod_cast hn1
  push_cast at hN
  have q1 := Nat.le_ceil (10000 / S)
  have q2 := Nat.le_ceil ((6 * C + 4 * M1 * C) / d)
  have q3 : (0 : ℝ) ≤ (⌈10000 / S⌉₊ : ℝ) := by positivity
  have q4 : (0 : ℝ) ≤ (⌈(6 * C + 4 * M1 * C) / d⌉₊ : ℝ) := by positivity
  exact twist_bound_of_statistics h1 h2 h3 hS hd hSpos hdpos hd1 h4 hC hw (min_le_left _ _)
    (min_le_right _ _)
    hM1pos hτ hJ' T ψ h hψ0 hψ1 hψ2 m a b heq hhp hh1 hh2 (Nat.le_ceil _) hδ U
    (fun L' hL' => Or.inl ⟨L', hL', rfl⟩)
    (fun i hi => ⟨Or.inr (Or.inl ⟨i, hi, rfl⟩), Or.inr (Or.inr ⟨i, hi, rfl⟩)⟩) hn2
    (by linarith) (by linarith) y hy hy1 c1 c2 c3 c4 c5 c6

end

/-! ### Twists preserve the area -/

section

open Set MeasureTheory

private lemma lintegral_periodic {F : ℝ → ENNReal} (hF : ∀ x, F (x + 2 * Real.pi) = F x) (c : ℝ) :
    ∫⁻ x in Ioo (-Real.pi) Real.pi, F (x + c) = ∫⁻ x in Ioo (-Real.pi) Real.pi, F x := by
  have hpi : (0 : ℝ) < 2 * Real.pi := by positivity
  have h1 : ∫⁻ x in Ioc (-Real.pi) (-Real.pi + 2 * Real.pi), F (x + c) =
      ∫⁻ x in Ioc (-Real.pi + c) (-Real.pi + c + 2 * Real.pi), F x := by
    have h2 := (measurePreserving_add_right (volume : Measure ℝ) c).setLIntegral_comp_preimage_emb
      (measurableEmbedding_addRight c) F (Ioc (-Real.pi + c) (-Real.pi + c + 2 * Real.pi))
    rw [← h2]
    congr 2
    ext x
    simp only [mem_Ioc, mem_preimage]
    constructor <;> rintro ⟨h3, h4⟩ <;> constructor <;> linarith
  have hinv : ∀ (g : AddSubgroup.zmultiples (2 * Real.pi)) (x : ℝ), F (g +ᵥ x) = F x := by
    intro g x
    obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.1 g.2
    have hper : Function.Periodic F (2 * Real.pi) := hF
    have h3 : F (x + k • (2 * Real.pi)) = F x := hper.zsmul k x
    have h4 : (g +ᵥ x : ℝ) = x + k • (2 * Real.pi) := by
      rw [hk, add_comm]; rfl
    rw [h4, h3]
  have hd1 : IsAddFundamentalDomain (AddSubgroup.zmultiples (2 * Real.pi))
      (Ioc (-Real.pi + c) (-Real.pi + c + 2 * Real.pi)) volume := isAddFundamentalDomain_Ioc hpi _
  have hd2 : IsAddFundamentalDomain (AddSubgroup.zmultiples (2 * Real.pi))
      (Ioc (-Real.pi) (-Real.pi + 2 * Real.pi)) volume := isAddFundamentalDomain_Ioc hpi _
  have h2 : ∫⁻ x in Ioc (-Real.pi + c) (-Real.pi + c + 2 * Real.pi), F x =
      ∫⁻ x in Ioc (-Real.pi) (-Real.pi + 2 * Real.pi), F x := hd1.setLIntegral_eq hd2 F hinv
  have e : -Real.pi + 2 * Real.pi = Real.pi := by ring
  rw [e] at h1 h2
  rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc, h1]
  exact h2

/-- Twists preserve the area. -/
private lemma twistMap_measurePreserving {ψ : ℝ → ℝ} (h : ContinuousOn ψ (Ioi 0)) :
    MeasurePreserving (twistMap ψ) volume volume := by
  have hm : Measurable (twistMap ψ) := (twistMap_cont h).measurable
  refine ⟨hm, ?_⟩
  ext A hA
  rw [Measure.map_apply hm hA]
  have h1 := Complex.lintegral_comp_polarCoord_symm (indicator (twistMap ψ ⁻¹' A) 1)
  have h2 := Complex.lintegral_comp_polarCoord_symm (indicator A 1)
  rw [lintegral_indicator_one (hm hA)] at h1
  rw [lintegral_indicator_one hA] at h2
  rw [← h1, ← h2]
  have ht : polarCoord.target = Ioi (0 : ℝ) ×ˢ Ioo (-Real.pi) Real.pi := rfl
  have hpc : Continuous (fun p : ℝ × ℝ => Complex.polarCoord.symm p) := by
    simp only [Complex.polarCoord_symm_apply]; fun_prop
  have hmeas : ∀ B : Set ℂ, MeasurableSet B → Measurable (fun p : ℝ × ℝ => ENNReal.ofReal p.1 •
      indicator B (1 : ℂ → ENNReal) (Complex.polarCoord.symm p)) := by
    intro B hB
    refine (ENNReal.measurable_ofReal.comp measurable_fst).smul ?_
    exact (measurable_one.indicator hB).comp hpc.measurable
  rw [ht, Measure.volume_eq_prod, ← Measure.prod_restrict,
    lintegral_prod _ (hmeas _ (hm hA)).aemeasurable, lintegral_prod _ (hmeas _ hA).aemeasurable]
  refine setLIntegral_congr_fun measurableSet_Ioi (fun r hr => ?_)
  have hr' : 0 < r := hr
  set F : ℝ → ENNReal := fun x => ENNReal.ofReal r •
    indicator A (1 : ℂ → ENNReal) ((r : ℂ) * Complex.exp ((x : ℂ) * Complex.I)) with hF
  have hsymm : ∀ x : ℝ, Complex.polarCoord.symm (r, x) =
      (r : ℂ) * Complex.exp ((x : ℂ) * Complex.I) := by
    intro x
    rw [Complex.polarCoord_symm_apply, Complex.exp_mul_I]
    push_cast
    rfl
  have hper : ∀ x, F (x + 2 * Real.pi) = F x := by
    intro x
    simp only [hF]
    have : ((x + 2 * Real.pi : ℝ) : ℂ) * Complex.I = x * Complex.I + 2 * Real.pi * Complex.I := by
      push_cast; ring
    rw [this, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
  have h3 := lintegral_periodic hper (ψ r)
  have e1 : (fun x : ℝ => ENNReal.ofReal (r, x).1 • indicator (twistMap ψ ⁻¹' A) (1 : ℂ → ENNReal)
      (Complex.polarCoord.symm (r, x))) = fun x => F (x + ψ r) := by
    funext x
    simp only [hF, hsymm]
    congr 1
    have h4 : twistMap ψ ((r : ℂ) * Complex.exp ((x : ℂ) * Complex.I)) =
        (r : ℂ) * Complex.exp (((x + ψ r : ℝ) : ℂ) * Complex.I) := by
      have h5 : ‖(r : ℂ) * Complex.exp ((x : ℂ) * Complex.I)‖ = r := by
        rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
          Real.norm_of_nonneg hr'.le]
      rw [twistMap, h5, mul_assoc, ← Complex.exp_add]
      congr 2
      push_cast; ring
    rw [← h4]
    rfl
  have e2 : (fun x : ℝ => ENNReal.ofReal (r, x).1 • indicator A (1 : ℂ → ENNReal)
      (Complex.polarCoord.symm (r, x))) = fun x => F x := by
    funext x
    simp only [hF, hsymm]
  rw [e1, e2]
  exact h3

end

/-! ### Twists on a sequence of discs -/

section

open Set MeasureTheory

/-- `g` is a product of `m` commutators of area preserving homeomorphisms. -/
private def IsCommutatorProduct (m : ℕ) (g : DiscHomeo) : Prop :=
  ∃ a b : ℕ → DiscHomeo, (∀ i, AreaPreserving (a i) ∧ AreaPreserving (b i)) ∧ g =
    (letters a b m).prod

private lemma letters_congr {a b a' b' : ℕ → DiscHomeo} {m : ℕ}
    (h : ∀ i < m, a i = a' i ∧ b i = b' i) :
    letters a b m = letters a' b' m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [letters, letters, ih (fun i hi => h i (by omega)), (h m (by omega)).1, (h m (by omega)).2]

private lemma IsCommutatorProduct.mul {m m' : ℕ} {g g' : DiscHomeo} (h : IsCommutatorProduct m g)
    (h' : IsCommutatorProduct m' g') :
    IsCommutatorProduct (m' + m) (g * g') := by
  obtain ⟨a, b, hab, rfl⟩ := h
  obtain ⟨a', b', hab', rfl⟩ := h'
  refine ⟨fun i => if i < m' then a' i else a (i - m'), fun i => if i <
    m' then b' i else b (i - m'),
    fun i => ?_, ?_⟩
  · beta_reduce
    split_ifs
    · exact hab' i
    · exact hab _
  · induction m with
    | zero =>
      rw [letters, List.prod_nil, one_mul, add_zero]
      congr 1
      exact letters_congr (fun i hi => by simp [hi])
    | succ m ih =>
      rw [← add_assoc, letters, letters]
      simp only [List.prod_cons, ← ih, show ¬ m' + m < m' by omega, ite_false,
        Nat.add_sub_cancel_left]
      group

private lemma IsCommutatorProduct.inv {m : ℕ} {g : DiscHomeo} (h : IsCommutatorProduct m g) :
    IsCommutatorProduct m g⁻¹ := by
  obtain ⟨a, b, hab, rfl⟩ := h
  induction m with
  | zero => exact ⟨a, b, hab, by simp [letters]⟩
  | succ m ih =>
    have h1 : IsCommutatorProduct 1 (b m * a m * (b m)⁻¹ * (a m)⁻¹) :=
      ⟨fun _ => b m, fun _ => a m, fun _ => ⟨(hab m).2, (hab m).1⟩, by simp [letters, mul_assoc]⟩
    have h2 := ih.mul h1
    rw [add_comm] at h2
    convert h2 using 1
    rw [letters]
    simp only [List.prod_cons]
    group

/-- The radii. -/
private noncomputable def innerRadius (k : ℕ) : ℝ := (1 / 2) ^ (k + 1)

/-- The outer radii. -/
private noncomputable def outerRadius (k : ℕ) : ℝ := 1.02 * innerRadius k

private lemma innerRadius_pos (k : ℕ) : 0 < innerRadius k := by unfold innerRadius; positivity

private lemma innerRadius_succ (k : ℕ) : innerRadius (k + 1) = innerRadius k / 2 := by
    unfold innerRadius; rw [pow_succ]; ring

private lemma innerRadius_le (k : ℕ) : innerRadius k ≤ 1 / 2 := by
  induction k with
  | zero => simp [innerRadius]
  | succ k ih => rw [innerRadius_succ]; have := innerRadius_pos k; linarith

private lemma outerRadius_anti : Antitone outerRadius := by
  refine antitone_nat_of_succ_le (fun k => ?_)
  unfold outerRadius; rw [innerRadius_succ]; have := innerRadius_pos k; linarith

/-- The cut-off functions. -/
private noncomputable def cutoff (k : ℕ) (ρ : ℝ) : ℝ :=
    max 0 (min 1 ((outerRadius k - ρ) / (outerRadius k - innerRadius k)))

private lemma cutoff_cont (k : ℕ) : Continuous (cutoff k) := by unfold cutoff; fun_prop

private lemma cutoff_mem (k : ℕ) (ρ : ℝ) : cutoff k ρ ∈ Icc (0 : ℝ) 1 :=
  ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

private lemma outerRadius_sub (k : ℕ) : 0 < outerRadius k - innerRadius k := by
    unfold outerRadius; have := innerRadius_pos k; linarith

private lemma cutoff_one {k : ℕ} {ρ : ℝ} (h : ρ ≤ innerRadius k) : cutoff k ρ = 1 := by
  have h1 : 1 ≤ (outerRadius k - ρ) / (outerRadius k - innerRadius k) := by
    rw [le_div_iff₀ (outerRadius_sub k)]; linarith
  rw [cutoff, min_eq_left h1, max_eq_right zero_le_one]

private lemma cutoff_zero {k : ℕ} {ρ : ℝ} (h : outerRadius k ≤ ρ) : cutoff k ρ = 0 := by
  have h1 : (outerRadius k - ρ) / (outerRadius k - innerRadius k) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (by linarith) (outerRadius_sub k).le
  rw [cutoff, max_eq_left ((min_le_right _ _).trans h1)]

open scoped Classical in
/-- The profile attached to a set of indices. -/
private noncomputable def infiniteProfile (T : ℕ → ℕ) (S : Set ℕ) (ρ : ℝ) : ℝ :=
  ∑' j, if j ∈ S then 2 * Real.pi * T j * cutoff j ρ else 0

open scoped Classical in
private lemma infiniteProfile_eq (T : ℕ → ℕ) (S : Set ℕ) {ρ : ℝ} {N : ℕ} (h : outerRadius N ≤ ρ) :
    infiniteProfile T S ρ = ∑ j ∈ Finset.range N, if j ∈ S then 2 * Real.pi * T j *
      cutoff j ρ else 0 := by
  refine tsum_eq_sum (fun j hj => ?_)
  rw [Finset.mem_range, not_lt] at hj
  rw [cutoff_zero ((outerRadius_anti hj).trans h)]
  simp

private lemma infiniteProfile_out (T : ℕ → ℕ) (S : Set ℕ) {ρ : ℝ} (h : outerRadius 0 ≤ ρ) :
    infiniteProfile T S ρ = 0 := by
  classical
  rw [infiniteProfile_eq T S h]; simp

private lemma exists_outerRadius {x : ℝ} (hx : 0 < x) : ∃ N, outerRadius N < x := by
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (show 0 < x / 2 by positivity)
    (show (1 / 2 : ℝ) < 1 by norm_num)
  refine ⟨N, ?_⟩
  unfold outerRadius innerRadius
  rw [pow_succ]
  have : (0 : ℝ) < (1 / 2) ^ N := by positivity
  linarith

private lemma infiniteProfile_cont (T : ℕ → ℕ) (S : Set ℕ) : ContinuousOn (infiniteProfile T S)
    (Ioi 0) := by
  classical
  intro ρ hρ
  obtain ⟨N, hN⟩ := exists_outerRadius (show 0 < ρ from hρ)
  have h1 : infiniteProfile T S =ᶠ[nhds ρ] fun ρ => ∑ j ∈ Finset.range N,
      if j ∈ S then 2 * Real.pi * T j * cutoff j ρ else 0 := by
    filter_upwards [Ioi_mem_nhds hN] with ρ' hρ'
    exact infiniteProfile_eq T S (le_of_lt hρ')
  have h2 : Continuous (fun ρ => ∑ j ∈ Finset.range N,
      if j ∈ S then 2 * Real.pi * T j * cutoff j ρ else 0) := by
    refine continuous_finsetSum _ (fun j _ => ?_)
    split_ifs
    · exact continuous_const.mul (cutoff_cont j)
    · exact continuous_const
  exact (h2.continuousAt.congr h1.symm).continuousWithinAt

private lemma infiniteProfile_twistProfile (T : ℕ → ℕ) (S : Set ℕ) :
    TwistProfile (infiniteProfile T S) :=
  ⟨infiniteProfile_cont T S, fun ρ hρ => infiniteProfile_out T S (by
    refine le_trans ?_ hρ
    unfold outerRadius; have := innerRadius_le 0; linarith)⟩

/-- Two different sets with the same number of commutators that agree up to that number. -/
private lemma pigeon (m : Set ℕ → ℕ) : ∃ S S' : Set ℕ, m S = m S' ∧ ∃ k, m S ≤ k ∧
    ¬ (k ∈ S ↔ k ∈ S') ∧ ∀ j < k, (j ∈ S ↔ j ∈ S') := by
  classical
  set f : Set ℕ → ℕ × Finset ℕ := fun S => (m S, (Finset.range (m S)).filter (fun j => j ∈ S))
  have h1 : ¬ Function.Injective f := by
    intro h
    exact Function.cantor_injective (Encodable.encode ∘ f) (Encodable.encode_injective.comp h)
  rw [Function.Injective] at h1
  push Not at h1
  obtain ⟨S, S', h2, h3⟩ := h1
  obtain ⟨h4, h5⟩ := Prod.ext_iff.1 h2
  have h6 : ∃ j, ¬ (j ∈ S ↔ j ∈ S') := by
    by_contra hcon
    push Not at hcon
    exact h3 (Set.ext hcon)
  refine ⟨S, S', h4, Nat.find h6, ?_, Nat.find_spec h6, fun j hj => ?_⟩
  · by_contra hcon
    rw [not_le] at hcon
    apply Nat.find_spec h6
    have h7 := Finset.ext_iff.1 h5 (Nat.find h6)
    simp only [f, Finset.mem_filter, Finset.mem_range] at h7
    have h8 : Nat.find h6 < m S' := by rw [← show m S = m S' from h4]; exact hcon
    simpa [hcon, h8] using h7
  · have := Nat.find_min h6 hj
    simpa using this

/-- Not every element is a product of commutators. -/
private theorem not_all_products : ∃ T : ℕ → ℕ,
    ¬ ∀ S : Set ℕ, ∃ m, IsCommutatorProduct m
      (twist (infiniteProfile T S) (infiniteProfile_twistProfile T S)) := by
  classical
  have hLB : ∀ k : ℕ, ∃ A B : ℝ, 0 ≤ A ∧ ∀ (T : ℤ) (ψ : ℝ → ℝ) (h : TwistProfile ψ),
      (∀ ρ, outerRadius k ≤ ρ → ψ ρ = 0) →
      (∀ ρ, outerRadius (k + 1) ≤ ρ → ρ < innerRadius k → ψ ρ = 2 * Real.pi * T) →
      (∀ ρ, innerRadius k ≤ ρ → ρ < outerRadius k → ∃ η ∈ Icc (0 : ℝ) 1, ψ ρ = 2 * Real.pi * T * η)
        →
      ∀ (m : ℕ) (a b : ℕ → DiscHomeo), (∀ i, AreaPreserving (a i) ∧ AreaPreserving (b i)) →
        twist ψ h = (letters a b m).prod →
      (|T| : ℝ) ≤ A * m + B := by
    intro k
    have h1 := innerRadius_pos k
    have h2 := innerRadius_le k
    refine twist_bound ?_ ?_ ?_ ?_ ?_ ?_
    · unfold outerRadius; have := innerRadius_pos (k + 1); linarith
    · unfold outerRadius; rw [innerRadius_succ]; linarith
    · unfold outerRadius; linarith
    · unfold outerRadius; linarith
    · unfold outerRadius; rw [innerRadius_succ]; nlinarith
    · unfold outerRadius; nlinarith
  choose A B hA hAB using hLB
  set T : ℕ → ℕ := fun k => ⌈A k * (2 * k) + B k⌉₊ + 1 with hT
  refine ⟨T, fun hall => ?_⟩
  choose m hm using hall
  obtain ⟨S, S', h1, k, h2, h3, h4⟩ := pigeon m
  have h5 := (hm S).mul (hm S').inv
  rw [← h1, twist_inv, twist_mul] at h5
  obtain ⟨a, b, hab, heq⟩ := h5
  set σ : ℤ := if k ∈ S then 1 else -1 with hσ
  -- the difference of the profiles
  have hdiff : ∀ ρ, outerRadius (k + 1) ≤ ρ → infiniteProfile T S ρ + -infiniteProfile T S' ρ =
      2 * Real.pi * ((σ * T k : ℤ) : ℝ) * cutoff k ρ := by
    intro ρ hρ
    rw [infiniteProfile_eq T S hρ, infiniteProfile_eq T S' hρ, ← sub_eq_add_neg,
      ← Finset.sum_sub_distrib,
      Finset.sum_range_succ, Finset.sum_eq_zero, zero_add]
    · by_cases hk : k ∈ S
      · have hk' : k ∉ S' := fun h => h3 ⟨fun _ => h, fun _ => hk⟩
        simp [hσ, hk, hk']
      · have hk' : k ∈ S' := by
          by_contra h
          exact h3 ⟨fun h' => absurd h' hk, fun h' => absurd h' h⟩
        simp [hσ, hk, hk']
    · intro j hj
      rw [Finset.mem_range] at hj
      have := h4 j hj
      by_cases hjS : j ∈ S
      · rw [ite_eq_left hjS, ite_eq_left (this.1 hjS), sub_self]
      · rw [ite_eq_right hjS, ite_eq_right (fun h => hjS (this.2 h)), sub_self]
  have hin : outerRadius (k + 1) ≤ innerRadius k := by
    unfold outerRadius; rw [innerRadius_succ]; have := innerRadius_pos k; linarith
  have h6 := hAB k (σ * T k) _ _ (fun ρ hρ => ?_) (fun ρ h7 h8 => ?_) (fun ρ h7 h8 => ?_)
    _ a b hab heq
  · have h7 : |(((σ * T k : ℤ)) : ℝ)| = T k := by
      push_cast
      rw [abs_mul]
      have : |(σ : ℝ)| = 1 := by
        rw [hσ]; split_ifs <;> simp
      rw [this, one_mul, abs_of_nonneg (by positivity)]
    rw [h7] at h6
    have h8 : A k * (2 * k) + B k < T k := by
      have := Nat.le_ceil (A k * (2 * k) + B k)
      rw [hT]; push_cast; linarith
    have h9 : ((m S + m S : ℕ) : ℝ) ≤ 2 * k := by
      have : (m S : ℝ) ≤ k := by exact_mod_cast h2
      push_cast; linarith
    have h10 := mul_le_mul_of_nonneg_left h9 (hA k)
    linarith
  · rw [hdiff ρ ((outerRadius_anti (Nat.le_succ k)).trans hρ), cutoff_zero hρ, mul_zero]
  · rw [hdiff ρ h7, cutoff_one h8.le, mul_one]
  · exact ⟨cutoff k ρ, cutoff_mem k ρ, hdiff ρ (hin.trans h7)⟩

end

/-! ### Homeomorphisms of the closed disc -/

section

open Set MeasureTheory Function
open SimplicityConjecture

/-- The identification of `ℂ` with the Euclidean plane. -/
private noncomputable def planeIso : ℂ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) :=
    Complex.orthonormalBasisOneI.repr

private lemma planeIso_mp : MeasurePreserving planeIso volume volume := planeIso.measurePreserving

/-- The inclusion of the disc in `ℂ`. -/
private noncomputable def discIncl (x : 𝔻) : ℂ := planeIso.symm x.1

private lemma discIncl_norm (x : 𝔻) : ‖discIncl x‖ ≤ 1 := by
  have := x.2
  rw [Metric.mem_closedBall, dist_zero_right] at this
  rw [discIncl, LinearIsometryEquiv.norm_map]
  exact this

/-- The point of the disc given by a complex number. -/
private noncomputable def discPoint (z : ℂ) (h : ‖z‖ ≤ 1) : 𝔻 :=
  ⟨planeIso z, by
    rw [Metric.mem_closedBall, dist_zero_right, LinearIsometryEquiv.norm_map]
    exact h⟩

private lemma discIncl_discPoint (z : ℂ) (h : ‖z‖ ≤ 1) : discIncl (discPoint z h) = z := by
    simp [discIncl, discPoint]

private lemma discPoint_discIncl (x : 𝔻) (h : ‖discIncl x‖ ≤ 1) : discPoint (discIncl x) h = x := by
  apply Subtype.ext; simp [discIncl, discPoint]

private lemma discIncl_inj : Injective discIncl := by
  intro x y h
  exact Subtype.ext (planeIso.symm.injective h)

private lemma discIncl_cont : Continuous discIncl :=
    planeIso.symm.continuous.comp continuous_subtype_val

open scoped Classical in
/-- Extension by the identity. -/
private noncomputable def extendId (φ : 𝔻 → 𝔻) (z : ℂ) : ℂ := if h : ‖z‖ ≤
    1 then discIncl (φ (discPoint z h)) else z

private lemma extendId_discIncl (φ : 𝔻 → 𝔻) (x : 𝔻) : extendId φ (discIncl x) = discIncl (φ x) := by
  rw [extendId, dite_eq_left (discIncl_norm x), discPoint_discIncl]

private lemma extendId_comp (φ ψ : 𝔻 → 𝔻) (z : ℂ) : extendId φ (extendId ψ z) = extendId (φ ∘ ψ)
    z := by
  by_cases h : ‖z‖ ≤ 1
  · have h1 : z = discIncl (discPoint z h) := (discIncl_discPoint z h).symm
    rw [h1, extendId_discIncl, extendId_discIncl, extendId_discIncl]; rfl
  · have h1 : ∀ φ, extendId φ z = z := fun φ => dite_eq_right h
    rw [h1, h1, h1]

private lemma extendId_id (z : ℂ) : extendId id z = z := by
  by_cases h : ‖z‖ ≤ 1
  · rw [extendId, dite_eq_left h]; exact discIncl_discPoint z h
  · exact dite_eq_right h

private lemma fixed_boundary {φ : 𝔻 ≃ₜ 𝔻} (hφ : φ ∈ Homeo) {x : 𝔻} (hx : 1 ≤ ‖discIncl x‖) : φ x =
    x := by
  by_contra h
  have h1 : x ∈ fixedSupport φ := by
    rw [fixedSupport_def]
    exact subset_closure h
  have h2 := hφ.2 h1
  simp only [mem_preimage, Metric.mem_ball, dist_zero_right] at h2
  rw [discIncl, LinearIsometryEquiv.norm_map] at hx
  linarith

private lemma extendId_out {φ : 𝔻 ≃ₜ 𝔻} (hφ : φ ∈ Homeo) {z : ℂ} (hz : 1 ≤ ‖z‖) : extendId φ z =
    z := by
  by_cases h : ‖z‖ ≤ 1
  · have h1 : z = discIncl (discPoint z h) := (discIncl_discPoint z h).symm
    rw [h1, extendId_discIncl, fixed_boundary hφ (by rwa [← h1])]
  · exact dite_eq_right h

private lemma extendId_cont {φ : 𝔻 ≃ₜ 𝔻} (hφ : φ ∈ Homeo) : Continuous (extendId φ) := by
  have h1 : ContinuousOn (extendId φ) cDisc := by
    rw [continuousOn_iff_continuous_domRestrict]
    have h2 : Continuous (fun z : cDisc => (⟨planeIso z.1, by
        have := z.2
        rw [Metric.mem_closedBall, dist_zero_right] at this ⊢
        rwa [LinearIsometryEquiv.norm_map]⟩ : 𝔻)) :=
      (planeIso.continuous.comp continuous_subtype_val).subtype_mk _
    refine (discIncl_cont.comp (φ.continuous.comp h2)).congr (fun z => ?_)
    have hz := z.2
    rw [Metric.mem_closedBall, dist_zero_right] at hz
    rw [Set.domRestrict_apply, extendId, dite_eq_left hz]
    rfl
  have h2 : ContinuousOn (extendId φ) {z | 1 ≤ ‖z‖} :=
    continuousOn_id.congr (fun z hz => extendId_out hφ hz)
  have h3 := h1.union_of_isClosed h2 Metric.isClosed_closedBall
    (isClosed_le continuous_const continuous_norm)
  have h4 : cDisc ∪ {z : ℂ | 1 ≤ ‖z‖} = univ := by
    ext z
    simp only [mem_union, Metric.mem_closedBall, dist_zero_right, mem_ofPred_eq, mem_univ, iff_true]
    exact le_total _ _
  rw [h4] at h3
  exact continuousOn_univ.1 h3

/-- The homeomorphism of `ℂ` extending an element of the group. -/
private noncomputable def toDiscHomeo (φ : Homeo) : DiscHomeo where
  f :=
    { toFun := extendId φ.1
      invFun := extendId (φ⁻¹).1
      left_inv := fun z => by
        rw [extendId_comp]
        have : ((φ⁻¹).1 : 𝔻 → 𝔻) ∘ (φ.1 : 𝔻 → 𝔻) = id := by
          funext x; exact φ.1.symm_apply_apply x
        rw [this, extendId_id]
      right_inv := fun z => by
        rw [extendId_comp]
        have : (φ.1 : 𝔻 → 𝔻) ∘ ((φ⁻¹).1 : 𝔻 → 𝔻) = id := by
          funext x; exact φ.1.apply_symm_apply x
        rw [this, extendId_id]
      continuous_toFun := extendId_cont φ.2
      continuous_invFun := extendId_cont (φ⁻¹).2 }
  out := fun _ hz => extendId_out φ.2 hz

private lemma toDiscHomeo_apply (φ : Homeo) (z : ℂ) : (toDiscHomeo φ).f z = extendId φ.1 z := rfl

/-- The extension as a group homomorphism. -/
private noncomputable def toDiscHomeoHom : Homeo →* DiscHomeo where
  toFun := toDiscHomeo
  map_one' := DiscHomeo.ext' (fun z => extendId_id z)
  map_mul' := fun φ ψ => DiscHomeo.ext' (fun z => (extendId_comp φ.1 ψ.1 z).symm)

/-- The measure on the disc. -/
private lemma vol_disc (B : Set 𝔻) : volume B = volume (discIncl '' B) := by
  have h1 : volume B = volume ((↑) '' B : Set (EuclideanSpace ℝ (Fin 2))) :=
    comap_subtype_coe_apply Metric.isClosed_closedBall.measurableSet _ B
  have h2 : discIncl '' B = planeIso ⁻¹' ((↑) '' B) := by
    ext z
    simp only [mem_image, mem_preimage]
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨x, hx, by simp [discIncl]⟩
    · rintro ⟨x, hx, h⟩
      exact ⟨x, hx, by simp [discIncl, h]⟩
  rw [h1, h2]
  exact (planeIso_mp.measure_preimage_equiv (f := planeIso.toHomeomorph.toMeasurableEquiv) _).symm

private lemma discIncl_emb : MeasurableEmbedding discIncl :=
  (planeIso.symm.toHomeomorph.measurableEmbedding).comp
    (MeasurableEmbedding.subtype_coe Metric.isClosed_closedBall.measurableSet)

private lemma range_discIncl : range discIncl = cDisc := by
  ext z
  simp only [mem_range, Metric.mem_closedBall, dist_zero_right]
  exact ⟨fun ⟨x, h⟩ => h ▸ discIncl_norm x, fun h => ⟨discPoint z h, discIncl_discPoint z h⟩⟩

private lemma toDiscHomeo_areaPreserving (φ : Homeo) : AreaPreserving (toDiscHomeo φ) := by
  have hm : Measurable (toDiscHomeo φ).f := (toDiscHomeo φ).f.continuous.measurable
  refine ⟨hm, ?_⟩
  ext A hA
  rw [Measure.map_apply hm hA]
  have hD : MeasurableSet cDisc := Metric.isClosed_closedBall.measurableSet
  rw [← measure_inter_add_sdiff _ hD, ← measure_inter_add_sdiff A hD]
  congr 1
  · have e1 : (toDiscHomeo φ).f ⁻¹' A ∩ cDisc = discIncl '' (φ.1 ⁻¹' (discIncl ⁻¹' A)) := by
      rw [← range_discIncl, ← image_preimage_eq_inter_range]
      congr 1
      ext x
      simp only [mem_preimage, toDiscHomeo_apply, extendId_discIncl]
    have e2 : A ∩ cDisc = discIncl '' (discIncl ⁻¹' A) := by
      rw [← range_discIncl, image_preimage_eq_inter_range]
    rw [e1, e2, ← vol_disc, ← vol_disc]
    exact φ.2.1.measure_preimage (discIncl_emb.measurable hA).nullMeasurableSet
  · congr 1
    ext z
    simp only [mem_sdiff, mem_preimage, Metric.mem_closedBall, dist_zero_right, not_le]
    constructor
    · rintro ⟨h1, h2⟩
      rw [(toDiscHomeo φ).out z h2.le] at h1
      exact ⟨h1, h2⟩
    · rintro ⟨h1, h2⟩
      rw [(toDiscHomeo φ).out z h2.le]
      exact ⟨h1, h2⟩

end

section

open Set MeasureTheory Function
open SimplicityConjecture
open scoped commutatorElement

/-- An element of the group from a homeomorphism of `ℂ` supported in a smaller disc. -/
private noncomputable def ofDiscHomeo (a : DiscHomeo) (ha : AreaPreserving a) {R : ℝ} (hR : R < 1)
    (h : ∀ z, R ≤ ‖z‖ → a.f z = z) : Homeo := by
  refine ⟨{
    toFun := fun x => discPoint (a.f (discIncl x)) (a.norm_le (discIncl_norm x))
    invFun := fun x => discPoint ((a⁻¹).f (discIncl x)) ((a⁻¹).norm_le (discIncl_norm x))
    left_inv := fun x => by
      apply discIncl_inj
      rw [discIncl_discPoint, discIncl_discPoint, DiscHomeo.inv_f, Homeomorph.symm_apply_apply]
    right_inv := fun x => by
      apply discIncl_inj
      rw [discIncl_discPoint, discIncl_discPoint, DiscHomeo.inv_f, Homeomorph.apply_symm_apply]
    continuous_toFun :=
      (planeIso.continuous.comp (a.f.continuous.comp discIncl_cont)).subtype_mk _
    continuous_invFun :=
      (planeIso.continuous.comp ((a⁻¹).f.continuous.comp discIncl_cont)).subtype_mk _ }, ?_, ?_⟩
  · refine ⟨Homeomorph.measurable _, ?_⟩
    ext B hB
    rw [Measure.map_apply (Homeomorph.measurable _) hB, vol_disc, vol_disc]
    have e : discIncl '' ((fun x => discPoint (a.f (discIncl x)) (a.norm_le (discIncl_norm x)))
      ⁻¹' B) =
        a.f ⁻¹' (discIncl '' B) := by
      ext z
      constructor
      · rintro ⟨x, hx, rfl⟩
        exact ⟨_, hx, discIncl_discPoint _ _⟩
      · rintro ⟨y, hy, hyz⟩
        have hz : ‖z‖ ≤ 1 := by
          have h1 : a.f z ∈ cDisc := by rw [← hyz, ← range_discIncl]; exact mem_range_self y
          have h2 : z ∈ a.f ⁻¹' cDisc := h1
          rw [a.preimage_cDisc] at h2
          simpa using h2
        refine ⟨discPoint z hz, ?_, discIncl_discPoint z hz⟩
        rw [mem_preimage]
        have h3 : discPoint (a.f (discIncl (discPoint z hz))) (a.norm_le (discIncl_norm _)) = y :=
          by
          apply discIncl_inj
          rw [discIncl_discPoint, discIncl_discPoint, hyz]
        rw [h3]; exact hy
    exact (congrArg volume e).trans
      ((show MeasurePreserving a.f volume volume from ha).measure_preimage
        (discIncl_emb.measurableSet_image.2 hB).nullMeasurableSet)
  · have h1 : fixedSupport (fun x : 𝔻 => discPoint (a.f (discIncl x)) (a.norm_le (discIncl_norm x)))
      ⊆
        {x : 𝔻 | ‖discIncl x‖ ≤ R} := by
      rw [fixedSupport_def]
      refine closure_minimal ?_ (isClosed_le (continuous_norm.comp discIncl_cont) continuous_const)
      intro x hx
      by_contra h2
      rw [mem_ofPred_eq, not_le] at h2
      apply hx
      apply discIncl_inj
      rw [discIncl_discPoint, h _ h2.le]
    intro x hx
    have h2 : ‖discIncl x‖ ≤ R := h1 hx
    rw [mem_preimage, Metric.mem_ball, dist_zero_right]
    rw [discIncl, LinearIsometryEquiv.norm_map] at h2
    linarith

private lemma ofDiscHomeo_apply (a : DiscHomeo) (ha : AreaPreserving a) {R : ℝ} (hR : R < 1)
    (h : ∀ z, R ≤ ‖z‖ → a.f z = z)
    (x : 𝔻) : discIncl ((ofDiscHomeo a ha hR h).1 x) = a.f (discIncl x) :=
      discIncl_discPoint _ (a.norm_le (discIncl_norm x))

private lemma toDiscHomeoHom_ofDiscHomeo (a : DiscHomeo) (ha : AreaPreserving a)
    {R : ℝ} (hR : R < 1) (h : ∀ z, R ≤ ‖z‖ → a.f z = z) :
    toDiscHomeoHom (ofDiscHomeo a ha hR h) = a := by
  refine DiscHomeo.ext' (fun z => ?_)
  change extendId (ofDiscHomeo a ha hR h).1 z = a.f z
  by_cases hz : ‖z‖ ≤ 1
  · have h1 : z = discIncl (discPoint z hz) := (discIncl_discPoint z hz).symm
    rw [h1, extendId_discIncl, ofDiscHomeo_apply]
  · rw [a.out z (not_le.1 hz).le]
    exact dite_eq_right hz

/-- Every element of the commutator subgroup is a product of commutators. -/
private lemma isCommutatorProduct_of_mem {x : Homeo} (hx : x ∈ commutator Homeo) : ∃ m,
    IsCommutatorProduct m (toDiscHomeoHom x) := by
  rw [commutator_eq_closure] at hx
  induction hx using Subgroup.closure_induction with
  | mem x hx =>
    obtain ⟨a, b, rfl⟩ := hx
    refine ⟨1, fun _ => toDiscHomeoHom a, fun _ => toDiscHomeoHom b, fun _ =>
      ⟨toDiscHomeo_areaPreserving a, toDiscHomeo_areaPreserving b⟩, ?_⟩
    rw [commutatorElement_def]
    simp [letters, mul_assoc]
  | one => exact ⟨0, fun _ => 1, fun _ => 1, fun _ => ⟨AreaPreserving.one, AreaPreserving.one⟩, by
      simp [letters]⟩
  | mul x y _ _ hx hy =>
    obtain ⟨m, hm⟩ := hx
    obtain ⟨m', hm'⟩ := hy
    exact ⟨_, by rw [map_mul]; exact hm.mul hm'⟩
  | inv x _ hx =>
    obtain ⟨m, hm⟩ := hx
    exact ⟨m, by rw [map_inv]; exact hm.inv⟩

private lemma twist_areaPreserving {ψ : ℝ → ℝ} (h : TwistProfile ψ) : AreaPreserving (twist ψ h) :=
    twistMap_measurePreserving h.cont

private lemma cutoff_twistProfile : TwistProfile (cutoff 0) :=
    ⟨(cutoff_cont 0).continuousOn, fun ρ hρ => cutoff_zero (by
  refine le_trans ?_ hρ
  unfold outerRadius; have := innerRadius_le 0; linarith)⟩

private lemma outerRadius_zero_lt : outerRadius 0 < 1 := by
  have := innerRadius_le 0
  unfold outerRadius
  linarith

/-- An element of infinite order. -/
private noncomputable def unitTwist : Homeo := ofDiscHomeo (twist (cutoff 0) cutoff_twistProfile)
    (twist_areaPreserving cutoff_twistProfile)
  outerRadius_zero_lt (fun z hz => by rw [twist_f, twistMap, cutoff_zero hz]; simp)

private lemma unitTwist_pow (k : ℕ) (z : ℂ) (hz : ‖z‖ = innerRadius 0) :
    (toDiscHomeoHom (unitTwist ^ k)).f z = z * Complex.exp ((k : ℂ) * Complex.I) := by
  induction k with
  | zero => rw [pow_zero, map_one, DiscHomeo.one_f]; simp
  | succ k ih =>
    rw [pow_succ', map_mul, DiscHomeo.mul_f, ih, unitTwist, toDiscHomeoHom_ofDiscHomeo, twist_f,
      twistMap]
    have h1 : ‖z * Complex.exp ((k : ℂ) * Complex.I)‖ = innerRadius 0 := by
      rw [norm_mul, hz]
      have := Complex.norm_exp_ofReal_mul_I (k : ℝ)
      push_cast at this
      rw [this, mul_one]
    rw [h1, cutoff_one le_rfl, mul_assoc, ← Complex.exp_add]
    congr 2
    push_cast; ring

private lemma unitTwist_order {k : ℕ} (h : unitTwist ^ k = 1) : k = 0 := by
  by_contra hk
  have h1 := unitTwist_pow k (innerRadius 0 : ℂ) (by
    rw [Complex.norm_real, Real.norm_of_nonneg (innerRadius_pos 0).le])
  rw [h, map_one, DiscHomeo.one_f] at h1
  have h2 : (innerRadius 0 : ℂ) ≠ 0 := by exact_mod_cast (innerRadius_pos 0).ne'
  have h3 : Complex.exp ((k : ℂ) * Complex.I) = 1 := by
    have : (innerRadius 0 : ℂ) * Complex.exp ((k : ℂ) * Complex.I) = innerRadius 0 * 1 := by
      rw [← h1, mul_one]
    exact mul_left_cancel₀ h2 this
  rw [Complex.exp_eq_one_iff] at h3
  obtain ⟨n, hn⟩ := h3
  have h4 : (k : ℂ) = n * (2 * Real.pi) := by
    have : (k : ℂ) * Complex.I = (n * (2 * Real.pi)) * Complex.I := by rw [hn]; ring
    exact mul_right_cancel₀ Complex.I_ne_zero this
  have h5 : (k : ℝ) = n * (2 * Real.pi) := by exact_mod_cast h4
  have hn0 : (n : ℝ) ≠ 0 := by
    intro h6
    rw [h6, zero_mul] at h5
    exact hk (by exact_mod_cast h5)
  apply irrational_pi
  refine ⟨(k : ℚ) / (2 * n), ?_⟩
  push_cast
  rw [h5]; field_simp

end

end BraidValue

namespace SimplicityConjecture

open BraidValue
open scoped commutatorElement

/--
**Simplicity conjecture.** Let $\mathbb{D} \subseteq \mathbb{R}^2$ be the closed unit disc and let
$\omega$ be the restriction of Lebesgue measure to $\mathbb{D}$. The group
$\mathrm{Homeo}_c(\mathbb{D}, \omega)$ of homeomorphisms of $\mathbb{D}$ that preserve $\omega$
and whose support, the closure of the set of non-fixed points, lies in the open unit disc is not
simple: it is trivial or it has a normal subgroup other than the trivial subgroup and the whole
group.

Source: D. Cristofaro-Gardiner, V. Humilière, and S. Seyfaddini, `Proof of the simplicity conjecture`, Annals of Math, 199 (1) 2024. Statement taken from https://github.com/ImperialCollegeLondon/AnnalsChallenge (v1.0.0, e32eb14), AnnalsChallenge/AnnalsOfMathematics/2024-199-1-SimplicityConjecture.lean Via leanprover/lean-eval@38361be, problem `annals_simplicity_conjecture`.
-/
public theorem theorem_1_2 : ¬ IsSimpleGroup Homeo := by
  intro hs
  rcases hs.eq_bot_or_eq_top_of_normal (commutator Homeo) with h | h
  · -- the commutative case
    have hcomm : ∀ x y : Homeo, x * y = y * x := by
      intro x y
      have h1 : ⁅x, y⁆ ∈ commutator Homeo := by
        rw [commutator_eq_closure]
        exact Subgroup.subset_closure ⟨x, y, rfl⟩
      rw [h, Subgroup.mem_bot, commutatorElement_eq_one_iff_mul_comm] at h1
      exact h1
    have hnorm : (Subgroup.zpowers (unitTwist ^ 2)).Normal := ⟨fun x hx y => by
      rw [hcomm y x, mul_inv_cancel_right]; exact hx⟩
    rcases hs.eq_bot_or_eq_top_of_normal (Subgroup.zpowers (unitTwist ^ 2)) with h1 | h1
    · rw [Subgroup.zpowers_eq_bot] at h1
      exact absurd (unitTwist_order h1) (by norm_num)
    · have h2 : unitTwist ∈ Subgroup.zpowers (unitTwist ^ 2) := by rw [h1]; exact Subgroup.mem_top _
      obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.1 h2
      have h3 : unitTwist ^ (2 * k - 1) = 1 := by
        rw [zpow_sub, zpow_mul, zpow_one, show (unitTwist ^ (2 : ℤ)) = unitTwist ^ 2 from by
          norm_cast, hk,
          mul_inv_cancel]
      have h4 : unitTwist ^ (2 * k - 1).natAbs = 1 := by
        rcases Int.natAbs_eq (2 * k - 1) with h5 | h5
        · rw [h5, zpow_natCast] at h3; exact h3
        · rw [h5, zpow_neg, zpow_natCast, inv_eq_one] at h3; exact h3
      have h5 := unitTwist_order h4
      omega
  · obtain ⟨T, hT⟩ := not_all_products
    apply hT
    intro S
    have hψ := infiniteProfile_twistProfile T S
    have h0 : ∀ z, outerRadius 0 ≤ ‖z‖ → (twist (infiniteProfile T S) hψ).f z = z := by
      intro z hz
      rw [twist_f, twistMap, infiniteProfile_out T S hz]
      simp
    have hmem : ofDiscHomeo (twist (infiniteProfile T S) hψ) (twist_areaPreserving hψ)
      outerRadius_zero_lt h0 ∈ commutator Homeo := by
      rw [h]
      exact Subgroup.mem_top _
    have h1 := isCommutatorProduct_of_mem hmem
    rwa [toDiscHomeoHom_ofDiscHomeo] at h1

end SimplicityConjecture

end MathlibExt.Dynamics.SimplicityConjectureWanted
