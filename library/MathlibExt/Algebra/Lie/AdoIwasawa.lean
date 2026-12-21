/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Ado's theorem in characteristic zero, Ado–Iwasawa theorem over an arbitrary field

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
38361be884302c7edce1908c4aef8296eb2cb27e, module `LeanEval.RepresentationTheory.AdoIwasawa` —
adoIwasawa (manifest `manifests/problems/adoIwasawa.toml`, rev 1, submitter Kim Morrison, status
archived). The companion problem `adoCharZero` from the same module is omitted here because it is
already proved as `MathlibExt.Algebra.Lie.LandmarkWanted.ado` —
distributed under the Apache License, Version 2.0. lean-eval ships no
`NOTICE` file. Changes made: converted each `@[eval_problem]` theorem
into a Batteries `theorem_wanted` (data/instance holes into
`def_wanted`), replaced `EvalTools.Markers` with
`Batteries.Util.ProofWanted`, inlined any `LeanEval` helper modules,
and placed the declarations in the `MathlibExt.GroupTheory.AdoIwasawaWanted` namespace. Mathematical
statements are unchanged. Source: Classical Ado theorem; W. Fulton and J. Harris, Representation
Theory: A First Course, Appendix E. See also the Tau Ceti Ado–Iwasawa roadmap,
https://github.com/TauCetiProject/TauCetiRoadmap/pull/102. K. Iwasawa, On the representation of
Lie algebras, Japanese Journal of Mathematics 19 (1948), 405–426. See also the Tau Ceti
Ado–Iwasawa roadmap, https://github.com/TauCetiProject/TauCetiRoadmap/pull/102.
-/

module

public import Mathlib.Algebra.Lie.OfAssociative
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic

import Mathlib.Algebra.Algebra.Bilinear
import Mathlib.Algebra.CharP.Algebra
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Data.Set.Finite.List
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.Tactic.Abel
import Mathlib.Tactic.LinearCombination
import MathlibExt.Algebra.Lie.Ado
import MathlibExt.Algebra.Lie.UniversalEnveloping.Augmentation
import MathlibExt.Algebra.Lie.UniversalEnveloping.Induction
import MathlibExt.Algebra.Lie.UniversalEnveloping.PBW.Basis

/-!
# The Ado–Iwasawa theorem

In positive characteristic, linear dependence of the Frobenius powers of each basis adjoint
gives a central relation in the enveloping algebra. In an ordered PBW word, insert each relation
in its own letter's block. This reduces long words in the quotient while preserving all degree-one
coordinates, so the left regular action of the Lie algebra on this finite quotient is faithful.
In characteristic zero we use Ado's theorem.
-/

@[expose] public section

noncomputable section

namespace MathlibExt.GroupTheory.AdoIwasawaWanted
namespace RepresentationTheory.AdoIwasawa

universe u v

/-- Endomorphisms carry the commutator Lie bracket used in the representation
targets below. Mathlib exposes this as a local instance, but the workspace
generator carries named same-module dependencies rather than `attribute`
commands, so a named instance is needed in generated challenge workspaces. -/
instance moduleEndLieRing (K : Type u) (V : Type v)
    [Field K] [AddCommGroup V] [Module K V] :
    LieRing (Module.End K V) :=
  LieRing.ofAssociativeRing

variable {K L : Type u} [Field K] [LieRing L] [LieAlgebra K L]

open UniversalEnvelopingAlgebra UniversalEnvelopingAlgebra.PBW

attribute [local instance 100] LieRing.ofAssociativeRing

local notation "U" => UniversalEnvelopingAlgebra K L

-- A sequence in finite dimension has a term in the span of strictly earlier terms.
private theorem earlierRelation {M : Type*} [AddCommGroup M] [Module K M] [Module.Finite K M]
    (f : ℕ → M) : ∃ (m : ℕ) (s : Finset ℕ) (c : ℕ → K),
      (∀ j ∈ s, j < m) ∧ f m = ∑ j ∈ s, c j • f j := by
  classical
  have hn : ¬ LinearIndependent K f := by
    intro h
    let n := Module.finrank K M + 1
    have h' := (h.comp (fun i : Fin n => i.val) Fin.val_injective).fintype_card_le_finrank
    simp [n] at h'
  rw [linearIndependent_iff'] at hn
  push Not at hn
  obtain ⟨s, c, hs, i, hi, hci⟩ := hn
  let t := s.filter (fun j => c j ≠ 0)
  have hit : i ∈ t := Finset.mem_filter.mpr ⟨hi, hci⟩
  let m := t.max' ⟨i, hit⟩
  have hm : m ∈ t := Finset.max'_mem _ _
  have hc : c m ≠ 0 := (Finset.mem_filter.mp hm).2
  have ht : ∑ j ∈ t, c j • f j = 0 := by
    rw [← hs]
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro j hj hnj
    have : c j = 0 := by simpa [t, hj] using hnj
    simp [this]
  have hsum := t.sum_erase_add (fun j => c j • f j) hm
  rw [ht] at hsum
  refine ⟨m, t.erase m, fun j => -(c m)⁻¹ * c j, ?_, ?_⟩
  · intro j hj
    obtain ⟨hne, hj⟩ := Finset.mem_erase.mp hj
    exact lt_of_le_of_ne (Finset.le_max' _ _ hj) hne
  · have hcm : c m • f m = -(∑ j ∈ t.erase m, c j • f j) := by
      calc
        c m • f m = (∑ j ∈ t.erase m, c j • f j) + c m • f m - (∑ j ∈ t.erase m, c j • f j) := by
          abel
        _ = _ := by rw [hsum, zero_sub]
    calc
      f m = (c m)⁻¹ • (c m • f m) := by simp [smul_smul, hc]
      _ = ∑ j ∈ t.erase m, (-(c m)⁻¹ * c j) • f j := by
        rw [hcm]
        simp [Finset.smul_sum, smul_smul, Finset.sum_neg_distrib]

-- In characteristic p the commutator with a p-power is an iterated commutator.
private theorem frobeniusCommutator {A : Type*} [Ring A] [Algebra K A] [Nontrivial A]
    (p : ℕ) [Fact p.Prime] [CharP K p] (a : A) (r : ℕ) (x : A) :
    ((LieAlgebra.ad K A a) ^ (p ^ r)) x = a ^ (p ^ r) * x - x * a ^ (p ^ r) := by
  let l := LinearMap.mulLeft K a
  let t := LinearMap.mulRight K a
  have hc : Commute l t := by
    ext y
    exact (mul_assoc a y a).symm
  have he : LieAlgebra.ad K A a = l - t := by ext y; rfl
  have : CharP (Module.End K A) p := by
    let f := algebraMap K (Module.End K A)
    constructor
    intro n
    calc
      (n : Module.End K A) = 0 ↔ f (n : K) = f 0 := by rw [map_natCast, map_zero]
      _ ↔ (n : K) = 0 := f.injective.eq_iff
      _ ↔ p ∣ n := CharP.cast_eq_zero_iff K p n
  have hf : (l - t) ^ (p ^ r) = l ^ (p ^ r) - t ^ (p ^ r) :=
    sub_pow_expChar_pow_of_commute p r hc
  have hpow (n : ℕ) (y : A) : (l ^ n) y = a ^ n * y ∧ (t ^ n) y = y * a ^ n := by
    induction n generalizing y with
    | zero => simp
    | succ n ih =>
      rw [pow_succ l, pow_succ t, mul_apply_eq_comp, mul_apply_eq_comp]
      change (l ^ n) (a * y) = _ ∧ (t ^ n) (y * a) = _
      rw [(ih _).1, (ih _).2]
      constructor
      · simp only [pow_succ, mul_assoc]
      · simp only [pow_succ' a, mul_assoc]
  rw [he, hf, LinearMap.sub_apply, (hpow _ _).1, (hpow _ _).2]

private theorem adGenerator (x y : L) (n : ℕ) :
    (LieAlgebra.ad K U (ι K x) ^ n) (ι K y) = ι K ((LieAlgebra.ad K L x ^ n) y) := by
  induction n generalizing y with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, pow_succ, mul_apply_eq_comp, mul_apply_eq_comp]
    change (LieAlgebra.ad K U (ι K x) ^ n) ⁅ι K x, ι K y⁆ = _
    rw [← LieHom.map_lie, ih]
    rfl

private def relationValue {A : Type*} [Ring A] [Algebra K A] (a : A) (e : ℕ → ℕ)
    (m : ℕ) (s : Finset ℕ) (c : ℕ → K) : A :=
  a ^ e m - ∑ j ∈ s, c j • a ^ e j

private theorem centralRelation [FiniteDimensional K L] (p : ℕ) [Fact p.Prime] [CharP K p]
    (x : L) : ∃ (m : ℕ) (s : Finset ℕ) (c : ℕ → K), (∀ j ∈ s, j < m) ∧
      ∀ u : U, Commute (relationValue (ι K x) (fun j => p ^ (j + 1)) m s c) u := by
  let e := fun j : ℕ => p ^ (j + 1)
  let δ := LieAlgebra.ad K L x
  obtain ⟨m, s, c, hlt, h⟩ := earlierRelation (K := K) (fun j => δ ^ e j)
  let a := ι K x
  let z := relationValue a e m s c
  have : Nontrivial U :=
    ⟨0, 1, fun h => (zero_ne_one : (0 : K) ≠ 1) (by simpa using congrArg (augmentation K L) h)⟩
  have hf (j : ℕ) (y : L) : a ^ e j * ι K y - ι K y * a ^ e j = ι K ((δ ^ e j) y) :=
    (frobeniusCommutator (K := K) p a (j + 1) (ι K y)).symm.trans (adGenerator x y (e j))
  have hz (y : L) : Commute z (ι K y) := by
    change (a ^ e m - ∑ j ∈ s, c j • a ^ e j) * ι K y =
      ι K y * (a ^ e m - ∑ j ∈ s, c j • a ^ e j)
    have hy := congrArg (fun t : Module.End K L => ι K (t y)) h
    have hsum : a ^ e m * ι K y - ι K y * a ^ e m =
        ∑ j ∈ s, c j • (a ^ e j * ι K y - ι K y * a ^ e j) := by
      simpa only [hf, LinearMap.sum_apply, LinearMap.smul_apply, map_sum, map_smul] using hy
    simp only [sub_mul, mul_sub, Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm]
    simp only [smul_sub, Finset.sum_sub_distrib] at hsum
    linear_combination (norm := abel) hsum
  refine ⟨m, s, c, hlt, ?_⟩
  intro u
  induction u using UniversalEnvelopingAlgebra.induction K L with
  | algebraMap r => exact (Algebra.commutes r z).symm
  | ι y => exact hz y
  | mul _ _ ha hb => exact ha.mul_right hb
  | add _ _ ha hb => exact ha.add_right hb

-- Split an ordered word into the letters below i, the entire block of i's, and those above i.
private theorem splitBlock {I : Type*} [LinearOrder I] (i : I) (w : List I)
    (hw : w.Pairwise (· ≤ ·)) : ∃ l r : List I,
      w = l ++ List.replicate (w.count i) i ++ r ∧ (∀ a ∈ l, a < i) ∧ ∀ a ∈ r, i < a := by
  induction w with
  | nil => exact ⟨[], [], by simp⟩
  | cons a w ih =>
    obtain ⟨ha, hw'⟩ := List.pairwise_cons.mp hw
    rcases lt_trichotomy a i with h | rfl | h
    · obtain ⟨l, r, he, hl, hr⟩ := ih hw'
      refine ⟨a :: l, r, ?_, ?_, hr⟩
      · simpa [List.count_cons, h.ne, Ne.symm h.ne] using congrArg (List.cons a) he
      · simpa using And.intro h hl
    · obtain ⟨l, r, he, hl, hr⟩ := ih hw'
      have hempty : l = [] := by
        cases l with
        | nil => rfl
        | cons v vs =>
          exact False.elim ((not_lt_of_ge (ha v (by rw [he]; simp))) (hl v (by simp)))
      subst l
      simp only [List.nil_append] at he
      refine ⟨[], r, ?_, by simp, hr⟩
      simpa [List.count_cons, List.replicate_succ] using congrArg (List.cons a) he
    · have hn : i ∉ a :: w := by
        intro hi
        rcases List.mem_cons.mp hi with h' | h'
        · exact h.ne h'
        · exact (not_le_of_gt h) (ha i h')
      refine ⟨[], a :: w, ?_, by simp, ?_⟩
      · simp [List.count_eq_zero.mpr hn]
      · intro v hv
        rcases List.mem_cons.mp hv with rfl | hv
        · exact h
        · exact lt_of_lt_of_le h (ha v hv)

private theorem orderedBlock {I : Type*} [LinearOrder I] {l r : List I} {i : I}
    (hl : l.Pairwise (· ≤ ·)) (hr : r.Pairwise (· ≤ ·))
    (h₁ : ∀ a ∈ l, a < i) (h₂ : ∀ a ∈ r, i < a) (n : ℕ) :
    (l ++ List.replicate n i ++ r).Pairwise (· ≤ ·) := by
  simp only [List.pairwise_append, List.mem_append, List.mem_replicate]
  grind

private theorem wordPower {d : ℕ} (b : Module.Basis (Fin d) K L) (i : Fin d) (n : ℕ) :
    basisWord b (List.replicate n i) = ι K (b i) ^ n := by
  induction n with
  | zero => simp
  | succ n ih => simp [List.replicate_succ, pow_succ', ih]

private theorem degreeOne_long {d : ℕ} (b : Module.Basis (Fin d) K L) (w : List (Fin d))
    (hw : w.Pairwise (· ≤ ·)) (hn : 2 ≤ w.length) : degreeOneProjection b (basisWord b w) = 0 := by
  let v : OrderedWord (Fin d) := ⟨w, hw⟩
  unfold degreeOneProjection
  rw [LinearMap.comp_apply, pbwCoordinates_basisWord, normalize_ordered b v,
    Finsupp.linearCombination_single, one_smul]
  have hlen : 2 ≤ v.val.length := hn
  generalize v.val = ws at hlen ⊢
  cases ws with
  | nil => rfl
  | cons i ws =>
    cases ws with
    | nil => simp at hlen
    | cons j ws => rfl

-- Slide the central relation between two parts of a word; no commutations of letters are needed.
private theorem slide {d : ℕ} (b : Module.Basis (Fin d) K L) (i : Fin d) (e : ℕ → ℕ)
    (m : ℕ) (s : Finset ℕ) (c : ℕ → K)
    (hz : ∀ u : U, Commute (relationValue (ι K (b i)) e m s c) u)
    (l r : List (Fin d)) :
    basisWord b (l ++ r) * relationValue (ι K (b i)) e m s c =
      basisWord b (l ++ List.replicate (e m) i ++ r) -
        ∑ j ∈ s, c j • basisWord b (l ++ List.replicate (e j) i ++ r) := by
  rw [basisWord_append, mul_assoc, ← (hz _).eq, ← mul_assoc]
  simp only [relationValue, basisWord_append, wordPower, mul_sub, sub_mul, Finset.mul_sum,
    Finset.sum_mul, mul_smul_comm, smul_mul_assoc]

private theorem spanAllWords {d : ℕ} (b : Module.Basis (Fin d) K L) (T : Submodule K U)
    (h : ∀ v : OrderedWord (Fin d), basisWord b v.val ∈ T) (u : U) : u ∈ T := by
  have hle : Submodule.span K (Set.range (orderedWordValue b)) ≤ T :=
    Submodule.span_le.mpr (by rintro _ ⟨v, rfl⟩; exact h v)
  rw [orderedWord_spanning] at hle
  exact hle Submodule.mem_top

private theorem annihilateRelation {d : ℕ} (b : Module.Basis (Fin d) K L) (i : Fin d)
    (e : ℕ → ℕ) (he : ∀ j, 2 ≤ e j) (m : ℕ) (s : Finset ℕ) (c : ℕ → K)
    (hz : ∀ u : U, Commute (relationValue (ι K (b i)) e m s c) u) (u : U) :
    degreeOneProjection b (u * relationValue (ι K (b i)) e m s c) = 0 := by
  let z := relationValue (ι K (b i)) e m s c
  refine spanAllWords b (LinearMap.ker ((degreeOneProjection b).comp (LinearMap.mulRight K z))) ?_ u
  intro ⟨w, hw⟩
  obtain ⟨l, r, heq, h₁, h₂⟩ := splitBlock i w hw
  have ho := hw
  rw [heq] at ho
  obtain ⟨hlm, hr, -⟩ := List.pairwise_append.mp ho
  obtain ⟨hl, -, -⟩ := List.pairwise_append.mp hlm
  have hword (j : ℕ) : degreeOneProjection b
      (basisWord b ((l ++ List.replicate (w.count i) i) ++ List.replicate (e j) i ++ r)) = 0 := by
    rw [List.append_assoc l, ← List.replicate_add]
    exact degreeOne_long b _ (orderedBlock hl hr h₁ h₂ _) (by simp; have := he j; omega)
  change degreeOneProjection b (basisWord b w * relationValue _ _ _ _ _) = 0
  rw [heq, slide b i e m s c hz, map_sub, map_sum, hword]
  simp only [map_smul, hword, smul_zero, Finset.sum_const_zero, sub_zero]

private def multiples {d : ℕ} (z : Fin d → U) : Submodule K U :=
  Submodule.span K {v | ∃ (u : U) (i : Fin d), u * z i = v}

private theorem memMultiples {d : ℕ} (z : Fin d → U) (u : U) (i : Fin d) :
    u * z i ∈ multiples z := Submodule.subset_span ⟨u, i, rfl⟩

private theorem leftStable {d : ℕ} (z : Fin d → U) (a : U) {v : U}
    (hv : v ∈ multiples z) : a * v ∈ multiples z := by
  refine Submodule.span_induction (p := fun v _ => a * v ∈ multiples z) ?_ ?_ ?_ ?_ hv
  · rintro _ ⟨u, i, rfl⟩
    rw [← mul_assoc]
    exact memMultiples z _ i
  · simp
  · intro x y _ _ hx hy
    simpa [mul_add] using (multiples z).add_mem hx hy
  · intro c x _ hx
    simpa [mul_smul_comm] using (multiples z).smul_mem c hx

private def quotientAction {d : ℕ} (z : Fin d → U) : L →ₗ⁅K⁆ Module.End K (U ⧸ multiples z) :=
  let P := multiples z
  { toLinearMap :=
      { toFun := fun x => P.mapQ P (LinearMap.mulLeft K (ι K x)) (fun _ hv => leftStable z _ hv)
        map_add' := by
          intro x y
          ext u
          change P.mkQ (ι K (x + y) * u) = _
          simp only [map_add, add_mul]
          rfl
        map_smul' := by
          intro c x
          ext u
          change P.mkQ (ι K (c • x) * u) = _
          simp only [map_smul, smul_mul_assoc]
          rfl }
    map_lie' := by
      intro x y
      ext u
      change P.mkQ (ι K ⁅x, y⁆ * u) = P.mkQ (ι K x * (ι K y * u)) - P.mkQ (ι K y * (ι K x * u))
      rw [LieHom.map_lie, Ring.lie_def, sub_mul, map_sub, mul_assoc, mul_assoc] }

private theorem sumCounts {d : ℕ} (w : List (Fin d)) : ∑ i : Fin d, w.count i = w.length := by
  induction w with
  | nil => simp
  | cons a w ih => simp [List.count_cons, Finset.sum_add_distrib, ih]

-- Degree reduction terminates because the relation for each generator has strictly lower powers.
private theorem finiteQuotient {d : ℕ} (b : Module.Basis (Fin d) K L) (e : ℕ → ℕ)
    (m : Fin d → ℕ) (s : Fin d → Finset ℕ) (c : Fin d → ℕ → K)
    (hlt : ∀ i j, j ∈ s i → e j < e (m i))
    (hz : ∀ i (u : U), Commute (relationValue (ι K (b i)) e (m i) (s i) (c i)) u) :
    Module.Finite K (U ⧸ multiples (fun i => relationValue (ι K (b i)) e (m i) (s i) (c i))) := by
  classical
  let z := fun i => relationValue (ι K (b i)) e (m i) (s i) (c i)
  let Q := multiples z
  let B := (∑ i, e (m i)) + 1
  let short := (fun w => Q.mkQ (basisWord b w)) '' {w : List (Fin d) | w.length < B}
  let T := Submodule.span K short
  let _ : Module.Finite K T := Module.Finite.span_of_finite K ((List.finite_length_lt _ B).image _)
  have hall (w : List (Fin d)) (hw : w.Pairwise (· ≤ ·)) : Q.mkQ (basisWord b w) ∈ T := by
    induction hlen : w.length using Nat.strong_induction_on generalizing w with
    | ind n ih =>
      by_cases hshort : w.length < B
      · exact Submodule.subset_span ⟨w, hshort, rfl⟩
      have hex : ∃ i, e (m i) ≤ w.count i := by
        by_contra! hn
        have hle := Finset.sum_le_sum (s := Finset.univ) (fun i _ => (hn i).le)
        rw [sumCounts] at hle
        dsimp [B] at hshort
        omega
      obtain ⟨i, hi⟩ := hex
      obtain ⟨l, r, heq, h₁, h₂⟩ := splitBlock i w hw
      have ho := hw
      rw [heq] at ho
      obtain ⟨hlm, hr, -⟩ := List.pairwise_append.mp ho
      obtain ⟨hl, -, -⟩ := List.pairwise_append.mp hlm
      let k := w.count i - e (m i)
      let pre := l ++ List.replicate k i
      have hew : pre ++ List.replicate (e (m i)) i ++ r = w := by
        dsimp only [pre]
        rw [List.append_assoc l (List.replicate k i) (List.replicate (e (m i)) i),
          ← List.replicate_add, show k + e (m i) = w.count i from Nat.sub_add_cancel hi]
        exact heq.symm
      have hklen := congrArg List.length hew
      simp only [List.length_append, List.length_replicate] at hklen
      have hlow (j : ℕ) (hj : j ∈ s i) :
          Q.mkQ (basisWord b (pre ++ List.replicate (e j) i ++ r)) ∈ T := by
        apply ih _ _ _ _ rfl
        · simp only [List.length_append, List.length_replicate]
          have := hlt i j hj
          omega
        · dsimp [pre]
          rw [List.append_assoc l, ← List.replicate_add]
          exact orderedBlock hl hr h₁ h₂ _
      have hrel := slide b i e (m i) (s i) (c i) (hz i) pre r
      rw [hew] at hrel
      have hq : Q.mkQ (basisWord b (pre ++ r) * z i) = 0 :=
        (Submodule.Quotient.mk_eq_zero Q).mpr (memMultiples z _ i)
      change Q.mkQ (basisWord b (pre ++ r) * relationValue _ _ _ _ _) = 0 at hq
      rw [hrel, map_sub, map_sum, sub_eq_zero] at hq
      rw [hq]
      exact T.sum_mem fun j hj => by rw [map_smul]; exact T.smul_mem _ (hlow j hj)
  apply Module.Finite.of_surjective T.subtype
  intro v
  obtain ⟨u, rfl⟩ := Submodule.Quotient.mk_surjective Q v
  exact ⟨⟨_, spanAllWords b (T.comap Q.mkQ) (fun w => hall w.val w.property) u⟩, rfl⟩

private theorem positiveCharacteristic [FiniteDimensional K L]
    (p : ℕ) [Fact p.Prime] [CharP K p] :
    ∃ (V : Type u) (_ : AddCommGroup V) (_ : Module K V) (_ : FiniteDimensional K V)
      (ρ : L →ₗ⁅K⁆ Module.End K V), Function.Injective ρ := by
  classical
  let b := Module.finBasis K L
  let e := fun j : ℕ => p ^ (j + 1)
  choose m s c hlt hz using fun i => centralRelation (K := K) p (b i)
  let z := fun i => relationValue (ι K (b i)) e (m i) (s i) (c i)
  have hp : Nat.Prime p := Fact.out
  have he (j : ℕ) : 2 ≤ e j := by
    calc
      2 ≤ p := hp.two_le
      _ = p ^ 1 := (pow_one p).symm
      _ ≤ p ^ (j + 1) := Nat.pow_le_pow_right hp.pos (by omega)
  let Q := multiples z
  let _ : Module.Finite K (U ⧸ Q) := finiteQuotient b e m s c
    (fun i j hj => Nat.pow_lt_pow_right hp.one_lt (by have := hlt i j hj; omega)) hz
  refine ⟨U ⧸ Q, inferInstance, inferInstance, inferInstance, quotientAction z, ?_⟩
  have hker : Q ≤ LinearMap.ker (degreeOneProjection b) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨u, i, rfl⟩
    exact annihilateRelation b i e he _ _ _ (hz i) u
  intro x y hxy
  have h := LinearMap.congr_fun hxy (Q.mkQ 1)
  change Q.mkQ (ι K x * 1) = Q.mkQ (ι K y * 1) at h
  rw [mul_one, mul_one] at h
  have hmem : ι K (x - y) ∈ Q := by
    rw [map_sub]
    exact (Submodule.Quotient.eq Q).mp h
  apply sub_eq_zero.mp
  exact (LinearMap.congr_fun (degreeOneProjection_comp_ι b) (x - y)).symm.trans (hker hmem)

/-- **Ado–Iwasawa theorem.** Let $K$ be a field and let $L$ be a finite-dimensional Lie algebra
over $K$. Then $L$ has a faithful finite-dimensional representation: there are a
finite-dimensional vector space $V$ over $K$ and an injective homomorphism of Lie algebras over
$K$ from $L$ to the Lie algebra of $K$-linear endomorphisms of $V$ with the commutator bracket.

Source: K. Iwasawa, On the representation of Lie algebras, Japanese Journal of Mathematics 19
(1948), 405–426. See also the Tau Ceti Ado–Iwasawa roadmap,
https://github.com/TauCetiProject/TauCetiRoadmap/pull/102. Via leanprover/lean-eval@38361be, problem
`adoIwasawa`. -/
public theorem adoIwasawa [FiniteDimensional K L] :
    ∃ (V : Type u) (_ : AddCommGroup V) (_ : Module K V) (_ : FiniteDimensional K V)
      (ρ : L →ₗ⁅K⁆ Module.End K V), Function.Injective ρ := by
  rcases CharP.exists' K with h | ⟨p, hp, h⟩
  · obtain ⟨n, ρ, hρ⟩ := MathlibExt.Algebra.Lie.LandmarkWanted.ado (K := K) (L := L)
    exact ⟨Fin n → K, inferInstance, inferInstance, inferInstance, ρ, hρ⟩
  · exact positiveCharacteristic (K := K) (L := L) p

end RepresentationTheory.AdoIwasawa

end MathlibExt.GroupTheory.AdoIwasawaWanted
