/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.FreeMonoid.Basic
public import Mathlib.Algebra.MonoidAlgebra.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.DivisionRing
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Counting relations in a filtered algebra on two generators

Split a polynomial into its constant and the two tails obtained by removing an initial letter.
After truncation, both tails of a relation depend on the *same* right multiplier. This gives a
lower bound on the dimension of a quotient even when the relations are not homogeneous.
-/

noncomputable section

namespace MathlibExt.GroupTheory.BinaryNilpotentProduct

open MonoidAlgebra Module

local notation "k" => ZMod 2
local notation "P" => MonoidAlgebra k (FreeMonoid Bool)

/-- A generator of the free associative algebra over the two-element field. -/
@[expose] public def letter (s : Bool) : P := single (FreeMonoid.of s) 1

/-- The span of words of length at least `n`, built by prefixing one letter at a time. -/
@[expose] public def level : ℕ → Submodule k P
  | 0 => ⊤
  | n + 1 => Submodule.span k {x | ∃ s a, a ∈ level n ∧ x = letter s * a}

/-- Induction by linearity and prefixing generators, starting with the empty word. -/
public lemma word_induction {p : P → Prop} (one : p 1) (step : ∀ s x, p x → p (letter s * x))
    (add : ∀ x y, p x → p y → p (x + y)) (smul : ∀ (c : k) x, p x → p (c • x))
    (x : P) : p x := by
  induction x using MonoidAlgebra.induction_linear with
  | zero => simpa using smul 0 1 one
  | add _ _ hx hy => exact add _ _ hx hy
  | single w c =>
    induction w using FreeMonoid.inductionOn' with
    | one =>
      have h := smul c 1 one
      change p (c • (single 1 1 : P)) at h
      simpa using h
    | of_mul s w ih => simpa [letter] using step s _ ih

private lemma prefix_mem {n : ℕ} (s : Bool) {x : P} (hx : x ∈ level n) :
    letter s * x ∈ level (n + 1) := by
  rw [level]
  exact Submodule.subset_span ⟨s, x, hx, rfl⟩

private lemma descending : Antitone level := by
  apply antitone_nat_of_succ_le
  intro n
  induction n with
  | zero => change level 1 ≤ ⊤; exact le_top
  | succ n ih =>
    rw [level]
    apply Submodule.span_le.mpr
    rintro _ ⟨s, x, hx, rfl⟩
    exact prefix_mem s (ih hx)

/-- Each generator has positive degree. -/
public lemma letter_mem (s : Bool) : letter s ∈ level 1 := by
  simpa using prefix_mem (n := 0) s (x := 1) (by simp [level])

/-- Lower degree bounds add under multiplication. -/
public lemma mul_mem_level {m n : ℕ} {a b : P} (ha : a ∈ level m) (hb : b ∈ level n) :
    a * b ∈ level (m + n) := by
  induction m generalizing a with
  | zero =>
    rw [zero_add]
    clear ha
    refine word_induction (p := fun x => x * b ∈ level n) ?_ ?_ ?_ ?_ a
    · simpa using hb
    · intro s x hx
      rw [mul_assoc]
      exact descending (Nat.le_succ n) (prefix_mem s hx)
    · intro x y hx hy
      rw [add_mul]
      exact (level n).add_mem hx hy
    · intro c x hx
      rw [smul_mul_assoc]
      exact (level n).smul_mem c hx
  | succ m ih =>
    rw [level] at ha
    rw [Nat.succ_add]
    induction ha using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨s, y, hy, rfl⟩ := hx
      rw [mul_assoc]
      exact prefix_mem s (ih hy)
    | zero => simp
    | add _ _ _ _ h₁ h₂ => rw [add_mul]; exact Submodule.add_mem _ h₁ h₂
    | smul _ _ _ h => rw [smul_mul_assoc]; exact Submodule.smul_mem _ _ h

variable (I : Submodule k P)

private abbrev T := k × (P ⧸ I) × (P ⧸ I)

private def splitWord (w : FreeMonoid Bool) : T I :=
  match w.toList with
  | [] => (1, 0, 0)
  | false :: l => (0, I.mkQ (single (.ofList l) 1), 0)
  | true :: l => (0, 0, I.mkQ (single (.ofList l) 1))

private def split : P →ₗ[k] T I :=
  (Finsupp.linearCombination k (splitWord I)).comp (coeffLinearEquiv k).toLinearMap

private lemma split_single (w : FreeMonoid Bool) (c : k) :
    split I (single w c) = c • splitWord I w := by
  change Finsupp.linearCombination k (splitWord I) (Finsupp.single w c) = _
  rw [Finsupp.linearCombination_single]

private lemma split_prefix (s : Bool) (x : P) :
    split I (letter s * x) = if s then (0, 0, I.mkQ x) else (0, I.mkQ x, 0) := by
  induction x using MonoidAlgebra.induction_linear with
  | zero => cases s <;> simp <;> rfl
  | add x y hx hy => cases s <;> simp [mul_add, hx, hy]
  | single w c =>
    rw [letter, single_mul_single, one_mul, split_single]
    cases s <;> simp [splitWord, Prod.smul_mk, -Submodule.mkQ_apply, ← map_smul]

private lemma split_surjective : Function.Surjective (split I) := by
  rintro ⟨c, a, b⟩
  obtain ⟨x, rfl⟩ := I.mkQ_surjective a
  obtain ⟨y, rfl⟩ := I.mkQ_surjective b
  refine ⟨single 1 c + letter false * x + letter true * y, ?_⟩
  simp [split_single, split_prefix, splitWord, Prod.smul_mk]

private lemma split_zero (s : Bool) {x : P} (hx : x ∈ I) : split I (letter s * x) = 0 := by
  have h : I.mkQ x = 0 := (Submodule.Quotient.mk_eq_zero I).mpr hx
  rw [split_prefix, h]
  split_ifs <;> rfl

private lemma split_level {n : ℕ} (h : level n ≤ I) : level (n + 1) ≤ (split I).ker := by
  rw [level]
  apply Submodule.span_le.mpr
  rintro _ ⟨s, x, hx, rfl⟩
  exact split_zero I s (h hx)

private lemma split_mul {x y : P} (hx : x ∈ level 1) (hy : ∀ z, z * y ∈ I) :
    split I (x * y) = 0 := by
  rw [level] at hx
  induction hx using Submodule.span_induction with
  | mem a ha =>
    obtain ⟨s, z, _, rfl⟩ := ha
    rw [mul_assoc]
    exact split_zero I s (hy z)
  | zero => simp
  | add _ _ _ _ h₁ h₂ => simp [add_mul, h₁, h₂]
  | smul _ _ _ h => simp [h]

variable {ι : Type} (r : ι → P)

private def rels : Submodule k P :=
  Submodule.span k {x | ∃ i a b, x = a * (r i * b)}

private lemma rel_mem (i : ι) (a b : P) : a * (r i * b) ∈ rels r :=
  Submodule.subset_span ⟨i, a, b, rfl⟩

private lemma left_stable (a : P) {x : P} (hx : x ∈ rels r) : a * x ∈ rels r := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨i, u, v, rfl⟩ := hx
    rw [← mul_assoc]
    exact rel_mem r i _ _
  | zero => simp
  | add _ _ _ _ h₁ h₂ => rw [mul_add]; exact (rels r).add_mem h₁ h₂
  | smul _ _ _ h => rw [mul_smul_comm]; exact (rels r).smul_mem _ h

private abbrev trunc (n : ℕ) := rels r ⊔ level n
private abbrev dim (n : ℕ) := finrank k (P ⧸ trunc r n)

private lemma finite_trunc [Module.Finite k (P ⧸ rels r)] (n : ℕ) :
    Module.Finite k (P ⧸ trunc r n) := by
  let f := (rels r).liftQ (trunc r n).mkQ (by rw [Submodule.ker_mkQ]; exact le_sup_left)
  apply Module.Finite.of_surjective f
  intro x
  obtain ⟨y, rfl⟩ := (trunc r n).mkQ_surjective x
  exact ⟨(rels r).mkQ y, rfl⟩

private def tails (n : ℕ) (i : ι) : P →ₗ[k] T (trunc r n) :=
  (split (trunc r n)).comp (LinearMap.mulLeft k (r i))

private lemma tails_ker {i : ι} {d : ℕ} (hd : 1 ≤ d) (hr : r i ∈ level d) (n : ℕ) :
    trunc r (n + 1 - d) ≤ (tails r n i).ker := by
  apply sup_le
  · intro x hx
    exact split_mul _ (descending hd hr) (fun z => Submodule.mem_sup_left (left_stable r z hx))
  · intro x hx
    have hx' := mul_mem_level hr hx
    exact split_level (trunc r n) (n := n) le_sup_right
      (descending (show n + 1 ≤ d + (n + 1 - d) by omega) hx')

private lemma tails_rank [Module.Finite k (P ⧸ rels r)] {i : ι} {d : ℕ} (hd : 1 ≤ d)
    (hr : r i ∈ level d) (n : ℕ) :
    finrank k (tails r n i).range ≤ dim r (n + 1 - d) := by
  let J := trunc r (n + 1 - d)
  let f := J.liftQ (tails r n i) (tails_ker r hd hr n)
  have := finite_trunc r (n + 1 - d)
  have := finite_trunc r n
  have h : (tails r n i).range ≤ f.range := by
    rintro _ ⟨x, rfl⟩
    exact ⟨J.mkQ x, rfl⟩
  exact (Submodule.finrank_mono h).trans (LinearMap.finrank_range_le f)

private lemma split_le (n : ℕ) (s : Finset ι) (hs : ∀ i, i ∉ s → r i ∈ level (n + 1)) :
    trunc r (n + 1) ≤ (s.sup fun i => (tails r n i).range).comap (split (trunc r n)) := by
  let U := s.sup fun i => (tails r n i).range
  have hz {x : P} (h : x ∈ level (n + 1)) : split (trunc r n) x = 0 :=
    split_level (trunc r n) (n := n) le_sup_right h
  apply sup_le
  · apply Submodule.span_le.mpr
    rintro _ ⟨i, a, b, rfl⟩
    change split (trunc r n) (a * (r i * b)) ∈ U
    refine word_induction (p := fun x => split (trunc r n) (x * (r i * b)) ∈ U) ?_ ?_ ?_ ?_ a
    · rw [one_mul]
      by_cases hi : i ∈ s
      · have hu : (tails r n i).range ≤ U :=
          Finset.le_sup (f := fun j => (tails r n j).range) hi
        exact hu ⟨b, rfl⟩
      · rw [hz (mul_mem_level (n := 0) (hs i hi) (show b ∈ level 0 by simp [level]))]
        exact U.zero_mem
    · intro t x _
      rw [mul_assoc, split_zero _ t (Submodule.mem_sup_left (rel_mem r i x b))]
      exact U.zero_mem
    · intro x y hx hy
      rw [add_mul, map_add]
      exact U.add_mem hx hy
    · intro c x hx
      rw [smul_mul_assoc, map_smul]
      exact U.smul_mem c hx
  · intro x hx
    change split (trunc r n) x ∈ U
    rw [hz hx]
    exact U.zero_mem

private lemma rank_sup {V : Type} [AddCommGroup V] [Module k V] [Module.Finite k V]
    (U : ι → Submodule k V) (s : Finset ι) :
    finrank k ↥(s.sup U) ≤ ∑ i ∈ s, finrank k (U i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sup_empty, finrank_bot, Finset.sum_empty]
  | @insert i s hi ih =>
    rw [Finset.sup_insert, Finset.sum_insert hi]
    exact (Submodule.finrank_add_le_finrank_add_finrank (U i) (s.sup U)).trans
      (Nat.add_le_add_left ih _)

-- Modulo the simultaneous tail images, splitting descends to the next truncation. Assuming
-- finite dimension only for the contradiction makes all these truncations finite-dimensional.
private lemma counting [Module.Finite k (P ⧸ rels r)] (d : ι → ℕ) (hd : ∀ i, 2 ≤ d i)
    (hr : ∀ i, r i ∈ level (d i)) (n : ℕ) (s : Finset ι) (hs : ∀ i, i ∉ s → n + 1 ≤ d i) :
    1 + 2 * dim r n ≤ dim r (n + 1) + ∑ i ∈ s, dim r (n + 1 - d i) := by
  have := finite_trunc r n
  have := finite_trunc r (n + 1)
  let U := s.sup fun i => (tails r n i).range
  let f := (trunc r (n + 1)).mapQ U (split (trunc r n))
    (split_le r n s fun i hi => descending (hs i hi) (hr i))
  have hf : Function.Surjective f := by
    intro x
    obtain ⟨y, rfl⟩ := U.mkQ_surjective x
    obtain ⟨z, rfl⟩ := split_surjective (trunc r n) y
    exact ⟨(trunc r (n + 1)).mkQ z, rfl⟩
  have hu : finrank k U ≤ ∑ i ∈ s, dim r (n + 1 - d i) :=
    (rank_sup (fun i => (tails r n i).range) s).trans (Finset.sum_le_sum fun i _ =>
      tails_rank r (Nat.le_trans (by decide : 1 ≤ 2) (hd i)) (hr i) n)
  have he := U.finrank_quotient_add_finrank
  rw [show finrank k (T (trunc r n)) = 1 + 2 * dim r n by
    unfold T dim
    rw [finrank_prod, finrank_prod, finrank_self, two_mul]] at he
  rw [← he]
  exact Nat.add_le_add (LinearMap.finrank_le_finrank_of_surjective hf) hu

private lemma growth (D : ℕ → ℕ) (d : ι → ℕ) (hd : ∀ i, 2 ≤ d i) (hzero : D 0 = 0)
    (h : ∀ n, ∃ s : Finset ι, (∑ i ∈ s, (3 / 5 : ℚ) ^ d i) ≤ 1 / 10 ∧
      1 + 2 * D n ≤ D (n + 1) + ∑ i ∈ s, D (n + 1 - d i)) (n : ℕ) :
    1 + (5 / 3 : ℚ) * D n ≤ D (n + 1) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    have lag (m : ℕ) : (D (n - m) : ℚ) ≤ (3 / 5 : ℚ) ^ m * D n := by
      induction m with
      | zero => simp
      | succ m hm =>
        by_cases hmn : m < n
        · have hstep := ih (n - (m + 1)) (by omega)
          rw [show n - (m + 1) + 1 = n - m by omega] at hstep
          rw [pow_succ]
          linarith
        · rw [Nat.sub_eq_zero_of_le (by omega : n ≤ m + 1), hzero, Nat.cast_zero]
          positivity
    obtain ⟨s, hs, hc⟩ := h n
    have he : (3 / 5 : ℚ) * (∑ i ∈ s, (D (n + 1 - d i) : ℚ)) ≤ 1 / 10 * D n := by
      refine le_trans ?_ (mul_le_mul_of_nonneg_right hs (Nat.cast_nonneg _))
      rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_le_sum fun i _ => ?_
      obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (show d i ≠ 0 by have := hd i; omega)
      rw [hm, Nat.succ_sub_succ_eq_sub, pow_succ']
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (lag m) (by norm_num)
    have hc' : (1 : ℚ) + 2 * D n ≤ D (n + 1) + ∑ i ∈ s, (D (n + 1 - d i) : ℚ) := by
      exact_mod_cast hc
    linarith [Nat.cast_nonneg (α := ℚ) (D n)]

/-- In the free algebra on two generators over `𝔽₂`, let relation `r i` consist of words of
length at least `d i ≥ 2`. Suppose that, for each `n`, a finite set of indices containing
all `i` with `d i ≤ n` has total weight at most `1/10`, where index `i` weighs `(3/5)^(d i)`.
Then some left ideal containing every right multiple of each relation has infinite codimension. -/
public theorem exists_infinite_quotient (d : ι → ℕ) (hd : ∀ i, 2 ≤ d i)
    (hr : ∀ i, r i ∈ level (d i))
    (hb : ∀ n : ℕ, ∃ s : Finset ι, (∀ i, i ∉ s → n + 1 ≤ d i) ∧
      (∑ i ∈ s, (3 / 5 : ℚ) ^ d i) ≤ 1 / 10) :
    ∃ I : Submodule k P, (∀ a x, x ∈ I → a * x ∈ I) ∧ (∀ i x, r i * x ∈ I) ∧
      ¬ Module.Finite k (P ⧸ I) := by
  refine ⟨rels r, fun a _ hx => left_stable r a hx, fun i x => ?_, ?_⟩
  · simpa using rel_mem r i 1 x
  intro hfin
  have hzero : dim r 0 = 0 := by
    have hsub : Subsingleton (P ⧸ trunc r 0) := by
      apply subsingleton_of_forall_eq 0
      intro x
      obtain ⟨y, rfl⟩ := (trunc r 0).mkQ_surjective x
      exact (Submodule.Quotient.mk_eq_zero _).mpr (Submodule.mem_sup_right (by simp [level]))
    exact finrank_zero_of_subsingleton
  have hstep := growth (dim r) d hd hzero (fun n => by
    obtain ⟨s, hs, hwt⟩ := hb n
    exact ⟨s, hwt, counting r d hd hr n s hs⟩)
  have lower (n : ℕ) : n ≤ dim r n := by
    induction n with
    | zero => exact Nat.zero_le _
    | succ n ih =>
      have hl : (n : ℚ) ≤ dim r n := by exact_mod_cast ih
      have hu : (n : ℚ) + 1 ≤ dim r (n + 1) := by linarith [hstep n, Nat.cast_nonneg (α := ℚ) n]
      exact_mod_cast hu
  let n := finrank k (P ⧸ rels r) + 1
  let f := (rels r).liftQ (trunc r n).mkQ (by rw [Submodule.ker_mkQ]; exact le_sup_left)
  have hf : Function.Surjective f := by
    intro x
    obtain ⟨y, rfl⟩ := (trunc r n).mkQ_surjective x
    exact ⟨(rels r).mkQ y, rfl⟩
  exact Nat.not_succ_le_self _ ((lower n).trans (LinearMap.finrank_le_finrank_of_surjective hf))

end MathlibExt.GroupTheory.BinaryNilpotentProduct
