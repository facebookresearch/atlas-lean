/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.RegisterSufficiencyForLoopsDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.NPComplete.DecodedInputTests
import CSLibExt.Computability.Complexity.MapFirst
import CSLibExt.Computability.Complexity.PolyTimeKit.Basic
import CSLibExt.Computability.Complexity.PolyTimeKit.Bounds
import CSLibExt.Computability.Complexity.PolyTimeKit.NatArith
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.Decoded
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import Mathlib.Data.List.Chain
import Mathlib.Data.List.OfFn
import Mathlib.Data.Nat.ModEq

/-!
# REGISTER SUFFICIENCY FOR LOOPS belongs to NP

The verifier never enumerates the slots of the loop. Each variable comes with a register, its
start reduced modulo the period, the two endpoints needed for comparisons and a short list of
multiples of the period. Each nonzero multiple is the double of a smaller one or a smaller one
plus the period. This lets the verifier check remainders with just comparisons and addition,
even for binary starts many periods beyond the first. Strictly increasing tags distinguish
occurrences of identical variables. For two different tags sharing a register, the two lifetimes
must fit end to end within one period, in one of the two cyclic orders.
-/

namespace MetaMathlibExt.Complexity.NPComplete.RegisterSufficiencyForLoops

open BitstringEncoding DecodedInputTests
open Cslib.Complexity.PolynomialEncoding Cslib.Complexity.PolyTimeKit
open Decoded (listSize list_bound)
open GraphColoring.Verification.Top (decode_delimit_append)

/-! ### Certifying a remainder using short addition lists -/

private def Supported (N : ℕ) (D : List ℕ) : Prop :=
  ∀ d ∈ D, d = 0 ∨ ∃ a ∈ D, a < d ∧ (a + a = d ∨ a + N = d)

private theorem dvd_of_supported {N : ℕ} {D : List ℕ} (h : Supported N D) :
    ∀ d ∈ D, N ∣ d := by
  intro d
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    intro hd
    rcases h d hd with rfl | ⟨a, ha, lt, rfl | rfl⟩
    · exact dvd_zero _
    · exact dvd_add (ih a lt ha) (ih a lt ha)
    · exact dvd_add (ih a lt ha) (dvd_refl _)

-- Read the quotient from the most significant bit, recording at most two sums per bit.
private theorem short_multiples (N k q : ℕ) (hq : q < 2 ^ k) :
    ∃ D : List ℕ, Supported N D ∧ N * q ∈ D ∧ D.length ≤ 2 * k + 1 ∧ ∀ d ∈ D, d ≤ N * q := by
  induction k generalizing q with
  | zero =>
    have : q = 0 := by simpa using hq
    subst q
    exact ⟨[0], by simp [Supported]⟩
  | succ k ih =>
    rw [pow_succ] at hq
    obtain ⟨D, hs, hm, hl, hb⟩ := ih (q / 2) (by omega)
    let a := N * (q / 2)
    have step : a + a = N * q ∨ a + a + N = N * q := by
      rcases show q / 2 + q / 2 = q ∨ q / 2 + q / 2 + 1 = q by omega with he | he
      · left; simpa only [a, Nat.mul_add] using congrArg (N * ·) he
      · right; simpa only [a, Nat.mul_add, Nat.mul_one] using congrArg (N * ·) he
    refine ⟨N * q :: (a + a) :: D, ?_, by simp, by simp; omega, ?_⟩
    · have double : ∀ d, d = a + a → d = 0 ∨
          ∃ b ∈ N * q :: (a + a) :: D, b < d ∧ (b + b = d ∨ b + N = d) := by
        rintro _ rfl
        by_cases h : a = 0
        · exact .inl (by omega)
        · exact .inr ⟨a, by simp [a, hm], by omega, .inl rfl⟩
      intro d hd
      simp only [List.mem_cons] at hd
      rcases hd with rfl | h | h
      · by_cases he : N * q = a + a
        · exact double _ he
        · exact .inr ⟨a + a, by simp, by omega, .inr (by omega)⟩
      · exact double _ h
      · rcases hs d h with hz | ⟨b, hmem, hlt, hadd⟩
        · exact .inl hz
        · exact .inr ⟨b, by simp [hmem], hlt, hadd⟩
    · intro d hd
      simp only [List.mem_cons] at hd
      rcases hd with rfl | rfl | h
      · exact le_rfl
      · omega
      · have : d ≤ a := hb d h
        omega

/-! ### The two possible cyclic orders -/

private def Gap (N : ℕ) (u v : ℕ × ℕ) : Prop :=
  u.1 % N + u.2 ≤ v.1 % N ∧ v.1 % N + v.2 ≤ u.1 % N + N

private theorem gap_disjoint {N : ℕ} {u v : ℕ × ℕ} (h : Gap N u v) : ¬ Overlap N u v := by
  rintro ⟨a, ha, b, hb, he⟩
  have hm : u.1 % N + a ≡ v.1 % N + b [MOD N] := by
    rw [Nat.ModEq, Nat.mod_add_mod, Nat.mod_add_mod, he]
  unfold Gap at h
  have := hm.add_le_of_lt (by omega)
  omega

private theorem gap_of_disjoint {N : ℕ} {u v : ℕ × ℕ} (hn : 0 < N) (hu : 0 < u.2)
    (hv : 0 < v.2) (h : ¬ Overlap N u v) (hle : u.1 % N ≤ v.1 % N) : Gap N u v := by
  have hl := Nat.mod_lt v.1 hn
  constructor
  · by_contra! hbad
    refine h ⟨v.1 % N - u.1 % N, by omega, 0, hv, ?_⟩
    rw [← Nat.mod_add_mod, Nat.add_sub_of_le hle, Nat.mod_mod, Nat.add_zero]
  · by_contra! hbad
    refine h ⟨0, hu, u.1 % N + N - v.1 % N, by omega, ?_⟩
    rw [Nat.add_zero, ← Nat.mod_add_mod v.1, Nat.add_sub_of_le (by omega), Nat.add_mod_right,
      Nat.mod_mod]

private theorem swap_overlap {N : ℕ} {u v : ℕ × ℕ} : Overlap N u v → Overlap N v u := by
  rintro ⟨a, ha, b, hb, he⟩
  exact ⟨b, hb, a, ha, he.symm⟩

/-! ### Certificates on decoded instances -/

-- A header stores a positive tag, a register, the residue r, r + duration and r + period.
private abbrev Header := ℕ × ℕ × ℕ × ℕ × ℕ
private abbrev Entry := Header × List ℕ
private abbrev Certificate := List Entry

private def Valid (N K : ℕ) (u : ℕ × ℕ) (e : Entry) : Prop :=
  0 < u.2 ∧ 0 < e.1.1 ∧ e.1.2.1 < K ∧ e.1.2.2.1 < N ∧
  e.1.2.2.1 + u.2 = e.1.2.2.2.1 ∧ e.1.2.2.1 + N = e.1.2.2.2.2 ∧
  Supported N e.2 ∧ ∃ d ∈ e.2, e.1.2.2.1 + d = u.1

private def Fits (p q : Header) : Prop :=
  p.2.2.2.1 ≤ q.2.2.1 ∧ q.2.2.2.1 ≤ p.2.2.2.2

private def Compatible (p q : Header) : Prop :=
  p.1 = q.1 ∨ p.2.1 ≠ q.2.1 ∨ Fits p q ∨ Fits q p

private def Tagged (p q : Entry) : Prop := p.1.1 < q.1.1

private def Accepted (i : RegisterSufficiencyForLoopsInstance) (C : Certificate) : Prop :=
  0 < i.1 ∧ 0 < i.2.2 ∧ List.Forall₂ (Valid i.1 i.2.2) i.2.1 C ∧ C.Pairwise Tagged ∧
    ∀ e ∈ C, ∀ e' ∈ C, Compatible e.1 e'.1

private theorem residue {N K : ℕ} {u : ℕ × ℕ} {e : Entry} (h : Valid N K u e) :
    u.1 % N = e.1.2.2.1 := by
  obtain ⟨-, -, -, hlt, -, -, hs, d, hd, he⟩ := h
  rw [← he, Nat.add_mod, Nat.mod_eq_zero_of_dvd (dvd_of_supported hs d hd), Nat.add_zero,
    Nat.mod_mod, Nat.mod_eq_of_lt hlt]

private theorem fits_iff {N K : ℕ} {u v : ℕ × ℕ} {e f : Entry} (he : Valid N K u e)
    (hf : Valid N K v f) : Fits e.1 f.1 ↔ Gap N u v := by
  rw [Fits, Gap, residue he, residue hf, he.2.2.2.2.1, hf.2.2.2.2.1, he.2.2.2.2.2.1]

private theorem sound {i : RegisterSufficiencyForLoopsInstance} {C : Certificate}
    (h : Accepted i C) : WellFormed i ∧ RegisterSufficiencyForLoopsFeasible i := by
  obtain ⟨hn, hk, hv, ht, hp⟩ := h
  let idx := fun j : Fin i.2.1.length => j.cast hv.length_eq
  have valid (j : Fin i.2.1.length) : Valid i.1 i.2.2 (i.2.1.get j) (C.get (idx j)) :=
    hv.get j.isLt (idx j).isLt
  refine ⟨⟨hn, ?_, hk⟩, fun j => ⟨(C.get (idx j)).1.2.1, (valid j).2.2.1⟩, ?_⟩
  · intro u hu
    obtain ⟨j, rfl⟩ := List.mem_iff_get.mp hu
    exact (valid j).1
  · intro j l hjl he
    rcases hp _ (List.get_mem C (idx j)) _ (List.get_mem C (idx l)) with eq | ne | a | b
    · rcases lt_or_gt_of_ne hjl with lt | gt
      · exact absurd eq (ne_of_lt (List.pairwise_iff_get.mp ht (idx j) (idx l) lt))
      · exact absurd eq.symm (ne_of_lt (List.pairwise_iff_get.mp ht (idx l) (idx j) gt))
    · exact absurd (congrArg Fin.val he) ne
    · exact gap_disjoint ((fits_iff (valid j) (valid l)).mp a)
    · exact fun ho => gap_disjoint ((fits_iff (valid l) (valid j)).mp b) (swap_overlap ho)

/-! ### A short certificate for every feasible, well-formed instance -/

private def rowBound {R : Type} [Semiring R] (m : R) := 22 * m + 20 + (2 * m + 1) ^ 2

private theorem short_entry {N K j c m : ℕ} {u : ℕ × ℕ} (hn : 0 < N) (hu : 0 < u.2)
    (hj : j < m) (hc : c < K) (hN : N.size ≤ m) (hK : K.size ≤ m)
    (h₁ : u.1.size ≤ m) (h₂ : u.2.size ≤ m) :
    ∃ e : Entry, Valid N K u e ∧ e.1.1 = j + 1 ∧ e.1.2.1 = c ∧
      (bitEncode e).length ≤ rowBound m := by
  let r := u.1 % N
  have hr : r < N := Nat.mod_lt _ hn
  obtain ⟨D, hs, hd, hl, hb⟩ := short_multiples N m (u.1 / N)
    ((Nat.div_le_self _ _).trans_lt (Nat.size_le.mp h₁))
  refine ⟨((j + 1, c, r, r + u.2, r + N), D),
    ⟨hu, Nat.succ_pos _, hc, hr, rfl, rfl, hs, _, hd, Nat.mod_add_div _ _⟩, rfl, rfl, ?_⟩
  have hD := list_nat_encode_length_le D m (fun d h =>
    (Nat.size_le_size ((hb d h).trans (Nat.mul_div_le _ _))).trans h₁)
  have hlen := hD.trans (Nat.mul_le_mul_right (2 * m + 1) hl)
  have hj' : (j + 1).size ≤ m := Nat.size_le.mpr (lt_of_le_of_lt hj Nat.lt_two_pow_self)
  have hc' := (Nat.size_le_size hc.le).trans hK
  have hr' := (Nat.size_le_size hr.le).trans hN
  have hend := size_add_le r u.2
  have hnext := size_add_le r N
  simp only [rowBound, pow_two, length_bitEncode_prod, BinaryNatEncoding.length_bitEncode]
  omega

private theorem complete {i : RegisterSufficiencyForLoopsInstance} {m : ℕ}
    (hm : (bitEncode i).length ≤ m) (hw : WellFormed i)
    (hf : RegisterSufficiencyForLoopsFeasible i) :
    ∃ C : Certificate, Accepted i C ∧ (bitEncode C).length ≤ listSize m (rowBound m) := by
  obtain ⟨hn, hv, hk⟩ := hw
  obtain ⟨f, h⟩ := hf
  simp only [length_bitEncode_prod, BinaryNatEncoding.length_bitEncode] at hm
  have hl : i.2.1.length ≤ m := (length_le_length_bitEncode _).trans (by omega)
  have hs (u : ℕ × ℕ) (hu : u ∈ i.2.1) : u.1.size ≤ m ∧ u.2.size ≤ m := by
    have h := length_bitEncode_le_of_mem hu
    rw [BinaryNatEncoding.bitEncode_pair_nat_length] at h
    omega
  choose E he ht hc hb using fun j : Fin i.2.1.length =>
    short_entry hn (hv _ (i.2.1.get_mem j)) (j.isLt.trans_le hl) (f j).isLt (by omega) (by omega)
      (hs _ (i.2.1.get_mem j)).1 (hs _ (i.2.1.get_mem j)).2
  refine ⟨List.ofFn E, ⟨hn, hk, ?_, ?_, ?_⟩, ?_⟩
  · apply List.forall₂_of_length_eq_of_get (by simp)
    intro j hj _
    simpa using he ⟨j, hj⟩
  · rw [List.pairwise_ofFn]
    intro j l hjl
    rw [Tagged, ht, ht]
    exact Nat.succ_lt_succ hjl
  · simp only [List.forall_mem_ofFn_iff]
    intro j l
    by_cases hne : j = l
    · exact .inl (by rw [hne])
    by_cases heq : f j = f l
    · have ho := h j l hne heq
      have hj := (he j).1
      have hl' := (he l).1
      refine .inr (.inr ?_)
      rw [fits_iff (he j) (he l), fits_iff (he l) (he j)]
      rcases le_total ((i.2.1.get j).1 % i.1) ((i.2.1.get l).1 % i.1) with le | le
      · exact .inl (gap_of_disjoint hn hj hl' ho le)
      · exact .inr (gap_of_disjoint hn hl' hj (fun h' => ho (swap_overlap h')) le)
    · exact .inr (.inl (by rw [hc, hc]; exact fun eq => heq (Fin.ext eq)))
  · exact list_bound (by simpa using hl) (List.forall_mem_ofFn_iff.mpr hb)

/-! ### Checking the decoded certificate -/

private def validB (N K : ℕ) (u : ℕ × ℕ) (e : Entry) : Bool :=
  let p := e.1
  let D := e.2
  decide (0 < u.2) && decide (0 < p.1) && decide (p.2.1 < K) && decide (p.2.2.1 < N) &&
    decide (p.2.2.1 + u.2 = p.2.2.2.1) && decide (p.2.2.1 + N = p.2.2.2.2) &&
    (D.all fun d => decide (d = 0) || D.any fun a => decide (a < d) &&
      (decide (a + a = d) || decide (a + N = d))) &&
    D.any fun d => decide (p.2.2.1 + d = u.1)

private def fitsB (p q : Header) : Bool :=
  !decide (q.2.2.1 < p.2.2.2.1) && !decide (p.2.2.2.2 < q.2.2.2.1)

private def pairB (p q : Header) : Bool :=
  decide (p.1 = q.1) || !decide (p.2.1 = q.2.1) || fitsB p q || fitsB q p

private theorem pairB_iff (p q : Header) : pairB p q = true ↔ Compatible p q := by
  simp [pairB, fitsB, Compatible, Fits, or_assoc]

private abbrev Context := RegisterSufficiencyForLoopsInstance × Certificate

-- Zip each variable with its witness, and compare tags of consecutive entries.
private def check (p : Context) : Bool :=
  let i := p.1
  let C := p.2
  decide (0 < i.1) && decide (0 < i.2.2) && decide (i.2.1.length = C.length) &&
    ((i.2.1.zip C).all fun z => validB i.1 i.2.2 z.1 z.2) &&
    ((C.dropLast.zip C.tail).all fun z => decide (z.1.1.1 < z.2.1.1)) &&
    C.all fun e => C.all fun f => pairB e.1 f.1

private theorem polyCheck : PolyRaw check := by
  have rows : PolyRaw (fun p : Context => p.1.2.1.zip p.2) :=
    (PolyRaw.pair (by fun_prop) PolyRaw.snd).comp PolyRaw.zip
  have tags : PolyRaw (fun p : Context => p.2.dropLast.zip p.2.tail) := by
    simp only [List.dropLast_eq_take, ← List.drop_one]
    exact (PolyRaw.pair (by fun_prop) (by fun_prop)).comp PolyRaw.zip
  have valid := PolyRaw.all_comp (p := fun p z => validB p.1.1 p.1.2.2 z.1 z.2) rows
    (by unfold validB; fun_prop)
  have ordered := PolyRaw.all_comp (p := fun _ z => decide (z.1.1.1 < z.2.1.1)) tags (by fun_prop)
  unfold check pairB fitsB
  exact PolyRaw.and_comp (PolyRaw.and_comp (PolyRaw.and_comp (by fun_prop) valid) ordered)
    (by fun_prop)

private theorem check_iff (i : RegisterSufficiencyForLoopsInstance) (C : Certificate) :
    check (i, C) = true ↔ Accepted i C := by
  have hv (u : ℕ × ℕ) (e : Entry) : validB i.1 i.2.2 u e = true ↔ Valid i.1 i.2.2 u e := by
    simp only [validB, Valid, Supported, List.all_eq_true, List.any_eq_true,
      Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, and_assoc]
  have : Trans Tagged Tagged Tagged := ⟨fun h₁ h₂ => Nat.lt_trans h₁ h₂⟩
  rw [Accepted, ← List.isChain_iff_pairwise, List.isChain_iff_forall₂]
  simp only [check, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, hv, pairB_iff,
    List.forall₂_iff_zip, List.length_dropLast, List.length_tail, true_and, Prod.forall,
    Tagged, and_assoc]

-- Bit-string entry points for the executable verifier tests.
private abbrev Bits := List Bool

private def pairRaw (p q : Bits) : Bool :=
  (bitDecode (α := Entry × Entry) (delimit p ++ q)).elim false fun z => pairB z.1.1 z.2.1

private theorem pairRaw_iff {p q : Bits} {e f : Entry} (he : bitDecode p = some e)
    (hf : bitDecode q = some f) : pairRaw p q = true ↔ Compatible e.1 f.1 := by
  simp [pairRaw, decode_delimit_append, he, hf, pairB_iff]

private def verify (q : Bits × Bits) : Bool :=
  (bitDecode (α := RegisterSufficiencyForLoopsInstance) q.1).isSome &&
    (bitDecode (α := Certificate) q.2).isSome &&
    (bitDecode (delimit q.1 ++ q.2)).elim false check

private theorem checkRaw_iff {x w : Bits} {i : RegisterSufficiencyForLoopsInstance}
    {C : Certificate} (hx : bitDecode x = some i) (hw : bitDecode w = some C) :
    (bitDecode (delimit x ++ w)).elim false check = true ↔ Accepted i C := by
  simp [decode_delimit_append, hx, hw, check_iff]

/-- **REGISTER SUFFICIENCY FOR LOOPS belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem registerSufficiencyForLoops_mem_NP :
    registerSufficiencyForLoopsDec ∈ Cslib.Complexity.NP := by
  obtain ⟨_, hp, he⟩ := Decodable.canon (α := RegisterSufficiencyForLoopsInstance)
  obtain ⟨m, hm⟩ := hp.length_bound
  refine mem_NP_of_checks (check := Accepted)
    (good := fun i => WellFormed i ∧ RegisterSufficiencyForLoopsFeasible i)
    (fun _ h => h.comp (Decodable.isSome (α := RegisterSufficiencyForLoopsInstance)))
    (fun _ h => h.comp (Decodable.isSome (α := Certificate))) (listSize m (rowBound m))
    (fun x => ?_) ?_ (fun _ _ h => sound h) (fun x i hx hg => ?_)
  · cases hx : bitDecode (α := RegisterSufficiencyForLoopsInstance) x <;>
      simp [registerSufficiencyForLoopsDec, hx]
  · refine ⟨_, polyDecodeThen polyCheck.isPolyTime false, ?_⟩
    rintro s ⟨i, C⟩ h
    obtain ⟨x, w, rfl, hx, hw⟩ := decoded_pair_parts h
    exact checkRaw_iff hx hw
  · have hi := hm x
    rw [he x i hx] at hi
    obtain ⟨C, ha, hl⟩ := complete hi hg.1 hg.2
    exact ⟨C, ha, by simpa [listSize, rowBound] using hl⟩

end MetaMathlibExt.Complexity.NPComplete.RegisterSufficiencyForLoops
