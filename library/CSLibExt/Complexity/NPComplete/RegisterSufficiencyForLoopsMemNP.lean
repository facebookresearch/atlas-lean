/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.RegisterSufficiencyForLoopsDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.MinimumEquivalentDigraphMemNP
import CSLibExt.Complexity.NPComplete.ResourceConstrainedSchedulingMemNP
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListParts
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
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

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding FrameLoop
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyFromRaw)
open MinimumEquivalentDigraph (length_encode_list_le size_decodeNat_le)
open ResourceConstrainedScheduling (polyAddEq)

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

private theorem input_bounds {x : List Bool} {i : RegisterSufficiencyForLoopsInstance}
    (hx : bitDecode x = some i) (m : ℕ) (hm : m = x.length + 1) :
    i.1.size ≤ m ∧ i.2.2.size ≤ m ∧ i.2.1.length ≤ m ∧
    ∀ u ∈ i.2.1, u.1.size ≤ m ∧ u.2.size ≤ m := by
  obtain ⟨N, V, K⟩ := i
  obtain ⟨n, r, rfl, hn, hr⟩ := decoded_pair_parts hx
  obtain ⟨v, k, rfl, hv, hk⟩ := decoded_pair_parts hr
  have bound {a : ℕ} {p : List Bool} (h : bitDecode p = some a) : a.size ≤ p.length + 1 :=
    (show decodeNat p = a from Option.some.inj h) ▸ size_decodeNat_le p
  have hN := bound hn
  have hK := bound hk
  have hV := decoded_list_length_le hv
  simp only [List.length_append, length_delimit] at hm
  dsimp only
  refine ⟨by omega, by omega, by omega, fun u hu => ?_⟩
  let cost := fun z : ℕ × ℕ => max z.1.size z.2.size - 1
  have hs := sum_le_of_decode cost (fun p z hz => by
    obtain ⟨s, t, rfl, h₁, h₂⟩ := decoded_pair_parts hz
    have := bound h₁
    have := bound h₂
    simp only [cost, List.length_append, length_delimit]
    omega) hv
  have h := (List.le_sum_of_mem (List.mem_map_of_mem (f := cost) hu)).trans hs
  unfold cost at h
  omega

private def rowBound (m : ℕ) := 22 * m + 20 + (2 * m + 1) ^ 2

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
  have add (b : ℕ) (h : b.size ≤ m) : (r + b).size ≤ m + 1 := by
    have := Nat.size_le.mp hr'
    have := Nat.size_le.mp h
    rw [Nat.size_le, pow_succ]
    omega
  have hend := add u.2 h₂
  have hnext := add N hN
  change (delimit (delimit (bitEncode (j + 1)) ++ (delimit (bitEncode c) ++
    (delimit (bitEncode r) ++ (delimit (bitEncode (r + u.2)) ++ bitEncode (r + N))))) ++
    bitEncode D).length ≤ _
  simp only [rowBound, pow_two, List.length_append, length_delimit,
    BinaryNatEncoding.length_bitEncode]
  omega

private theorem complete {x : List Bool} {i : RegisterSufficiencyForLoopsInstance}
    (hx : bitDecode x = some i) (hw : WellFormed i) (hf : RegisterSufficiencyForLoopsFeasible i) :
    ∃ C : Certificate, Accepted i C ∧
      (bitEncode C).length ≤ (x.length + 1) * (2 * rowBound (x.length + 1) + 1) := by
  obtain ⟨hn, hv, hk⟩ := hw
  obtain ⟨f, h⟩ := hf
  obtain ⟨hN, hK, hl, hs⟩ := input_bounds hx (x.length + 1) rfl
  choose E he ht hc hb using fun j : Fin i.2.1.length =>
    short_entry hn (hv _ (i.2.1.get_mem j)) (j.isLt.trans_le hl) (f j).isLt hN hK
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
  · apply (length_encode_list_le _ _ (List.forall_mem_ofFn_iff.mpr hb)).trans
    rw [List.length_ofFn]
    exact Nat.mul_le_mul_right _ hl

/-! ### Checking the original frames, including noncanonical binary payloads -/

private abbrev Bits := List Bool

private def header (e : Bits) : Header :=
  let p := firstFrame e
  let q := afterFrame p
  let r := afterFrame q
  let t := afterFrame r
  (decodeNat (firstFrame p), decodeNat (firstFrame q), decodeNat (firstFrame r),
    decodeNat (firstFrame t), decodeNat (afterFrame t))

private def parent (c a : Bits) : Bool :=
  let d := decodeNat (afterFrame c)
  decide (decodeNat a < d) && (decide (decodeNat a + decodeNat a = d) ||
    decide (decodeNat a + decodeNat (firstFrame c) = d))

private def supportedRaw (c d : Bits) : Bool :=
  decide (decodeNat d = decodeNat []) || anyF parent (delimit (firstFrame c) ++ d) (afterFrame c)

private def reaches (c d : Bits) : Bool :=
  decide (decodeNat (firstFrame c) + decodeNat d = decodeNat (afterFrame c))

private def validRaw (x u e : Bits) : Bool :=
  let p := header e
  let n := firstFrame x
  let D := afterFrame e
  decide (decodeNat [] < decodeNat (afterFrame u)) && decide (decodeNat [] < p.1) &&
    decide (p.2.1 < decodeNat (afterFrame (afterFrame x))) && decide (p.2.2.1 < decodeNat n) &&
    decide (p.2.2.1 + decodeNat (afterFrame u) = p.2.2.2.1) &&
    decide (p.2.2.1 + decodeNat n = p.2.2.2.2) &&
    allF supportedRaw (delimit n ++ D) D &&
    anyF reaches (delimit (firstFrame (afterFrame (afterFrame (firstFrame e)))) ++ firstFrame u) D

private def fitsB (p q : Header) : Bool :=
  !decide (q.2.2.1 < p.2.2.2.1) && !decide (p.2.2.2.2 < q.2.2.2.1)

private def pairRaw (e f : Bits) : Bool :=
  let p := header e
  let q := header f
  decide (p.1 = q.1) || !decide (p.2.1 = q.2.1) || fitsB p q || fitsB q p

-- The sentinel with tag zero both starts and terminates the scan of adjacent tags.
private def sentinel : Entry := ((0, 0, 0, 0, 0), [])

private def stepRaw (_c e f : Bits) : Bool :=
  decide ((header f).1 = decodeNat []) || decide ((header e).1 < (header f).1)

private def checkRaw (x w : Bits) : Bool :=
  decide (decodeNat [] < decodeNat (firstFrame x)) &&
    decide (decodeNat [] < decodeNat (afterFrame (afterFrame x))) &&
    all2 validRaw x (firstFrame (afterFrame x)) w &&
    all2 stepRaw [] (delimit (bitEncode sentinel) ++ w) (w ++ delimit (bitEncode sentinel)) &&
    allF (fun W e => allF pairRaw e W) w w

private def verify (q : Bits × Bits) : Bool :=
  (bitDecode (α := RegisterSufficiencyForLoopsInstance) q.1).isSome &&
    (bitDecode (α := Certificate) q.2).isSome && checkRaw q.1 q.2

private theorem header_eq {p : Bits} {e : Entry} (h : bitDecode p = some e) : header p = e.1 := by
  obtain ⟨h₁, -⟩ := decode_pair_fields h
  obtain ⟨ha, h₂⟩ := decode_pair_fields h₁
  obtain ⟨hb, h₃⟩ := decode_pair_fields h₂
  obtain ⟨hc, h₄⟩ := decode_pair_fields h₃
  obtain ⟨hd, he⟩ := decode_pair_fields h₄
  exact Prod.ext (Option.some.inj ha) (Prod.ext (Option.some.inj hb)
    (Prod.ext (Option.some.inj hc) (Prod.ext (Option.some.inj hd) (Option.some.inj he))))

private theorem supportedRaw_iff {p : Bits} {D : List ℕ} (h : bitDecode p = some D) (n : Bits) :
    allF supportedRaw (delimit n ++ p) p = true ↔ Supported (decodeNat n) D := by
  let test := fun d a : ℕ => decide (a < d) && (decide (a + a = d) || decide (a + decodeNat n = d))
  rw [allF_decode (Q := fun d => decide (d = 0) || D.any (test d)) h (fun b d hd => by
    rw [supportedRaw, firstFrame_delimit, afterFrame_delimit,
      anyF_decode (Q := test d) h (fun a l ha => by
        simp only [parent, test, firstFrame_delimit, afterFrame_delimit, Option.some.inj ha,
          Option.some.inj hd]), Option.some.inj hd]
    rfl)]
  simp only [Supported, List.all_eq_true, Bool.or_eq_true, decide_eq_true_eq, List.any_eq_true,
    test, Bool.and_eq_true]

private theorem validRaw_iff {x u e : Bits} {i : RegisterSufficiencyForLoopsInstance}
    {v : ℕ × ℕ} {a : Entry} (hx : bitDecode x = some i) (hu : bitDecode u = some v)
    (he : bitDecode e = some a) : validRaw x u e = true ↔ Valid i.1 i.2.2 v a := by
  obtain ⟨hn, hr⟩ := decode_pair_fields hx
  obtain ⟨-, hk⟩ := decode_pair_fields hr
  obtain ⟨hs, ht⟩ := decode_pair_fields hu
  obtain ⟨-, hd⟩ := decode_pair_fields he
  have hres : decodeNat (firstFrame (afterFrame (afterFrame (firstFrame e)))) = a.1.2.2.1 :=
    congrArg (fun z : Header => z.2.2.1) (header_eq he)
  unfold validRaw
  dsimp only
  rw [anyF_decode (Q := fun d => decide (a.1.2.2.1 + d = v.1)) hd (fun b d hb => by
    rw [reaches, firstFrame_delimit, afterFrame_delimit, hres, Option.some.inj hb,
      Option.some.inj hs])]
  simp only [header_eq he, Bool.and_eq_true, decide_eq_true_eq, supportedRaw_iff hd,
    Option.some.inj hn, Option.some.inj hk, Option.some.inj ht, List.any_eq_true,
    show decodeNat [] = 0 from rfl, Valid, and_assoc]

private theorem pairRaw_iff {p q : Bits} {e f : Entry} (he : bitDecode p = some e)
    (hf : bitDecode q = some f) : pairRaw p q = true ↔ Compatible e.1 f.1 := by
  simp [pairRaw, header_eq he, header_eq hf, fitsB, Compatible, Fits, or_assoc]

private theorem all2_iff {α β : Type} [BitstringEncoding α] [BitstringEncoding β]
    {P : Bits → Bits → Bits → Bool} {c x y : Bits} {as : List α} {bs : List β}
    (hx : bitDecode x = some as) (hy : bitDecode y = some bs) (R : α → β → Prop)
    (h : ∀ p q a b, bitDecode p = some a → bitDecode q = some b → (P c p q = true ↔ R a b)) :
    all2 P c x y = true ↔ List.Forall₂ R as bs := by
  classical
  rw [all2_decode (Q := fun a b => decide (R a b)) hx hy (fun p q a b hp hq => by
    rw [Bool.eq_iff_iff, decide_eq_true_eq, h p q a b hp hq]), List.forall₂_iff_zip]
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Prod.forall]

private theorem append_sentinel {w : Bits} {C : Certificate} (hw : bitDecode w = some C) :
    bitDecode (w ++ delimit (bitEncode sentinel)) = some (C ++ [sentinel]) := by
  change (undelimitBlocks w).bind (List.mapM bitDecode) = some C at hw
  obtain ⟨ps, hp, hm⟩ := Option.bind_eq_some_iff.mp hw
  have he : w ++ delimit (bitEncode sentinel) =
      ((ps ++ [bitEncode sentinel]).map delimit).flatten := by
    simp [blocks_decode_sound hp]
  rw [he]
  change (undelimitBlocks _).bind (List.mapM bitDecode) = _
  rw [undelimitBlocks_flatten_delimit]
  change (ps ++ [bitEncode sentinel]).mapM bitDecode = some (C ++ [sentinel])
  simp [List.mapM_append, hm, bitDecode_bitEncode]

private def Next (p q : Entry) : Prop := q.1.1 = 0 ∨ Tagged p q

private theorem tags_iff {N K : ℕ} {V : List (ℕ × ℕ)} {C : Certificate}
    (hv : List.Forall₂ (Valid N K) V C) :
    List.Forall₂ Next (sentinel :: C) (C ++ [sentinel]) ↔ C.Pairwise Tagged := by
  have step (p : Entry) : List.Forall₂ Next (p :: C) (C ++ [sentinel]) ↔
      (p :: C).IsChain Tagged := by
    induction hv generalizing p with
    | nil => simp [Next, sentinel]
    | @cons v e V C he _ ih =>
      have hne : e.1.1 ≠ 0 := ne_of_gt he.2.1
      rw [List.cons_append, List.forall₂_cons, List.isChain_cons_cons, ih]
      simp [Next, hne]
  have pos : ∀ e ∈ C, Tagged sentinel e := by
    clear step
    induction hv with
    | nil => simp
    | cons he _ ih => exact List.forall_mem_cons.mpr ⟨he.2.1, ih⟩
  have : Trans Tagged Tagged Tagged := ⟨fun h₁ h₂ => Nat.lt_trans h₁ h₂⟩
  rw [step, List.isChain_iff_pairwise, List.pairwise_cons, and_iff_right pos]

private theorem checkRaw_iff {x w : Bits} {i : RegisterSufficiencyForLoopsInstance}
    {C : Certificate} (hx : bitDecode x = some i) (hw : bitDecode w = some C) :
    checkRaw x w = true ↔ Accepted i C := by
  obtain ⟨hn, hr⟩ := decode_pair_fields hx
  obtain ⟨hv, hk⟩ := decode_pair_fields hr
  have hw' : bitDecode (delimit (bitEncode sentinel) ++ w) = some (sentinel :: C) := by
    rw [decode_list_delimit, bitDecode_bitEncode, hw]
    rfl
  have pairs : allF (fun W e => allF pairRaw e W) w w = true ↔
      ∀ e ∈ C, ∀ f ∈ C, Compatible e.1 f.1 := by
    classical
    rw [allF_decode (Q := fun e => C.all (fun f => decide (Compatible e.1 f.1))) hw
      (fun p e hp => by
        rw [allF_decode (Q := fun f => decide (Compatible e.1 f.1)) hw (fun q f hq => by
          rw [Bool.eq_iff_iff, decide_eq_true_eq, pairRaw_iff hp hq])])]
    simp only [List.all_eq_true, decide_eq_true_eq]
  simp only [checkRaw, Bool.and_eq_true, decide_eq_true_eq, Option.some.inj hn, Option.some.inj hk,
    show decodeNat [] = 0 from rfl, pairs, Accepted, and_assoc]
  rw [all2_iff hv hw (Valid i.1 i.2.2) (fun _ _ _ _ hu he => validRaw_iff hx hu he),
    all2_iff hw' (append_sentinel hw) Next (fun _ _ _ _ hp hq => by
      simp only [stepRaw, header_eq hp, header_eq hq, Bool.or_eq_true, decide_eq_true_eq,
        show decodeNat [] = 0 from rfl, Next, Tagged])]
  by_cases h : List.Forall₂ (Valid i.1 i.2.2) i.2.1 C
  · rw [tags_iff h]
  · simp [h]

/-! ### Polynomial running time -/

private theorem polyValid : IsPolyTime fun s => validRaw (firstFrame s)
    (firstFrame (afterFrame s)) (afterFrame (afterFrame s)) := by
  have F := polyFirstFrame
  have A := polyAfterFrame
  have Z := polyConst []
  have hp : IsPolyTime fun s => parent (firstFrame s) (afterFrame s) :=
    combine Bool.and (polyNatLt A (F.comp A)) (combine Bool.or
      (polyAddEq A A (F.comp A)) (polyAddEq A (F.comp F) (F.comp A)))
  have hs : IsPolyTime fun s => supportedRaw (firstFrame s) (afterFrame s) :=
    combine Bool.or (polyNatEq A Z) (polyAnyF hp (polyPack (F.comp F) A) (F.comp A))
  have hr : IsPolyTime fun s => reaches (firstFrame s) (afterFrame s) :=
    polyAddEq (F.comp F) A (F.comp A)
  have n := F.comp F
  have k := (F.comp A).comp A
  have u := A.comp F
  have e := A.comp A
  have p := e.comp F
  have q := p.comp A
  have r := q.comp A
  have t := r.comp A
  have D := e.comp A
  have pos := combine Bool.and (polyNatLt Z (u.comp A)) (polyNatLt Z (p.comp F))
  have bounds := combine Bool.and (combine Bool.and pos (polyNatLt (q.comp F) k))
    (polyNatLt (r.comp F) n)
  have sums := combine Bool.and (combine Bool.and bounds (polyAddEq (r.comp F) (u.comp A)
    (t.comp F))) (polyAddEq (r.comp F) n (t.comp A))
  exact combine Bool.and (combine Bool.and sums (polyAllF hs (polyPack n D) D))
    (polyAnyF hr (polyPack (r.comp F) (u.comp F)) D)

private theorem polyPairRaw : IsPolyTime fun s => pairRaw (firstFrame s) (afterFrame s) := by
  have F := polyFirstFrame
  have A := polyAfterFrame
  have p := F.comp F
  have q := A.comp F
  have r := (p.comp A).comp A
  have t := (q.comp A).comp A
  have tags := polyNatEq (p.comp F) (q.comp F)
  have colors := polyNatEq ((p.comp A).comp F) ((q.comp A).comp F)
  have fwd := combine Bool.and (polyNotB (polyNatLt (t.comp F) ((r.comp A).comp F)))
    (polyNotB (polyNatLt ((r.comp A).comp A) ((t.comp A).comp F)))
  have rev := combine Bool.and (polyNotB (polyNatLt (r.comp F) ((t.comp A).comp F)))
    (polyNotB (polyNatLt ((t.comp A).comp A) ((r.comp A).comp F)))
  exact combine Bool.or (combine Bool.or (combine Bool.or tags (polyNotB colors)) fwd) rev

private theorem polyCheck {X W : Bits → Bits} (hx : IsPolyTime X) (hw : IsPolyTime W) :
    IsPolyTime fun s => checkRaw (X s) (W s) := by
  have F := polyFirstFrame
  have A := polyAfterFrame
  have Z := polyConst []
  have left := ((A.comp F).comp F).comp F
  have right := ((A.comp A).comp F).comp F
  have step : IsPolyTime fun s => stepRaw (firstFrame s) (firstFrame (afterFrame s))
      (afterFrame (afterFrame s)) := combine Bool.or (polyNatEq right Z) (polyNatLt left right)
  have scan := polyAll2 step Z (polyPack (polyConst (bitEncode sentinel)) hw)
    (StreamScan.polyAppend hw (polyConst (delimit (bitEncode sentinel))))
  have pairs := polyAllF (P := fun w e => allF pairRaw e w) (polyAllF polyPairRaw A F) hw hw
  have pos := combine Bool.and (polyNatLt Z (hx.comp F)) (polyNatLt Z ((hx.comp A).comp A))
  have rows := polyAll2 polyValid hx ((hx.comp A).comp F) hw
  exact combine Bool.and (combine Bool.and (combine Bool.and pos rows) scan) pairs

private theorem polyVerify : IsPolyTime verify := by
  have nat := polyDecodable_nat
  have nn := polyDecodable_prod nat nat
  have inst : PolyDecodable RegisterSufficiencyForLoopsInstance :=
    polyDecodable_prod nat (polyDecodable_prod (polyDecodable_list nn) nat)
  have hdr : PolyDecodable Header :=
    polyDecodable_prod nat (polyDecodable_prod nat (polyDecodable_prod nat nn))
  have cert : PolyDecodable Certificate :=
    polyDecodable_list (polyDecodable_prod hdr (polyDecodable_list nat))
  have unpack : IsPolyTime StreamScan.unframeBits := StreamScan.polyBlocks _ _ _
  have x := polyFirstFrame.comp unpack
  have w := polyAfterFrame.comp unpack
  refine polyFromRaw (combine Bool.and (combine Bool.and (inst _ x) (cert _ w))
    (polyCheck x w)) ?_
  rintro ⟨a, b⟩
  rw [show bitEncode (a, b) = delimit (bitEncode a) ++ bitEncode b from rfl]
  simp only [Function.comp_apply, firstFrame_delimit, afterFrame_delimit,
    StreamScan.unframeBits_encode, verify]

/-- **REGISTER SUFFICIENCY FOR LOOPS belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem registerSufficiencyForLoops_mem_NP :
    registerSufficiencyForLoopsDec ∈ Cslib.Complexity.NP := by
  classical
  let m : Polynomial ℕ := Polynomial.X + 1
  let b := Polynomial.C 22 * m + Polynomial.C 20 + (Polynomial.C 2 * m + 1) ^ 2
  refine ⟨m * (Polynomial.C 2 * b + 1), verify, polyVerify, fun x => ?_⟩
  cases hx : bitDecode (α := RegisterSufficiencyForLoopsInstance) x with
  | none => simp [registerSufficiencyForLoopsDec, hx, verify]
  | some i =>
    simp only [registerSufficiencyForLoopsDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨hw, hf⟩
      obtain ⟨C, ha, hl⟩ := complete hx hw hf
      refine ⟨bitEncode C, ?_, ?_⟩
      · simpa [m, b, rowBound] using hl
      · simp only [verify, hx, bitDecode_bitEncode, Option.isSome_some, Bool.true_and]
        exact (checkRaw_iff hx (bitDecode_bitEncode C)).mpr ha
    · rintro ⟨w, -, hv⟩
      cases hw : bitDecode (α := Certificate) w with
      | none => simp [verify, hw] at hv
      | some C =>
        simp only [verify, hx, hw, Option.isSome_some, Bool.true_and] at hv
        exact sound ((checkRaw_iff hx hw).mp hv)

end MetaMathlibExt.Complexity.NPComplete.RegisterSufficiencyForLoops
