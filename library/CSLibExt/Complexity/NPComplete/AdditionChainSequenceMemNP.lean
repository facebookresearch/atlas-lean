/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.AdditionChainSequenceDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.FramedCNF.Normalize
import CSLibExt.Computability.Complexity.FramedCNF.NormalizeMachine
import CSLibExt.Computability.Complexity.Karp.SubsetSumComplete
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListParts
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import CSLibExt.Computability.CookLevin
import CSLibExt.Logics.Propositional.CookReckhowProperties
import Mathlib.Data.Finset.Sort

/-!
# ADDITION CHAIN FOR A SEQUENCE belongs to NP

A certificate is a list `S` of natural numbers, meant as the numbers of an addition chain in any
order, possibly repeated. The check `check i S` asks that the sequence `n₁, …, nₘ` is nonempty and
`K` is positive, that every entry of `S` is positive, that every `nᵢ` occurs in `S`, that every
entry of `S` is `1` or the sum of two entries of `S`, and that `S` has at most `K + 1` entries.
The distinct entries of a passing certificate, in increasing order, form an addition chain: an
entry `s = u + v` with `u, v ≥ 1` has `u, v < s`, so `u` and `v` come before `s`, and the least
entry is therefore `1`.

The bound `K` is written in binary, so a chain of length at most `K + 1` may be too long for a
certificate. Write `size n` for the number of binary digits of `n`. A well-formed yes-instance
passes the entries of its chain that are at most some `nᵢ` or, if that list is longer, the numbers
`⌊nᵢ / 2^k⌋` for `k < size nᵢ` and `2 ⌊nᵢ / 2^(k+1)⌋` for `k + 1 < size nᵢ` of the binary method,
at most `2 (size nᵢ - 1) + 1` numbers for each `nᵢ`.

* `check_sound`, `check_complete`: a passing certificate gives a well-formed instance with an
  addition chain, and a well-formed yes-instance passes a certificate of at most `9 (|x| + 1)²` bits
  on an encoding `x` (`exists_good`, `length_encode_le`).
* `verify`: the check on bit strings, read on the raw input with the polynomial-time loops over
  frames of `Cslib.Complexity.PolynomialEncoding.FrameLoop` (`polyVerify`); a sum `u + v = s` is
  the SUBSET-SUM verifier `Cslib.Complexity.Karp.SSVerify.ssCheck` on the numbers `u, v` with
  target `s` and the mask that selects both. `checkRaw_eq` relates it to `check`.
* `additionChainSequence_mem_NP`: ADDITION CHAIN FOR A SEQUENCE belongs to NP.

The layout follows `ConjunctiveBooleanQueryMemNP`: a check on decoded instances, its raw form read
with `FrameLoop` (`checkRaw_eq`, `polyCheckRaw`), the verifier, the length bound and the final
proof. The sum test calls the SUBSET-SUM verifier as the private `guard` of `KAnonymityMemNP` does.
The helpers copied from private declarations of other modules are collected in one section, each
naming its source.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.AdditionChainSequence

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open Cslib.Complexity.FramedCNF (normalizeNat)
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)

/-! ### The check on decoded instances -/

/-- The certificate: the numbers of an addition chain, in any order and possibly repeated. -/
private abbrev Certificate := List ℕ

/-- A number `s` that is `1` or the sum of two numbers of `S`. -/
private def isStep (S : Certificate) (s : ℕ) : Bool :=
  decide (s = 1) || S.any fun u => S.any fun v => decide (u + v = s)

/-- The check of a certificate against a decoded instance. -/
private def check (i : AdditionChainSequenceInstance) (S : Certificate) : Bool :=
  !decide (i.1.length = 0) && decide (0 < i.2) && S.all (fun s => decide (0 < s)) &&
    i.1.all (fun n => S.any fun s => decide (s = n)) && S.all (isStep S) &&
    !decide (i.2 < S.tail.length)

/-- **Soundness.** A passing certificate gives a well-formed instance with an addition chain: the
distinct entries of the certificate in increasing order. -/
private theorem check_sound {i : AdditionChainSequenceInstance} {S : Certificate}
    (h : check i S = true) : WellFormed i ∧ AdditionChainSequenceFeasible i := by
  obtain ⟨ns, K⟩ := i
  simp only [check, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
    decide_eq_true_eq, List.all_eq_true, List.any_eq_true] at h
  obtain ⟨⟨⟨⟨⟨hns, hK⟩, hpos⟩, hsub⟩, hstep⟩, hlen⟩ := h
  have hsub' : ∀ n ∈ ns, n ∈ S := fun n hn => by
    obtain ⟨s, hs, rfl⟩ := hsub n hn
    exact hs
  have hne : ns ≠ [] := fun h0 => hns (by simp [h0])
  -- An entry `s ≠ 1` is the sum of two smaller entries.
  have hdecomp : ∀ s ∈ S, s = 1 ∨ ∃ u ∈ S, ∃ v ∈ S, u < s ∧ v < s ∧ u + v = s := by
    intro s hs
    have h := hstep s hs
    simp only [isStep, Bool.or_eq_true, decide_eq_true_eq, List.any_eq_true] at h
    rcases h with h1 | ⟨u, hu, v, hv, huv⟩
    · exact Or.inl h1
    · have := hpos u hu
      have := hpos v hv
      exact Or.inr ⟨u, hu, v, hv, by omega, by omega, huv⟩
  set a := S.toFinset.sort
  have hsort : a.SortedLT := Finset.sortedLT_sort _
  have hmem : ∀ x, x ∈ a ↔ x ∈ S := fun x => by simp [a, Finset.mem_sort]
  have hidx : ∀ x ∈ S, ∃ j : Fin a.length, a[j] = x := fun x hx => by
    obtain ⟨j, hj⟩ := List.mem_iff_get.mp ((hmem x).mpr hx)
    exact ⟨j, by simpa using hj⟩
  have hlt : ∀ j k : Fin a.length, a[j] < a[k] → j < k := fun j k h =>
    hsort.strictMono_get.lt_iff_lt.mp (by simpa using h)
  have hlen' : 0 < a.length := by
    obtain ⟨n, hn⟩ := List.exists_mem_of_ne_nil ns hne
    exact List.length_pos_of_mem ((hmem n).mpr (hsub' n hn))
  have hhead : a[0] = 1 := by
    rcases hdecomp _ ((hmem _).mp (List.getElem_mem hlen')) with h1 | ⟨u, hu, v, hv, hu', -, -⟩
    · exact h1
    · obtain ⟨j, rfl⟩ := hidx u hu
      have := hlt j ⟨0, hlen'⟩ hu'
      simp [Fin.lt_def] at this
  refine ⟨⟨hne, fun n hn => hpos n (hsub' n hn), hK⟩, a, ⟨?_, hsort.pairwise, ?_⟩, ?_,
    fun n hn => (hmem n).mpr (hsub' n hn)⟩
  · rw [List.head?_eq_getElem?, List.getElem?_eq_getElem hlen', hhead]
  · intro i hi
    rcases hdecomp _ ((hmem _).mp (List.getElem_mem i.isLt)) with h1 | ⟨u, hu, v, hv, hu', hv', huv⟩
    · have h0 : a[(⟨0, hlen'⟩ : Fin a.length)] < a[i] := by
        simpa using hsort.strictMono_get (show (⟨0, hlen'⟩ : Fin a.length) < i from hi)
      simp only [Fin.getElem_fin] at h0 h1 ⊢
      omega
    · obtain ⟨j, rfl⟩ := hidx u hu
      obtain ⟨k, rfl⟩ := hidx v hv
      exact ⟨j, k, hlt j i (by simpa using hu'), hlt k i (by simpa using hv'),
        by simpa using huv.symm⟩
  · calc a.length = S.toFinset.card := Finset.length_sort _
      _ ≤ S.length := List.toFinset_card_le S
      _ ≤ K + 1 := by
        have := List.length_tail (l := S)
        omega

/-! ### Short certificates -/

/-- The numbers of the binary method for `n`: `⌊n / 2^k⌋` for `k < size n`, and their doubles
`2 ⌊n / 2^(k+1)⌋` for `k + 1 < size n`. -/
private def binChain (n : ℕ) : List ℕ :=
  (List.range n.size).map (fun k => n / 2 ^ k) ++
    (List.range (n.size - 1)).map fun k => 2 * (n / 2 ^ (k + 1))

private theorem length_binChain_le (n : ℕ) : (binChain n).length ≤ 2 * (n.size - 1) + 1 := by
  simp [binChain]
  omega

private theorem div_two_pow_size_sub_one {n : ℕ} (hn : 0 < n) : n / 2 ^ (n.size - 1) = 1 := by
  have hs : 0 < n.size := Nat.size_pos.mpr hn
  have h1 : 2 ^ (n.size - 1) ≤ n := Nat.lt_size.mp (by omega)
  have h2 : n < 2 ^ n.size := Nat.lt_size_self n
  have h3 : 2 ^ n.size = 2 ^ (n.size - 1) * 2 := by
    rw [← pow_succ]
    congr 1
    omega
  have hp : 0 < 2 ^ (n.size - 1) := by positivity
  apply le_antisymm
  · exact Nat.lt_succ_iff.mp ((Nat.div_lt_iff_lt_mul hp).mpr (by omega))
  · exact (Nat.one_le_div_iff hp).mpr h1

/-- For `n > 0`, the numbers of the binary method for `n` are positive and at most `n`, include
`n`, and are each `1` or the sum of two of them. -/
private theorem binChain_props {n : ℕ} (hn : 0 < n) :
    (∀ s ∈ binChain n, 0 < s ∧ s ≤ n) ∧ n ∈ binChain n ∧
      ∀ s ∈ binChain n, s = 1 ∨ ∃ u ∈ binChain n, ∃ v ∈ binChain n, u + v = s := by
  have hmem₁ : ∀ k < n.size, n / 2 ^ k ∈ binChain n := fun k hk => by
    simp only [binChain, List.mem_append, List.mem_map, List.mem_range]
    exact Or.inl ⟨k, hk, rfl⟩
  have hmem₂ : ∀ k, k + 1 < n.size → 2 * (n / 2 ^ (k + 1)) ∈ binChain n := fun k hk => by
    simp only [binChain, List.mem_append, List.mem_map, List.mem_range]
    exact Or.inr ⟨k, by omega, rfl⟩
  have hpos : ∀ k < n.size, 1 ≤ n / 2 ^ k := fun k hk =>
    (Nat.one_le_div_iff (by positivity)).mpr (Nat.lt_size.mp hk)
  have hhalf : ∀ k, n / 2 ^ (k + 1) = n / 2 ^ k / 2 := fun k => by
    rw [pow_succ, Nat.div_div_eq_div_mul]
  have hs : 0 < n.size := Nat.size_pos.mpr hn
  refine ⟨fun s hs' => ?_, ?_, fun s hs' => ?_⟩
  · simp only [binChain, List.mem_append, List.mem_map, List.mem_range] at hs'
    rcases hs' with ⟨k, hk, rfl⟩ | ⟨k, hk, rfl⟩
    · exact ⟨hpos k hk, Nat.div_le_self _ _⟩
    · have h1 := hpos (k + 1) (by omega)
      have h2 := Nat.mul_div_le (n / 2 ^ k) 2
      have h3 := Nat.div_le_self n (2 ^ k)
      rw [hhalf]
      rw [hhalf] at h1
      omega
  · simpa using hmem₁ 0 hs
  · simp only [binChain, List.mem_append, List.mem_map, List.mem_range] at hs'
    rcases hs' with ⟨k, hk, rfl⟩ | ⟨k, hk, rfl⟩
    · by_cases h1 : n / 2 ^ k = 1
      · exact Or.inl h1
      · have h2 := hpos k hk
        have hk' : k + 1 < n.size := by
          refine Nat.lt_size.mpr ?_
          have h3 : 2 ≤ n / 2 ^ k := by omega
          have h4 := (Nat.le_div_iff_mul_le (by positivity)).mp h3
          rw [pow_succ]
          linarith
        have h5 := Nat.div_add_mod (n / 2 ^ k) 2
        rw [← hhalf] at h5
        rcases Nat.mod_two_eq_zero_or_one (n / 2 ^ k) with h6 | h6
        · exact Or.inr ⟨_, hmem₁ (k + 1) hk', _, hmem₁ (k + 1) hk', by omega⟩
        · refine Or.inr ⟨_, hmem₂ k hk', _, hmem₁ (n.size - 1) (by omega), ?_⟩
          rw [div_two_pow_size_sub_one hn]
          omega
    · exact Or.inr ⟨_, hmem₁ (k + 1) (by omega), _, hmem₁ (k + 1) (by omega), by omega⟩

/-- A list `S` that passes the check on the targets `ns`, apart from the bound: its entries are
positive and each at most some target, it contains every target, and each entry is `1` or the sum
of two entries. -/
private def Good (ns S : List ℕ) : Prop :=
  (∀ s ∈ S, 0 < s ∧ ∃ n ∈ ns, s ≤ n) ∧ (∀ n ∈ ns, n ∈ S) ∧
    ∀ s ∈ S, s = 1 ∨ ∃ u ∈ S, ∃ v ∈ S, u + v = s

private theorem good_flatMap_binChain {ns : List ℕ} (hpos : ∀ n ∈ ns, 0 < n) :
    Good ns (ns.flatMap binChain) := by
  refine ⟨fun s hs => ?_, fun n hn => ?_, fun s hs => ?_⟩
  · obtain ⟨n, hn, hs⟩ := List.mem_flatMap.mp hs
    obtain ⟨h1, h2⟩ := (binChain_props (hpos n hn)).1 s hs
    exact ⟨h1, n, hn, h2⟩
  · exact List.mem_flatMap.mpr ⟨n, hn, (binChain_props (hpos n hn)).2.1⟩
  · obtain ⟨n, hn, hs⟩ := List.mem_flatMap.mp hs
    rcases (binChain_props (hpos n hn)).2.2 s hs with h | ⟨u, hu, v, hv, huv⟩
    · exact Or.inl h
    · exact Or.inr ⟨u, List.mem_flatMap.mpr ⟨n, hn, hu⟩, v, List.mem_flatMap.mpr ⟨n, hn, hv⟩,
        huv⟩

private theorem length_flatMap_binChain_le (ns : List ℕ) :
    (ns.flatMap binChain).length ≤ 2 * (ns.map fun n => n.size - 1).sum + ns.length := by
  rw [List.length_flatMap]
  calc (ns.map fun n => (binChain n).length).sum
      ≤ (ns.map fun n => 2 * (n.size - 1) + 1).sum :=
        List.sum_le_sum fun n _ => length_binChain_le n
    _ = 2 * (ns.map fun n => n.size - 1).sum + ns.length := by
        rw [List.sum_map_add, List.sum_map_mul_left]
        simp

private theorem pos_of_isAdditionChain {a : List ℕ} (ha : IsAdditionChain a) {x : ℕ}
    (hx : x ∈ a) : 0 < x := by
  obtain ⟨hh, hp, -⟩ := ha
  match a, hh, hp, hx with
  | b :: l, hh, hp, hx =>
    simp only [List.head?_cons, Option.some.injEq] at hh
    subst hh
    rcases List.mem_cons.mp hx with rfl | hx
    · exact Nat.one_pos
    · exact Nat.zero_lt_one.trans (List.rel_of_pairwise_cons hp hx)

private theorem step_of_isAdditionChain {a : List ℕ} (ha : IsAdditionChain a) {x : ℕ}
    (hx : x ∈ a) : x = 1 ∨ ∃ u ∈ a, ∃ v ∈ a, u + v = x := by
  obtain ⟨hh, -, hsum⟩ := ha
  obtain ⟨i, rfl⟩ := List.mem_iff_get.mp hx
  by_cases hi : i.val = 0
  · left
    have hlen : 0 < a.length := by omega
    rw [List.head?_eq_getElem?, List.getElem?_eq_getElem hlen, Option.some.injEq] at hh
    simpa [List.get_eq_getElem, hi] using hh
  · obtain ⟨j, k, -, -, he⟩ := hsum i (by omega)
    exact Or.inr ⟨a[j], List.getElem_mem _, a[k], List.getElem_mem _, by simpa using he.symm⟩

/-- The entries of an addition chain that are at most some target pass the check on the targets,
apart from the bound. -/
private theorem good_filter {ns a : List ℕ} (ha : IsAdditionChain a) (hmem : ∀ n ∈ ns, n ∈ a) :
    Good ns (a.filter fun e => ns.any fun n => decide (e ≤ n)) := by
  refine ⟨fun s hs => ?_, fun n hn => ?_, fun s hs => ?_⟩
  · simp only [List.mem_filter, List.any_eq_true, decide_eq_true_eq] at hs
    exact ⟨pos_of_isAdditionChain ha hs.1, hs.2⟩
  · simp only [List.mem_filter, List.any_eq_true, decide_eq_true_eq]
    exact ⟨hmem n hn, n, hn, le_rfl⟩
  · simp only [List.mem_filter, List.any_eq_true, decide_eq_true_eq] at hs ⊢
    obtain ⟨hsa, n, hn, hsn⟩ := hs
    rcases step_of_isAdditionChain ha hsa with h | ⟨u, hu, v, hv, huv⟩
    · exact Or.inl h
    · have := pos_of_isAdditionChain ha hu
      have := pos_of_isAdditionChain ha hv
      exact Or.inr ⟨u, ⟨hu, n, hn, by omega⟩, v, ⟨hv, n, hn, by omega⟩, huv⟩

/-- A well-formed yes-instance has a list that passes the check, apart from the bound, with at most
`K + 1` entries and at most `2 (size n₁ - 1) + ⋯ + 2 (size nₘ - 1) + m` entries. -/
private theorem exists_good {i : AdditionChainSequenceInstance} (hw : WellFormed i)
    (hf : AdditionChainSequenceFeasible i) : ∃ S, Good i.1 S ∧ S.length ≤ i.2 + 1 ∧
      S.length ≤ 2 * (i.1.map fun n => n.size - 1).sum + i.1.length := by
  obtain ⟨ns, K⟩ := i
  obtain ⟨-, hpos, -⟩ := hw
  obtain ⟨a, ha, hlen, hmem⟩ := hf
  have hT := length_flatMap_binChain_le ns
  have hS := List.length_filter_le (fun e => ns.any fun n => decide (e ≤ n)) a
  by_cases h : (a.filter fun e => ns.any fun n => decide (e ≤ n)).length ≤
      (ns.flatMap binChain).length
  · exact ⟨_, good_filter ha hmem, hS.trans hlen, h.trans hT⟩
  · exact ⟨_, good_flatMap_binChain hpos, by dsimp only at hlen ⊢; omega, hT⟩

/-- **Completeness.** A well-formed instance passes a list that passes the check apart from the
bound and has at most `K + 1` entries. -/
private theorem check_complete {i : AdditionChainSequenceInstance} {S : Certificate}
    (hw : WellFormed i) (hS : Good i.1 S) (hlen : S.length ≤ i.2 + 1) : check i S = true := by
  obtain ⟨ns, K⟩ := i
  obtain ⟨hne, -, hK⟩ := hw
  obtain ⟨hpos, hsub, hstep⟩ := hS
  simp only [check, isStep, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
    decide_eq_true_eq, List.all_eq_true, List.any_eq_true, Bool.or_eq_true]
  refine ⟨⟨⟨⟨⟨fun h => hne (List.eq_nil_of_length_eq_zero h), hK⟩, fun s hs => (hpos s hs).1⟩,
    fun n hn => ⟨n, hsub n hn, rfl⟩⟩, hstep⟩, ?_⟩
  have := List.length_tail (l := S)
  dsimp only at hlen ⊢
  omega

/-! ### The check on raw bit strings -/

/-- `u + v = s` for the values of the payloads, read on `delimit (delimit s ++ u) ++ v`: the
SUBSET-SUM verifier on the numbers `u, v` with target `s` and the mask that selects both. -/
private def sumRaw (c v : List Bool) : Bool :=
  Cslib.Complexity.Karp.SSVerify.ssCheck
    (delimit (normalizeNat (firstFrame c)) ++ delimit (normalizeNat (afterFrame c)) ++
      delimit (normalizeNat v)) [true, true]

/-- An entry `s` of the certificate `W` that is `1` or the sum of two entries of `W`, read on
`delimit W ++ s`. -/
private def stepRaw (W s : List Bool) : Bool :=
  decide (decodeNat s = decodeNat [true]) ||
    anyF (fun c u => anyF sumRaw (delimit (afterFrame c) ++ u) (firstFrame c)) (delimit W ++ s) W

/-- The check on a raw instance `x` and a raw certificate `w`. -/
private def checkRaw (x w : List Bool) : Bool :=
  !frameCountEq [] (firstFrame x) && decide (decodeNat [] < decodeNat (afterFrame x)) &&
    allF (fun c e => decide (decodeNat c < decodeNat e)) [] w &&
    allF (fun W n => anyF (fun n e => decide (decodeNat e = decodeNat n)) n W) w (firstFrame x) &&
    allF stepRaw w w && !frameLt (afterFrame x) (afterFrame w)

/-! ### The raw check reads the decoded instance -/

/-- The bits after the first frame of an encoded list encode its tail. -/
private theorem decode_afterFrame {w : List Bool} {S : List ℕ} (hw : bitDecode w = some S) :
    bitDecode (α := List ℕ) (afterFrame w) = some S.tail := by
  cases w with
  | nil =>
    have h : bitDecode (α := List ℕ) [] = some [] := rfl
    rw [h, Option.some.injEq] at hw
    subst hw
    rfl
  | cons b w =>
    cases hu : undelimit (b :: w) with
    | none =>
      rw [Cslib.Complexity.PolynomialEncoding.decode_list_none_of_undelimit_none (by simp) hu]
        at hw
      cases hw
    | some pr =>
      obtain ⟨p, r⟩ := pr
      rw [(Cslib.CookLevin.undelimit_eq_some_iff _ _ _).mp hu] at hw ⊢
      rw [afterFrame_delimit]
      rw [Cslib.Complexity.PolynomialEncoding.decode_list_delimit] at hw
      obtain ⟨a, -, hra⟩ := Option.bind_eq_some_iff.mp hw
      obtain ⟨l, hl, rfl⟩ := Option.map_eq_some_iff.mp hra
      exact hl

private theorem sumRaw_eq (s u v : List Bool) :
    sumRaw (delimit s ++ u) v = decide (decodeNat u + decodeNat v = decodeNat s) := by
  have he : delimit (normalizeNat s) ++ delimit (normalizeNat u) ++ delimit (normalizeNat v) =
      Cslib.Complexity.Karp.encodeSS [decodeNat u, decodeNat v] (decodeNat s) := by
    simp [Cslib.Complexity.Karp.encodeSS, Cslib.Complexity.FramedCNF.normalizeNat_eq_encode_decode]
  rw [sumRaw, firstFrame_delimit, afterFrame_delimit, he, Bool.eq_iff_iff,
    Cslib.Complexity.Karp.SSVerify.ssCheck_encode, decide_eq_true_iff]
  simp [Cslib.Complexity.Karp.SSVerify.pick]

private theorem stepRaw_eq (Ww s : List Bool) {W : Certificate} {n : ℕ}
    (hW : bitDecode Ww = some W) (hs : bitDecode (α := ℕ) s = some n) :
    stepRaw Ww s = isStep W n := by
  have hn := Option.some.inj hs
  have h1 : decodeNat [true] = 1 := rfl
  simp only [stepRaw, isStep, hn, h1]
  congr 1
  rw [anyF_decode hW]
  intro u a hu
  simp only [firstFrame_delimit, afterFrame_delimit]
  rw [anyF_decode hW]
  intro v b hv
  rw [sumRaw_eq, Option.some.inj hu, Option.some.inj hv, hn]

/-- On a decoded instance and certificate, the raw check is the check. -/
private theorem checkRaw_eq {x w : List Bool} {i : AdditionChainSequenceInstance}
    {S : Certificate} (hx : bitDecode x = some i) (hw : bitDecode w = some S) :
    checkRaw x w = check i S := by
  obtain ⟨ns, K⟩ := i
  obtain ⟨hns, hK⟩ := decode_pair_fields hx
  have h0 : decodeNat [] = 0 := rfl
  have hpos : allF (fun c e => decide (decodeNat c < decodeNat e)) [] w =
      S.all fun s => decide (0 < s) := by
    rw [allF_decode hw]
    intro e s he
    rw [Option.some.inj he, h0]
  have hsub : allF (fun W n => anyF (fun n e => decide (decodeNat e = decodeNat n)) n W) w
      (firstFrame x) = ns.all fun n => S.any fun s => decide (s = n) := by
    rw [allF_decode hns]
    intro n m hn
    rw [anyF_decode hw]
    intro e s he
    rw [Option.some.inj he, Option.some.inj hn]
  have hstep : allF stepRaw w w = S.all (isStep S) := by
    rw [allF_decode hw]
    intro s n hs
    exact stepRaw_eq w s hw hs
  simp only [checkRaw, check, hpos, hsub, hstep, frameCountEq_decode hns,
    frameLt_decode (decode_afterFrame hw), Option.some.inj hK, h0]

/-! ### The raw check is polynomial-time -/

private theorem polyCheckRaw {X W : List Bool → List Bool} (hX : IsPolyTime X)
    (hW : IsPolyTime W) : IsPolyTime fun s => checkRaw (X s) (W s) := by
  have hF := polyFirstFrame
  have hA := polyAfterFrame
  have hNil := Cslib.Complexity.isPolyTime_const (α := List Bool) ([] : List Bool)
  have hOne := Cslib.Complexity.isPolyTime_const (α := List Bool) [true]
  have hTwo := Cslib.Complexity.isPolyTime_const (α := List Bool) [true, true]
  have hn := Cslib.Complexity.FramedCNF.NormalizeMachine.isPolyTime_normalizeNat
  have hd := Cslib.Complexity.PolynomialEncoding.StreamScan.polyDelimit
  have hSum : IsPolyTime fun s => sumRaw (firstFrame s) (afterFrame s) := by
    have h₁ := ((hF.comp hF).comp hn).comp hd
    have h₂ := ((hF.comp hA).comp hn).comp hd
    have h₃ := (hA.comp hn).comp hd
    exact (Cslib.Complexity.PolynomialEncoding.StreamScan.polyPair
      (Cslib.Complexity.PolynomialEncoding.StreamScan.polyAppend
        (Cslib.Complexity.PolynomialEncoding.StreamScan.polyAppend h₁ h₂) h₃) hTwo).comp
      Cslib.Complexity.Karp.isPolyTime_ssCheck
  have hPair : IsPolyTime fun s => anyF sumRaw (delimit (afterFrame (firstFrame s)) ++
      afterFrame s) (firstFrame (firstFrame s)) :=
    polyAnyF hSum (polyPack (hF.comp hA) hA) (hF.comp hF)
  have hStep : IsPolyTime fun s => stepRaw (firstFrame s) (afterFrame s) :=
    combine Bool.or (polyNatEq hA hOne) (polyAnyF hPair (polyPack hF hA) hF)
  have hMem : IsPolyTime fun s =>
      anyF (fun n e => decide (decodeNat e = decodeNat n)) (afterFrame s) (firstFrame s) :=
    polyAnyF (polyNatEq hA hF) hA hF
  have hNS := hX.comp hF
  have hK := hX.comp hA
  exact combine Bool.and (combine Bool.and (combine Bool.and (combine Bool.and
    (combine Bool.and (polyNotB (polyFrameCountEq hNil hNS)) (polyNatLt hNil hK))
    (polyAllF (polyNatLt hF hA) hNil hW)) (polyAllF hMem hW hNS)) (polyAllF hStep hW hW))
    (polyNotB (polyFrameLt hK (hW.comp hA)))

/-! ### Helpers copied from other modules

Each helper here copies or adapts a private declaration of another module, named in its note.
-/

-- Adapted from the private `verify` of `ConjunctiveBooleanQueryMemNP.lean`.
/-- **The verifier.** The instance and the certificate decode, and the check passes. -/
private def verify (q : List Bool × List Bool) : Bool :=
  (bitDecode (α := AdditionChainSequenceInstance) q.1).isSome &&
    (bitDecode (α := Certificate) q.2).isSome && checkRaw q.1 q.2

-- Adapted from the private `polyVerify` of `ConjunctiveBooleanQueryMemNP.lean`.
private theorem polyVerify : IsPolyTime verify := by
  have hu : IsPolyTime Cslib.Complexity.PolynomialEncoding.StreamScan.unframeBits :=
    Cslib.Complexity.PolynomialEncoding.StreamScan.polyBlocks _ _ _
  have hX := polyFirstFrame.comp hu
  have hW := polyAfterFrame.comp hu
  have hinst : PolyDecodable AdditionChainSequenceInstance :=
    polyDecodable_prod (polyDecodable_list polyDecodable_nat) polyDecodable_nat
  have hcert : PolyDecodable Certificate := polyDecodable_list polyDecodable_nat
  have h := combine Bool.and (combine Bool.and (hinst _ hX) (hcert _ hW)) (polyCheckRaw hX hW)
  refine MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyFromRaw h fun q => ?_
  obtain ⟨x, w⟩ := q
  have he : bitEncode (x, w) = delimit (bitEncode x) ++ bitEncode w := rfl
  simp only [he, Function.comp_apply, firstFrame_delimit, afterFrame_delimit,
    Cslib.Complexity.PolynomialEncoding.StreamScan.unframeBits_encode, verify]

-- Copy of the private lemma `size_decodeNat_le` of `ConjunctiveBooleanQueryMemNP.lean`.
private theorem size_decodeNat_le (p : List Bool) : (decodeNat p).size ≤ p.length + 1 := by
  rw [← BinaryNatEncoding.length_encodeNat,
    ← Cslib.Complexity.FramedCNF.normalizeNat_eq_encode_decode]
  exact Cslib.Complexity.FramedCNF.length_normalizeNat_le p

/-! ### The certificate is short -/

/-- **The certificate is short.** A list whose entries are each at most some target, with at most
`2 (size n₁ - 1) + ⋯ + 2 (size nₘ - 1) + m` entries, is at most `9 (|x| + 1)²` bits long on an
encoding `x` of the instance. -/
private theorem length_encode_le {x : List Bool} {ns : List ℕ} {K : ℕ}
    (hx : bitDecode x = some (ns, K)) {S : Certificate} (hS : ∀ s ∈ S, ∃ n ∈ ns, s ≤ n)
    (hlen : S.length ≤ 2 * (ns.map fun n => n.size - 1).sum + ns.length) :
    (bitEncode S).length ≤ 9 * (x.length + 1) ^ 2 := by
  obtain ⟨p, r, rfl, hp, -⟩ := Cslib.Complexity.PolynomialEncoding.decoded_pair_parts hx
  have hsum : (ns.map fun n => n.size - 1).sum ≤ p.length :=
    sum_le_of_decode (fun n => n.size - 1) (fun b a hb => by
      rw [← Option.some.inj hb]
      have := size_decodeNat_le b
      omega) hp
  have hns : ns.length ≤ p.length :=
    Cslib.Complexity.PolynomialEncoding.decoded_list_length_le hp
  have hsize : ∀ s ∈ S, s.size ≤ p.length + 1 := by
    intro s hs
    obtain ⟨n, hn, hsn⟩ := hS s hs
    have h1 := Nat.size_le_size hsn
    have h2 : n.size - 1 ≤ (ns.map fun n => n.size - 1).sum :=
      List.le_sum_of_mem (List.mem_map_of_mem hn)
    omega
  have hb := Cslib.Complexity.PolynomialEncoding.list_nat_encode_length_le S (p.length + 1) hsize
  simp only [List.length_append, length_delimit]
  have h₁ : S.length * (2 * (p.length + 1) + 1) ≤ 3 * p.length * (2 * p.length + 3) :=
    Nat.mul_le_mul (by omega) (by omega)
  have h₂ : 3 * p.length * (2 * p.length + 3) ≤ 9 * (p.length + 1) ^ 2 := by nlinarith
  have h₃ : (p.length + 1) ^ 2 ≤ (2 * p.length + 1 + r.length + 1) ^ 2 :=
    Nat.pow_le_pow_left (by omega) 2
  exact hb.trans (h₁.trans (h₂.trans (Nat.mul_le_mul_left 9 h₃)))

/-- **ADDITION CHAIN FOR A SEQUENCE belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem additionChainSequence_mem_NP :
    additionChainSequenceDec ∈ Cslib.Complexity.NP := by
  classical
  refine ⟨Polynomial.C 9 * (Polynomial.X + 1) ^ 2, verify, polyVerify, fun x => ?_⟩
  cases hx : bitDecode (α := AdditionChainSequenceInstance) x with
  | none =>
    simp [additionChainSequenceDec, hx, verify]
  | some i =>
    simp only [additionChainSequenceDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨hw, hf⟩
      obtain ⟨S, hS, hlen, hshort⟩ := exists_good hw hf
      refine ⟨bitEncode S, ?_, ?_⟩
      · obtain ⟨ns, K⟩ := i
        simpa using length_encode_le hx (fun s hs => (hS.1 s hs).2) hshort
      · simp only [verify, hx, bitDecode_bitEncode, Option.isSome_some, Bool.true_and,
          checkRaw_eq hx (bitDecode_bitEncode S)]
        exact check_complete hw hS hlen
    · rintro ⟨w, -, hv⟩
      cases hw : bitDecode (α := Certificate) w with
      | none => simp [verify, hw] at hv
      | some S =>
        simp only [verify, hx, hw, Option.isSome_some, Bool.true_and, checkRaw_eq hx hw] at hv
        exact check_sound hv

end MetaMathlibExt.Complexity.NPComplete.AdditionChainSequence
