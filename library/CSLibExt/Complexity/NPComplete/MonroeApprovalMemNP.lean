/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.MonroeApprovalDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.FramedCNF.NormalizeMachine
import CSLibExt.Computability.Complexity.Karp.SubsetSumComplete
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameCount
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Sort

/-!
# MONROE MULTIWINNER (approval misrepresentation) belongs to NP

* `monroeApproval_mem_NP`: MONROE MULTIWINNER (approval misrepresentation) belongs to NP.

The split into a check on decoded values and its reading on raw bit strings follows
`CSLibExt.Complexity.NPComplete.ConjunctiveBooleanQueryMemNP`; the normalizing scan and the lemmas
on frames follow those of `CSLibExt.Complexity.NPComplete.KAnonymityMemNP`.
-/

/-
Implementation notes.

A certificate for an instance with candidates `0, …, m - 1`, voters `v₀, …, vₙ₋₁`, committee
size `k` and misrepresentation bound `R` is a tuple `(C, P, U, s)`: the committee `C`, a list of
candidates; for each voter `vⱼ`, a pair `(aⱼ, bⱼ)` of its representative `aⱼ` and a bit `bⱼ`; a
list `U` whose length `q` is the size of the smallest group; and a natural number `s`, the unused
part of `R`. The check `check i T` asks that

* every approval vector has `m` entries;
* the entries of `C` are distinct, they are below `m`, and there are `k` of them;
* there are as many pairs as voters, each `aⱼ` has an entry in the approval vector of `vⱼ`, and
  `bⱼ` is true exactly when `vⱼ` does not approve `aⱼ`;
* every `aⱼ` belongs to `C`, and every member of `C` is some `aⱼ`;
* every member of `C` represents at least `q` and fewer than `q + 2` voters, and some member
  represents fewer than `q + 1`;
* the number of voters with `bⱼ` true, plus `s`, is `R`.

For `k ≥ 1` groups that hold `n` voters in all, sizes between `q` and `q + 1`, one of them `q`,
are exactly sizes between `⌊n/k⌋` and `⌈n/k⌉` (`monroe_bounds`, `monroe_sizes`), so the check
needs no division.

* `check_sound`, `check_complete`: a passing certificate gives a well-formed instance with a
  committee and an assignment that meet the Monroe criterion within the bound, and such a
  committee and assignment give a passing certificate (`certificateOf`), which has at most
  `16 (|x| + 1)²` bits on an encoding `x` (`length_certificateOf_le`).
* `verify`: the check on bit strings, read on the raw input (`checkRaw_eq`) with the loops over
  frames of `Cslib.Complexity.PolynomialEncoding.FrameLoop`, the frame-multiplicity check
  `Cslib.Complexity.PolynomialEncoding.FrameCount.countCheck` on the committee and on the
  representatives, both normalized as `Cslib.Complexity.FramedCNF.normalizeNat` does, and the
  SUBSET-SUM verifier `Cslib.Complexity.Karp.SSVerify.ssCheck`, which adds the number of
  misrepresented voters to `s` (`polyVerify`).
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.MonroeApproval

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open Cslib.Complexity.PolynomialEncoding.StreamScan
open Cslib.Complexity.PolynomialEncoding.FrameMap
open Cslib.Complexity.PolynomialEncoding.FrameCount
open Cslib.Complexity.FramedCNF (normalizeNat normalizeNat_eq_encode_decode)
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyFromRaw)
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)

/-! ### Helpers copied or adapted from other modules -/

-- Copy of the step of `firstFrame` (`cutStep true false` in `FrameLoop`), run in every frame.
private def firstStep (q : Option Bool) (b : Bool) : Option Bool × List Bool :=
  match q with
  | none => (none, [])
  | some false => (if b then some true else none, [])
  | some true => (some false, [b])

-- Copy of the private `natStep` of `KAnonymityMemNP`: the step of a scan normalizing a payload.
private def natStep (_ : Option Bool) (b : Bool) : Option Bool × List Bool := (some b, [b])

-- Copy of the private `natFinish` of `KAnonymityMemNP`.
private def natFinish (q : Option Bool) : List Bool := if q = some false then [true] else []

-- Copy of the private `scan_nat_aux` of `KAnonymityMemNP`.
private theorem scan_nat_aux (p : List Bool) (q : Option Bool) :
    scan natStep natFinish q p = p ++ natFinish (p.getLast?.or q) := by
  induction p generalizing q with
  | nil => rfl
  | cons b p ih =>
    simp only [scan, natStep, ih, List.cons_append]
    cases p <;> simp [List.getLast?_cons]

-- Copy of the private `scan_nat` of `KAnonymityMemNP`.
private theorem scan_nat (p : List Bool) : scan natStep natFinish none p = normalizeNat p := by
  rw [scan_nat_aux, normalizeNat]
  cases h : p.getLast? with
  | none => simp [natFinish]
  | some b => cases b <;> simp [natFinish]

-- Written for this check; it reads frames as the private `clientRaw` of `KMedianMemNP` does.
/-- A voter's pair `p` fits its approval vector `row`, read on `delimit c ++ delimit row ++ p`. -/
private def voterOkRaw (_ row p : List Bool) : Bool :=
  frameLt (firstFrame p) row &&
    ((frameAt (firstFrame p) row).headD false == !(afterFrame p).headD false)

-- Copy of the private `decodeNat_eq_of_decode` of `ConjunctiveBooleanQueryMemNP`.
private theorem decodeNat_of_decode {p : List Bool} {n : ℕ}
    (h : bitDecode (α := ℕ) p = some n) : decodeNat p = n :=
  Option.some.inj h

-- Adapted from the private `bitDecode_list_iff` of `KAnonymityMemNP` (its forward half).
private theorem frames_of_decode {α : Type} [BitstringEncoding α] {x : List Bool} {l : List α}
    (h : bitDecode (α := List α) x = some l) :
    ∃ bs : List (List Bool), x = (bs.map delimit).flatten ∧
      List.Forall₂ (fun b a => bitDecode (α := α) b = some a) bs l := by
  change (undelimitBlocks x).bind (List.mapM bitDecode) = some l at h
  obtain ⟨bs, hb, hm⟩ := Option.bind_eq_some_iff.mp h
  exact ⟨bs, Cslib.Complexity.PolynomialEncoding.blocks_decode_sound hb,
    List.mapM_eq_some_iff_forall₂.mp hm⟩

-- Adapted from the private `bitDecode_list_iff` of `KAnonymityMemNP` (its backward half).
private theorem decode_of_frames {α : Type} [BitstringEncoding α] {bs : List (List Bool)}
    {l : List α} (h : List.Forall₂ (fun b a => bitDecode (α := α) b = some a) bs l) :
    bitDecode (α := List α) (bs.map delimit).flatten = some l := by
  change (undelimitBlocks _).bind (List.mapM bitDecode) = some l
  rw [undelimitBlocks_flatten_delimit, Option.bind_some]
  exact List.mapM_eq_some_iff_forall₂.mpr h

-- Copy of the private `countCheck_frames` of `KAnonymityMemNP`.
private theorem countCheck_frames (dir : Bool) (L : List (List Bool)) (u : List Bool) :
    countCheck dir (L.map delimit).flatten u =
      L.all fun s => decide (u.length ≤ L.count s) == dir := by
  simp [countCheck, undelimitBlocks_flatten_delimit]

-- Copy of the private `size_decodeNat_le` of `ConjunctiveBooleanQueryMemNP`.
private theorem size_decodeNat_le (p : List Bool) : (decodeNat p).size ≤ p.length + 1 := by
  rw [← BinaryNatEncoding.length_encodeNat, ← normalizeNat_eq_encode_decode]
  exact Cslib.Complexity.FramedCNF.length_normalizeNat_le p

-- Adapted from the private `length_encode_pairs_le` of `ConjunctiveBooleanQueryMemNP`.
private theorem length_encode_pairs_le (ps : List (ℕ × Bool)) (t : ℕ)
    (h : ∀ p ∈ ps, p.1.size ≤ t) : (bitEncode ps).length ≤ ps.length * (4 * t + 5) := by
  induction ps with
  | nil => change (0 : ℕ) ≤ _; exact Nat.zero_le _
  | cons p ps ih =>
    have hp := h p (by simp)
    have hps := ih fun q hq => h q (by simp [hq])
    change (delimit (delimit (encodeNat p.1) ++ [p.2]) ++ bitEncode ps).length ≤ _
    simp only [List.length_append, length_delimit, BinaryNatEncoding.length_encodeNat,
      List.length_cons, List.length_nil, Nat.add_mul]
    omega

/-! ### Group sizes -/

/-- Group sizes between `q` and `q + 1`, one of them at most `q`, lie between `⌊n/k⌋` and
`⌈n/k⌉`, for `k` groups holding `n` members in all. -/
private theorem monroe_bounds {ι : Type*} (G : Finset ι) (s : ι → ℕ) {n k q : ℕ}
    (hn : ∑ c ∈ G, s c = n) (hk : G.card = k) (hlo : ∀ c ∈ G, q ≤ s c)
    (hhi : ∀ c ∈ G, s c ≤ q + 1) (hmin : ∃ c ∈ G, s c ≤ q) :
    ∀ c ∈ G, n / k ≤ s c ∧ s c ≤ (n + k - 1) / k := by
  classical
  obtain ⟨c₀, hc₀, hc₀q⟩ := hmin
  have hk0 : 0 < k := hk ▸ Finset.card_pos.mpr ⟨c₀, hc₀⟩
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  -- the other groups, once one group `c` is set aside
  have rest (c : ι) (hc : c ∈ G) :
      k' * q ≤ ∑ d ∈ G.erase c, s d ∧ ∑ d ∈ G.erase c, s d ≤ k' * (q + 1) := by
    have hcard : (G.erase c).card = k' := by rw [Finset.card_erase_of_mem hc, hk]; rfl
    constructor
    · have h := Finset.card_nsmul_le_sum (G.erase c) s q
        (fun d hd => hlo d (Finset.mem_of_mem_erase hd))
      rwa [hcard, smul_eq_mul] at h
    · have h := Finset.sum_le_card_nsmul (G.erase c) s (q + 1)
        (fun d hd => hhi d (Finset.mem_of_mem_erase hd))
      rwa [hcard, smul_eq_mul] at h
  have hsplit (c : ι) (hc : c ∈ G) : s c + ∑ d ∈ G.erase c, s d = n :=
    (Finset.add_sum_erase G s hc).trans hn
  have hup : n < (q + 1) * (k' + 1) := by
    have := hsplit c₀ hc₀
    have := (rest c₀ hc₀).2
    have e : (q + 1) * (k' + 1) = k' * (q + 1) + (q + 1) := by ring
    omega
  have hdiv : n / (k' + 1) = q := by
    apply le_antisymm
    · have := (Nat.div_lt_iff_lt_mul hk0).mpr hup
      omega
    · apply (Nat.le_div_iff_mul_le hk0).mpr
      have := hsplit c₀ hc₀
      have := (rest c₀ hc₀).1
      have := hlo c₀ hc₀
      have e : q * (k' + 1) = k' * q + q := by ring
      omega
  intro c hc
  refine ⟨hdiv ▸ hlo c hc, ?_⟩
  rcases Nat.lt_or_ge (s c) (q + 1) with h | h
  · calc s c ≤ q := by omega
      _ = n / (k' + 1) := hdiv.symm
      _ ≤ (n + (k' + 1) - 1) / (k' + 1) := Nat.div_le_div_right (by omega)
  · have hsc : s c = q + 1 := le_antisymm (hhi c hc) h
    have := (rest c hc).1
    have := hsplit c hc
    rw [hsc]
    apply (Nat.le_div_iff_mul_le hk0).mpr
    have e : (q + 1) * (k' + 1) = k' * q + q + k' + 1 := by ring
    omega

/-- Group sizes between `⌊n/k⌋` and `⌈n/k⌉` stay below `⌊n/k⌋ + 2`, and one of them is
`⌊n/k⌋`, for `k > 0` groups holding `n` members in all. -/
private theorem monroe_sizes {ι : Type*} (G : Finset ι) (s : ι → ℕ) {n k : ℕ}
    (hn : ∑ c ∈ G, s c = n) (hk : G.card = k) (hk0 : 0 < k)
    (h : ∀ c ∈ G, n / k ≤ s c ∧ s c ≤ (n + k - 1) / k) :
    (∀ c ∈ G, s c < n / k + 2) ∧ ∃ c ∈ G, s c < n / k + 1 := by
  have hlt : n < n / k * k + k := Nat.lt_div_mul_add hk0
  constructor
  · intro c hc
    have h₁ : (n + k - 1) / k < n / k + 2 := by
      apply (Nat.div_lt_iff_lt_mul hk0).mpr
      have e : (n / k + 2) * k = n / k * k + k + k := by ring
      omega
    exact lt_of_le_of_lt (h c hc).2 h₁
  · by_contra hc
    simp only [not_exists, not_and, not_lt] at hc
    have h₁ := Finset.card_nsmul_le_sum G s (n / k + 1) hc
    rw [hk, smul_eq_mul, hn] at h₁
    have e : k * (n / k + 1) = n / k * k + k := by ring
    omega

/-! ### The check on decoded instances -/

/-- A certificate: the committee, for each voter its representative and whether it is
misrepresented, a list whose length is the size of the smallest group, and the unused part of the
misrepresentation bound. -/
private abbrev Certificate := List ℕ × List (ℕ × Bool) × List Bool × ℕ

/-- The voter with approval vector `row` has an entry for its representative `p.1`, and `p.2` is
true exactly when that entry is false. -/
private def voterOk (row : List Bool) (p : ℕ × Bool) : Bool :=
  decide (p.1 < row.length) && (row.getD p.1 false == !p.2)

/-- Every representative of the pairs `ps` represents at least `t` voters (`dir = true`), or
every one represents fewer than `t` voters (`dir = false`). -/
private def groupsAll (ps : List (ℕ × Bool)) (t : ℕ) (dir : Bool) : Bool :=
  ps.all fun p => decide (t ≤ (ps.map Prod.fst).count p.1) == dir

/-- The check of a certificate against a decoded instance. -/
private def check (i : MonroeApprovalInstance) (T : Certificate) : Bool :=
  i.2.1.all (fun row => decide (row.length = i.1)) && decide T.1.Nodup &&
    T.1.all (fun c => decide (c < i.1)) && decide (T.1.length = i.2.2.1) &&
    (decide (i.2.1.length = T.2.1.length) && (i.2.1.zip T.2.1).all fun p => voterOk p.1 p.2) &&
    T.2.1.all (fun p => T.1.any fun c => decide (p.1 = c)) &&
    T.1.all (fun c => T.2.1.any fun p => decide (p.1 = c)) &&
    groupsAll T.2.1 T.2.2.1.length true && groupsAll T.2.1 (T.2.2.1.length + 2) false &&
    !groupsAll T.2.1 (T.2.2.1.length + 1) true &&
    decide ((T.2.1.map Prod.snd).count true + T.2.2.2 = i.2.2.2)

private theorem groupsAll_true {ps : List (ℕ × Bool)} {t : ℕ} :
    groupsAll ps t true = true ↔ ∀ p ∈ ps, t ≤ (ps.map Prod.fst).count p.1 := by
  simp [groupsAll]

private theorem groupsAll_false {ps : List (ℕ × Bool)} {t : ℕ} :
    groupsAll ps t false = true ↔ ∀ p ∈ ps, (ps.map Prod.fst).count p.1 < t := by
  simp [groupsAll]

private theorem groupsAll_eq_false {ps : List (ℕ × Bool)} {t : ℕ} :
    groupsAll ps t true = false ↔ ∃ p ∈ ps, (ps.map Prod.fst).count p.1 < t := by
  simp [groupsAll]

/-- The check, as a conjunction of propositions. -/
private theorem check_iff {m k R S : ℕ} {V : List (List Bool)} {C : List ℕ}
    {P : List (ℕ × Bool)} {U : List Bool} :
    check (m, V, k, R) (C, P, U, S) = true ↔
      (∀ row ∈ V, row.length = m) ∧ C.Nodup ∧ (∀ c ∈ C, c < m) ∧ C.length = k ∧
      (V.length = P.length ∧ ∀ p ∈ V.zip P, voterOk p.1 p.2 = true) ∧
      (∀ p ∈ P, ∃ c ∈ C, p.1 = c) ∧ (∀ c ∈ C, ∃ p ∈ P, p.1 = c) ∧
      (∀ p ∈ P, U.length ≤ (P.map Prod.fst).count p.1) ∧
      (∀ p ∈ P, (P.map Prod.fst).count p.1 < U.length + 2) ∧
      (∃ p ∈ P, (P.map Prod.fst).count p.1 < U.length + 1) ∧
      (P.map Prod.snd).count true + S = R := by
  simp only [check, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq, List.all_eq_true,
    List.any_eq_true, groupsAll_true, groupsAll_false, groupsAll_eq_false, and_assoc]

/-- **Soundness.** A passing certificate gives a well-formed instance with a committee and an
assignment that meet the Monroe criterion within the bound. -/
private theorem check_sound {i : MonroeApprovalInstance} {T : Certificate}
    (h : check i T = true) : WellFormed i ∧ MonroeApprovalFeasible i := by
  classical
  obtain ⟨m, V, k, R⟩ := i
  obtain ⟨C, P, U, S⟩ := T
  obtain ⟨hrows, hnd, hltm, hk, ⟨hlen, hvote⟩, hmem, hused, hlo, hhi, hmin, hmis⟩ :=
    check_iff.mp h
  -- the voters' representatives
  have hvj (j : ℕ) (hj : j < V.length) :
      (P[j]'(hlen ▸ hj)).1 < V[j].length ∧
        V[j].getD (P[j]'(hlen ▸ hj)).1 false = !(P[j]'(hlen ▸ hj)).2 := by
    have hm : (V[j], P[j]'(hlen ▸ hj)) ∈ V.zip P := by
      rw [List.mem_iff_getElem]
      exact ⟨j, by simp [← hlen, hj], by simp⟩
    simpa [voterOk] using hvote _ hm
  let w : Fin V.length → Fin m := fun v =>
    ⟨(P[v.1]'(hlen ▸ v.2)).1, (hvj v.1 v.2).1.trans_eq (hrows _ (List.getElem_mem v.2))⟩
  have hw (v : Fin V.length) : (w v : ℕ) = (P[v.1]'(hlen ▸ v.2)).1 := rfl
  have hP (v : Fin V.length) : P[v.1]'(hlen ▸ v.2) ∈ P := List.getElem_mem _
  let C' : Finset (Fin m) := Finset.univ.filter fun c => (c : ℕ) ∈ C
  have hC'mem (c : Fin m) : c ∈ C' ↔ (c : ℕ) ∈ C := by simp [C']
  have hwC' (v : Fin V.length) : w v ∈ C' := by
    rw [hC'mem, hw]
    obtain ⟨c, hc, hpc⟩ := hmem _ (hP v)
    exact hpc ▸ hc
  have hC'card : C'.card = k := by
    have hmap : C'.map Fin.valEmbedding = C.toFinset := by
      ext x
      simp only [Finset.mem_map, hC'mem, Fin.valEmbedding_apply, List.mem_toFinset]
      constructor
      · rintro ⟨c, hc, rfl⟩
        exact hc
      · intro hx
        exact ⟨⟨x, hltm x hx⟩, hx, rfl⟩
    rw [← Finset.card_map Fin.valEmbedding, hmap, List.toFinset_card_of_nodup hnd, hk]
  have hfst : P.map Prod.fst = List.ofFn fun v => (w v : ℕ) := by
    apply List.ext_getElem (by simp [hlen])
    intro j h₁ h₂
    simp [hw]
  have hcount (c : Fin m) :
      (assigned (m, V, k, R) w c).card = (P.map Prod.fst).count (c : ℕ) := by
    rw [hfst, List.count_ofFn]
    congr 1
  have hpre (c : Fin m) (hc : c ∈ C') : ∃ v, w v = c := by
    obtain ⟨p, hp, hpc⟩ := hused c ((hC'mem c).mp hc)
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hp
    exact ⟨⟨j, hlen ▸ hj⟩, Fin.ext hpc⟩
  have hne : C ≠ [] := by
    obtain ⟨p, hp, -⟩ := hmin
    obtain ⟨c, hc, -⟩ := hmem p hp
    exact List.ne_nil_of_mem hc
  refine ⟨⟨hrows, hk ▸ List.length_pos_iff.mpr hne⟩, C', hC'card, w, hwC', hpre, ?_, ?_⟩
  · -- the Monroe criterion
    have hsum : ∑ c ∈ C', (assigned (m, V, k, R) w c).card = V.length := by
      have h₁ := Finset.card_eq_sum_card_fiberwise (f := w) (s := Finset.univ) (t := C')
        (fun v _ => hwC' v)
      simpa [assigned] using h₁.symm
    refine monroe_bounds C' _ hsum hC'card (q := U.length) (fun c hc => ?_) (fun c hc => ?_) ?_
    · obtain ⟨v, rfl⟩ := hpre c hc
      rw [hcount, hw]
      exact hlo _ (hP v)
    · obtain ⟨v, rfl⟩ := hpre c hc
      rw [hcount, hw]
      have := hhi _ (hP v)
      omega
    · obtain ⟨p, hp, hpq⟩ := hmin
      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hp
      refine ⟨w ⟨j, hlen ▸ hj⟩, hwC' _, ?_⟩
      rw [hcount]
      exact Nat.lt_succ_iff.mp hpq
  · -- the misrepresentation
    have hsnd : P.map Prod.snd = List.ofFn fun v : Fin V.length => (P[v.1]'(hlen ▸ v.2)).2 := by
      apply List.ext_getElem (by simp [hlen])
      intro j h₁ h₂
      simp
    have hmr : misrepresentation (m, V, k, R) w = (P.map Prod.snd).count true := by
      rw [hsnd, List.count_ofFn, misrepresentation]
      congr 1
      ext v
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, List.get_eq_getElem]
      rw [hw, (hvj v.1 v.2).2]
      simp
    change misrepresentation (m, V, k, R) w ≤ R
    omega

/-- The certificate of a committee `C'` and an assignment `w`. -/
private def certificateOf (i : MonroeApprovalInstance) (C' : Finset (Fin i.1))
    (w : Fin i.2.1.length → Fin i.1) : Certificate :=
  ((C'.map Fin.valEmbedding).sort,
    List.ofFn fun v => ((w v : ℕ), !((i.2.1.get v).getD (w v) false)),
    List.replicate (i.2.1.length / i.2.2.1) true, i.2.2.2 - misrepresentation i w)

/-- **Completeness.** A well-formed instance with a committee and an assignment that meet the
Monroe criterion within the bound passes their certificate. -/
private theorem check_complete {i : MonroeApprovalInstance} (hwf : WellFormed i)
    {C' : Finset (Fin i.1)} (hC' : C'.card = i.2.2.1) {w : Fin i.2.1.length → Fin i.1}
    (h₁ : ∀ v, w v ∈ C') (h₂ : ∀ c ∈ C', ∃ v, w v = c)
    (h₃ : ∀ c ∈ C', i.2.1.length / i.2.2.1 ≤ (assigned i w c).card ∧
      (assigned i w c).card ≤ (i.2.1.length + i.2.2.1 - 1) / i.2.2.1)
    (h₄ : misrepresentation i w ≤ i.2.2.2) :
    check i (certificateOf i C' w) = true := by
  classical
  obtain ⟨m, V, k, R⟩ := i
  obtain ⟨hrows, hk0⟩ := hwf
  dsimp only at hrows hk0 hC' w h₁ h₂ h₃ h₄
  change check (m, V, k, R) ((C'.map Fin.valEmbedding).sort,
    List.ofFn (fun v : Fin V.length => ((w v : ℕ), !((V.get v).getD (w v) false))),
    List.replicate (V.length / k) true, R - misrepresentation (m, V, k, R) w) = true
  set Cl := (C'.map Fin.valEmbedding).sort with hCl
  set Pl := List.ofFn fun v : Fin V.length => ((w v : ℕ), !((V.get v).getD (w v) false))
    with hPl
  have hClmem (c : ℕ) : c ∈ Cl ↔ ∃ c' ∈ C', (c' : ℕ) = c := by simp [hCl]
  have hCllen : Cl.length = k := by simp [hCl, hC']
  have hfst : Pl.map Prod.fst = List.ofFn fun v => (w v : ℕ) := by
    simp [hPl, List.map_ofFn, Function.comp_def]
  have hcount (c : Fin m) :
      (Pl.map Prod.fst).count (c : ℕ) = (assigned (m, V, k, R) w c).card := by
    rw [hfst, List.count_ofFn]
    congr 1
  have hsum : ∑ c ∈ C', (assigned (m, V, k, R) w c).card = V.length := by
    have := Finset.card_eq_sum_card_fiberwise (f := w) (s := Finset.univ) (t := C')
      (fun v _ => h₁ v)
    simpa [assigned] using this.symm
  obtain ⟨hhi, hmin⟩ := monroe_sizes C' _ hsum hC' hk0 h₃
  have hPmem (p : ℕ × Bool) (hp : p ∈ Pl) :
      ∃ v, p = ((w v : ℕ), !((V.get v).getD (w v) false)) := by
    obtain ⟨v, rfl⟩ := List.mem_ofFn.mp hp
    exact ⟨v, rfl⟩
  refine check_iff.mpr ⟨hrows, (Finset.sortedLT_sort _).nodup, ?_, hCllen, ⟨by simp [hPl], ?_⟩,
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- the committee members are candidates
    intro c hc
    obtain ⟨c', -, rfl⟩ := (hClmem c).mp hc
    exact c'.2
  · -- each voter's pair
    intro p hp
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hp
    have hjV : j < V.length := by simp at hj; omega
    simp only [List.getElem_zip, hPl, List.getElem_ofFn, voterOk, Bool.and_eq_true,
      decide_eq_true_eq, beq_iff_eq, Bool.not_not]
    refine ⟨?_, ?_⟩
    · rw [hrows _ (List.getElem_mem hjV)]
      exact (w ⟨j, hjV⟩).2
    · rfl
  · -- every representative is in the committee
    intro p hp
    obtain ⟨v, rfl⟩ := hPmem p hp
    exact ⟨w v, (hClmem _).mpr ⟨w v, h₁ v, rfl⟩, rfl⟩
  · -- every committee member represents a voter
    intro c hc
    obtain ⟨c', hc', rfl⟩ := (hClmem c).mp hc
    obtain ⟨v, rfl⟩ := h₂ c' hc'
    exact ⟨_, List.mem_ofFn.mpr ⟨v, rfl⟩, rfl⟩
  · -- every group has at least `⌊n/k⌋` voters
    intro p hp
    obtain ⟨v, rfl⟩ := hPmem p hp
    rw [List.length_replicate, hcount]
    exact (h₃ _ (h₁ v)).1
  · -- every group has fewer than `⌊n/k⌋ + 2` voters
    intro p hp
    obtain ⟨v, rfl⟩ := hPmem p hp
    rw [List.length_replicate, hcount]
    exact hhi _ (h₁ v)
  · -- some group has `⌊n/k⌋` voters
    obtain ⟨c, hc, hcq⟩ := hmin
    obtain ⟨v, rfl⟩ := h₂ c hc
    refine ⟨_, List.mem_ofFn.mpr ⟨v, rfl⟩, ?_⟩
    rw [List.length_replicate, hcount]
    exact hcq
  · -- the misrepresentation
    have hsnd : Pl.map Prod.snd = List.ofFn fun v => !((V.get v).getD (w v) false) := by
      simp [hPl, List.map_ofFn, Function.comp_def]
    have hmr : (Pl.map Prod.snd).count true = misrepresentation (m, V, k, R) w := by
      rw [hsnd, List.count_ofFn, misrepresentation]
      congr 1
    rw [hmr]
    omega

/-! ### The check on raw bit strings -/

private theorem scan_firstStep (p : List Bool) :
    scan firstStep (fun _ => []) (some false) p = firstFrame p := rfl

/-- The representatives of the voters' pairs `P`, normalized, one frame each. -/
private def candFrames (P : List Bool) : List Bool :=
  frameMap natStep natFinish none (frameMap firstStep (fun _ => []) (some false) P)

/-- The last payload bit of every complete frame of `P`, and `false` for a frame with an empty
payload: on the voters' pairs, their misrepresentation bits. -/
private def missBits : List Bool → List Bool :=
  blocks [] (fun _ => []) (fun o => [o.getD false])

/-- The value of `c` is below that of `M`, read on `delimit M ++ c`. -/
private def belowRaw (M c : List Bool) : Bool := decide (decodeNat c < decodeNat M)

/-- The values of `a` and `c` are equal, read on `delimit a ++ c`. -/
private def eqRaw (a c : List Bool) : Bool := decide (decodeNat a = decodeNat c)

/-- The representative of the voter's pair `p` belongs to the committee `C`, read on
`delimit C ++ p`. -/
private def memRaw (C p : List Bool) : Bool := anyF eqRaw (firstFrame p) C

/-- The committee member `c` represents a voter of the pairs `P`, read on `delimit P ++ c`. -/
private def usedRaw (P c : List Bool) : Bool := anyF (fun c p => eqRaw (firstFrame p) c) c P

/-- The check on the fields `M`, `V`, `K`, `R` of a raw instance and `C`, `P`, `U`, `S` of a raw
certificate. -/
private def checkF (M V K R C P U S : List Bool) : Bool :=
  allF frameCountEq M V &&
    countCheck false (frameMap natStep natFinish none C) [true, true] &&
    allF belowRaw M C &&
    frameCountEq K C &&
    all2 voterOkRaw [] V P &&
    allF memRaw C P &&
    allF usedRaw P C &&
    countCheck true (candFrames P) (unframeBits U) &&
    countCheck false (candFrames P) (true :: true :: unframeBits U) &&
    !countCheck true (candFrames P) (true :: unframeBits U) &&
    Cslib.Complexity.Karp.SSVerify.ssCheck
      (delimit (normalizeNat R) ++ (marks (delimit [true]) P ++ delimit (normalizeNat S)))
      (missBits P ++ [true])

/-! ### The raw check reads the decoded instance -/

private theorem rows_eq {M V : List Bool} {m : ℕ} {rows : List (List Bool)}
    (hM : bitDecode (α := ℕ) M = some m) (hV : bitDecode V = some rows) :
    allF frameCountEq M V = rows.all fun row => decide (row.length = m) :=
  allF_decode hV fun b row hb => by rw [frameCountEq_decode hb, decodeNat_of_decode hM]

private theorem below_eq {M C : List Bool} {m : ℕ} {cs : List ℕ}
    (hM : bitDecode (α := ℕ) M = some m) (hC : bitDecode C = some cs) :
    allF belowRaw M C = cs.all fun c => decide (c < m) :=
  allF_decode hC fun b c hb => by
    simp only [belowRaw, decodeNat_of_decode hb, decodeNat_of_decode hM]

private theorem voterOkRaw_eq {row p : List Bool} {rv : List Bool} {pv : ℕ × Bool}
    (hrow : bitDecode (α := List Bool) row = some rv) (hp : bitDecode p = some pv) :
    voterOkRaw [] row p = voterOk rv pv := by
  obtain ⟨a, b⟩ := pv
  obtain ⟨ha, hb⟩ := decode_pair_fields hp
  have ea := decodeNat_of_decode ha
  rw [voterOkRaw, voterOk, frameLt_decode hrow, ea, bool_eq_of_decode hb]
  by_cases hlt : a < rv.length
  · have hj : decodeNat (firstFrame p) < rv.length := by rwa [ea]
    rw [bool_eq_of_decode (frameAt_decode hrow hj)]
    simp [hlt, ea]
  · simp [hlt]

private theorem mem_eq {C p : List Bool} {cs : List ℕ} {pv : ℕ × Bool}
    (hC : bitDecode C = some cs) (hp : bitDecode p = some pv) :
    memRaw C p = cs.any fun c => decide (pv.1 = c) := by
  obtain ⟨a, b⟩ := pv
  have ea := decodeNat_of_decode (decode_pair_fields hp).1
  exact anyF_decode hC fun y c hy => by simp only [eqRaw, ea, decodeNat_of_decode hy]

private theorem used_eq {P c : List Bool} {ps : List (ℕ × Bool)} {cv : ℕ}
    (hP : bitDecode P = some ps) (hc : bitDecode (α := ℕ) c = some cv) :
    usedRaw P c = ps.any fun p => decide (p.1 = cv) :=
  anyF_decode hP fun y pv hy => by
    obtain ⟨a, b⟩ := pv
    simp only [eqRaw, decodeNat_of_decode (decode_pair_fields hy).1, decodeNat_of_decode hc]

private theorem natFrames_eq {C : List Bool} {cs : List ℕ} (hC : bitDecode C = some cs) :
    frameMap natStep natFinish none C = ((cs.map encodeNat).map delimit).flatten := by
  obtain ⟨bs, rfl, hf⟩ := frames_of_decode hC
  have h₂ : List.Forall₂ (· = ·) (bs.map fun b => delimit (scan natStep natFinish none b))
      ((cs.map encodeNat).map delimit) := by
    rw [List.map_map]
    exact List.rel_map (fun b c (hb : bitDecode b = some c) => by
      simp [scan_nat, normalizeNat_eq_encode_decode, decodeNat_of_decode hb]) hf
  rw [List.forall₂_eq_eq_eq] at h₂
  rw [frameMap_frames]
  exact congrArg List.flatten h₂

private theorem candFrames_eq {P : List Bool} {ps : List (ℕ × Bool)}
    (hP : bitDecode P = some ps) :
    candFrames P = (((ps.map Prod.fst).map encodeNat).map delimit).flatten := by
  obtain ⟨bs, rfl, hf⟩ := frames_of_decode hP
  have h₁ : frameMap firstStep (fun _ => []) (some false) (bs.map delimit).flatten =
      ((bs.map firstFrame).map delimit).flatten := by
    rw [frameMap_frames]
    simp only [List.map_map, Function.comp_def, scan_firstStep]
  have hd : bitDecode (α := List ℕ) ((bs.map firstFrame).map delimit).flatten =
      some (ps.map Prod.fst) := by
    apply decode_of_frames
    rw [List.forall₂_map_left_iff, List.forall₂_map_right_iff]
    exact hf.imp fun b p hb => by
      obtain ⟨a, mb⟩ := p
      exact (decode_pair_fields hb).1
  rw [candFrames, h₁, natFrames_eq hd]

private theorem nodup_eq {C : List Bool} {cs : List ℕ} (hC : bitDecode C = some cs) :
    countCheck false (frameMap natStep natFinish none C) [true, true] = decide cs.Nodup := by
  have hinj : Function.Injective encodeNat := Function.LeftInverse.injective decode_encodeNat
  rw [natFrames_eq hC, countCheck_frames, Bool.eq_iff_iff, decide_eq_true_iff,
    ← List.nodup_map_iff hinj, List.nodup_iff_count_le_one]
  simp only [List.all_eq_true, beq_false, Bool.not_eq_true', decide_eq_false_iff_not,
    List.length_cons, List.length_nil, not_le]
  constructor
  · intro h a
    by_cases ha : a ∈ cs.map encodeNat
    · have := h a ha
      omega
    · rw [List.count_eq_zero_of_not_mem ha]
      omega
  · intro h a _
    have := h a
    omega

private theorem missBits_eq {P : List Bool} {ps : List (ℕ × Bool)}
    (hP : bitDecode P = some ps) : missBits P = ps.map Prod.snd := by
  obtain ⟨bs, rfl, hf⟩ := frames_of_decode hP
  clear hP
  unfold missBits
  induction hf with
  | nil => exact blocks_nil _ _ _
  | @cons b pv bs ps hb _ ih =>
    obtain ⟨a, mb⟩ := pv
    obtain ⟨q, r, rfl, -, hr⟩ := Cslib.Complexity.PolynomialEncoding.decoded_pair_parts hb
    obtain rfl := bool_eq_of_decode hr
    simp only [List.map_cons, List.flatten_cons]
    rw [blocks_frame, ih]
    have hn : (delimit q ++ [mb]).flatMap (fun _ => ([] : List Bool)) = [] := by simp
    simp [hn]

private theorem marks_eq {P : List Bool} {ps : List (ℕ × Bool)} (hP : bitDecode P = some ps) :
    marks (delimit [true]) P = (List.replicate ps.length (delimit [true])).flatten := by
  obtain ⟨bs, rfl, hf⟩ := frames_of_decode hP
  rw [marks_frames, hf.length_eq]

private theorem length_unframeBits {U : List Bool} {us : List Bool}
    (hU : bitDecode (α := List Bool) U = some us) : (unframeBits U).length = us.length := by
  obtain ⟨bs, rfl, hf⟩ := frames_of_decode hU
  clear hU
  unfold unframeBits
  induction hf with
  | nil => simp
  | @cons b u bs us hb _ ih =>
    obtain rfl := bool_eq_of_decode hb
    simp only [List.map_cons, List.flatten_cons, List.length_cons]
    rw [blocks_frame]
    simp [ih]

private theorem pick_ones (ms : List Bool) (s : ℕ) :
    (Cslib.Complexity.Karp.SSVerify.pick (List.replicate ms.length 1 ++ [s])
      (ms ++ [true])).sum = ms.count true + s := by
  induction ms with
  | nil => simp [Cslib.Complexity.Karp.SSVerify.pick]
  | cons b ms ih =>
    cases b
    · simpa [Cslib.Complexity.Karp.SSVerify.pick, List.replicate_succ] using ih
    · simp [Cslib.Complexity.Karp.SSVerify.pick, List.replicate_succ, ih]
      omega

private theorem ssCheck_eq (R S ms : List Bool) :
    Cslib.Complexity.Karp.SSVerify.ssCheck (delimit (normalizeNat R) ++
        ((List.replicate ms.length (delimit [true])).flatten ++ delimit (normalizeNat S)))
      (ms ++ [true]) = decide (ms.count true + decodeNat S = decodeNat R) := by
  have hones (n : ℕ) : (List.replicate n 1).flatMap (fun a => delimit (encodeNat a)) =
      (List.replicate n (delimit [true])).flatten := by
    induction n with
    | zero => rfl
    | succ n ih => simp only [List.replicate_succ, List.flatMap_cons, List.flatten_cons, ih]; rfl
  have he : delimit (normalizeNat R) ++
      ((List.replicate ms.length (delimit [true])).flatten ++ delimit (normalizeNat S)) =
      Cslib.Complexity.Karp.encodeSS (List.replicate ms.length 1 ++ [decodeNat S])
        (decodeNat R) := by
    simp only [Cslib.Complexity.Karp.encodeSS, normalizeNat_eq_encode_decode, List.flatMap_append,
      List.flatMap_cons, List.flatMap_nil, List.append_nil, hones]
  rw [he, Bool.eq_iff_iff, Cslib.Complexity.Karp.SSVerify.ssCheck_encode, pick_ones,
    decide_eq_true_iff]

private theorem checkF_eq {M V K R C P U S : List Bool} {m k r s : ℕ}
    {rows : List (List Bool)} {cs : List ℕ} {ps : List (ℕ × Bool)} {us : List Bool}
    (hM : bitDecode M = some m) (hV : bitDecode V = some rows) (hK : bitDecode K = some k)
    (hR : bitDecode R = some r) (hC : bitDecode C = some cs) (hP : bitDecode P = some ps)
    (hU : bitDecode U = some us) (hS : bitDecode S = some s) :
    checkF M V K R C P U S = check (m, rows, k, r) (cs, ps, us, s) := by
  have hinj : Function.Injective encodeNat := Function.LeftInverse.injective decode_encodeNat
  have hcount (dir : Bool) (u : List Bool) :
      countCheck dir (candFrames P) u = groupsAll ps u.length dir := by
    rw [candFrames_eq hP, countCheck_frames, groupsAll, List.all_map, List.all_map]
    congr 1
    funext p
    simp only [Function.comp_apply]
    rw [List.count_map_of_injective _ _ hinj]
  have hss := ssCheck_eq R S (ps.map Prod.snd)
  rw [List.length_map] at hss
  rw [checkF, check, rows_eq hM hV, nodup_eq hC, below_eq hM hC, frameCountEq_decode hC,
    decodeNat_of_decode hK,
    all2_decode hV hP fun x y a b hx hy => voterOkRaw_eq hx hy,
    allF_decode hP fun y p hy => mem_eq hC hy, allF_decode hC fun y c hy => used_eq hP hy,
    hcount, hcount, hcount, marks_eq hP, missBits_eq hP, hss, decodeNat_of_decode hR,
    decodeNat_of_decode hS]
  simp only [List.length_cons, length_unframeBits hU]

/-! ### The raw check is polynomial-time -/

private theorem polyCheckF {M V K R C P U S : List Bool → List Bool} (hM : IsPolyTime M)
    (hV : IsPolyTime V) (hK : IsPolyTime K) (hR : IsPolyTime R) (hC : IsPolyTime C)
    (hP : IsPolyTime P) (hU : IsPolyTime U) (hS : IsPolyTime S) :
    IsPolyTime fun s => checkF (M s) (V s) (K s) (R s) (C s) (P s) (U s) (S s) := by
  have hF := polyFirstFrame
  have hA := polyAfterFrame
  have h₁ : IsPolyTime fun s => allF frameCountEq (M s) (V s) :=
    polyAllF (polyFrameCountEq hF hA) hM hV
  have h₂ : IsPolyTime fun s =>
      countCheck false (frameMap natStep natFinish none (C s)) [true, true] :=
    (polyPair (hC.comp (polyFrameMap _ _ _)) (polyConst [true, true])).comp
      (isPolyTime_countCheck false)
  have h₂' : IsPolyTime fun s => allF belowRaw (M s) (C s) :=
    polyAllF (P := belowRaw) (polyNatLt hA hF) hM hC
  have h₃ : IsPolyTime fun s => frameCountEq (K s) (C s) := polyFrameCountEq hK hC
  have hRow := hA.comp hF
  have hPair := hA.comp hA
  have hVoter : IsPolyTime fun s => voterOkRaw (firstFrame s) (firstFrame (afterFrame s))
      (afterFrame (afterFrame s)) :=
    combine Bool.and (polyFrameLt (hPair.comp hF) hRow)
      (combine (fun a b => a == !b) (polyHead (polyFrameAt (hPair.comp hF) hRow))
        (polyHead (hPair.comp hA)))
  have h₄ : IsPolyTime fun s => all2 voterOkRaw [] (V s) (P s) :=
    polyAll2 hVoter (polyConst []) hV hP
  have hMem : IsPolyTime fun s => memRaw (firstFrame s) (afterFrame s) :=
    polyAnyF (P := eqRaw) (polyNatEq hF hA) (hA.comp hF) hF
  have h₅ : IsPolyTime fun s => allF memRaw (C s) (P s) := polyAllF hMem hC hP
  have hUsed : IsPolyTime fun s => usedRaw (firstFrame s) (afterFrame s) :=
    polyAnyF (P := fun c p => eqRaw (firstFrame p) c) (polyNatEq (hA.comp hF) hF) hA hF
  have h₆ : IsPolyTime fun s => allF usedRaw (P s) (C s) := polyAllF hUsed hP hC
  have hcand : IsPolyTime fun s => candFrames (P s) :=
    hP.comp ((polyFrameMap _ _ _).comp (polyFrameMap _ _ _))
  have hu : IsPolyTime unframeBits := polyBlocks _ _ _
  have hU' := hU.comp hu
  have hcount (dir : Bool) {u : List Bool → List Bool} (hu : IsPolyTime u) :
      IsPolyTime fun s => countCheck dir (candFrames (P s)) (u s) :=
    (polyPair hcand hu).comp (isPolyTime_countCheck dir)
  have h₇ := hcount true hU'
  have h₈ := hcount false (polyAppend (polyConst [true, true]) hU')
  have h₉ := polyNotB (hcount true (polyAppend (polyConst [true]) hU'))
  have hn := Cslib.Complexity.FramedCNF.NormalizeMachine.isPolyTime_normalizeNat
  have hinst : IsPolyTime fun s => delimit (normalizeNat (R s)) ++
      (marks (delimit [true]) (P s) ++ delimit (normalizeNat (S s))) :=
    polyPack (hR.comp hn) (polyAppend (hP.comp (polyBlocks _ _ _)) ((hS.comp hn).comp polyDelimit))
  have hmask : IsPolyTime fun s => missBits (P s) ++ [true] :=
    polyAppend (hP.comp (polyBlocks _ _ _)) (polyConst [true])
  have h₁₀ := (polyPair hinst hmask).comp Cslib.Complexity.Karp.isPolyTime_ssCheck
  exact combine Bool.and (combine Bool.and (combine Bool.and (combine Bool.and
    (combine Bool.and (combine Bool.and (combine Bool.and (combine Bool.and
      (combine Bool.and (combine Bool.and h₁ h₂) h₂') h₃) h₄) h₅) h₆) h₇) h₈) h₉) h₁₀

/-! ### The certificate is short -/

/-- **The certificate is short.** The certificate of a committee and an assignment for a
feasible instance is at most `16 (|x| + 1)²` bits long on an encoding `x`. -/
private theorem length_certificateOf_le {x : List Bool} {i : MonroeApprovalInstance}
    (hx : bitDecode x = some i) {C' : Finset (Fin i.1)} (hC' : C'.card = i.2.2.1)
    {w : Fin i.2.1.length → Fin i.1} (h₂ : ∀ c ∈ C', ∃ v, w v = c) :
    (bitEncode (certificateOf i C' w)).length ≤ 16 * (x.length + 1) ^ 2 := by
  classical
  obtain ⟨m, V, k, R⟩ := i
  obtain ⟨Mp, x₁, rfl, hMp, hx₁⟩ := Cslib.Complexity.PolynomialEncoding.decoded_pair_parts hx
  obtain ⟨Vp, x₂, rfl, hVp, hx₂⟩ := Cslib.Complexity.PolynomialEncoding.decoded_pair_parts hx₁
  obtain ⟨Kp, Rp, rfl, -, hRp⟩ := Cslib.Complexity.PolynomialEncoding.decoded_pair_parts hx₂
  have em := decodeNat_of_decode hMp
  have er := decodeNat_of_decode hRp
  dsimp only at hC' w h₂ ⊢
  have hn : V.length ≤ Vp.length := Cslib.Complexity.PolynomialEncoding.decoded_list_length_le hVp
  have hsm : m.size ≤ Mp.length + 1 := em ▸ size_decodeNat_le Mp
  have hsr : R.size ≤ Rp.length + 1 := er ▸ size_decodeNat_le Rp
  -- the committee has at most as many members as there are voters
  have hkn : k ≤ V.length := by
    rw [← hC']
    calc C'.card ≤ (Finset.univ.image w).card := by
          apply Finset.card_le_card
          intro c hc
          obtain ⟨v, rfl⟩ := h₂ c hc
          exact Finset.mem_image_of_mem w (Finset.mem_univ v)
      _ ≤ (Finset.univ : Finset (Fin V.length)).card := Finset.card_image_le
      _ = V.length := by simp
  have hC : (bitEncode ((C'.map Fin.valEmbedding).sort)).length ≤ V.length * (2 * m.size + 1) := by
    have h := Cslib.Complexity.PolynomialEncoding.list_nat_encode_length_le
      ((C'.map Fin.valEmbedding).sort) m.size (fun c hc => by
        obtain ⟨c', -, rfl⟩ := Finset.mem_map.mp ((Finset.mem_sort _).mp hc)
        exact Nat.size_le_size c'.2.le)
    rw [Finset.length_sort, Finset.card_map, hC'] at h
    exact h.trans (Nat.mul_le_mul_right _ hkn)
  have hP : (bitEncode (List.ofFn fun v : Fin V.length =>
      ((w v : ℕ), !((V.get v).getD (w v) false)))).length ≤ V.length * (4 * m.size + 5) := by
    have h := length_encode_pairs_le (List.ofFn fun v : Fin V.length =>
      ((w v : ℕ), !((V.get v).getD (w v) false))) m.size (fun p hp => by
        obtain ⟨v, rfl⟩ := List.mem_ofFn.mp hp
        exact Nat.size_le_size (w v).2.le)
    simpa using h
  have hU : (bitEncode (List.replicate (V.length / k) true)).length ≤ 3 * V.length := by
    rw [length_bitEncode_bits, List.length_replicate]
    exact Nat.mul_le_mul_left _ (Nat.div_le_self _ _)
  have hS : (bitEncode (R - misrepresentation (m, V, k, R) w)).length ≤ Rp.length + 1 := by
    rw [BinaryNatEncoding.length_bitEncode]
    exact (Nat.size_le_size (Nat.sub_le _ _)).trans hsr
  change (delimit (bitEncode ((C'.map Fin.valEmbedding).sort)) ++
    (delimit (bitEncode (List.ofFn fun v : Fin V.length =>
      ((w v : ℕ), !((V.get v).getD (w v) false)))) ++
    (delimit (bitEncode (List.replicate (V.length / k) true)) ++
      bitEncode (R - misrepresentation (m, V, k, R) w)))).length ≤ _
  simp only [List.length_append, length_delimit]
  set X := 2 * Mp.length + 1 + (2 * Vp.length + 1 + (2 * Kp.length + 1 + Rp.length)) with hX
  have hnX : V.length ≤ X := by omega
  have hmX : m.size ≤ X := by omega
  have hRX : Rp.length + 1 ≤ X := by omega
  have h₁ := hC.trans (Nat.mul_le_mul hnX (by omega : 2 * m.size + 1 ≤ 2 * X + 1))
  have h₂ := hP.trans (Nat.mul_le_mul hnX (by omega : 4 * m.size + 5 ≤ 4 * X + 5))
  have h₃ : 3 * V.length ≤ 3 * X := by omega
  have key : 2 * (X * (2 * X + 1)) + 1 + (2 * (X * (4 * X + 5)) + 1 + (2 * (3 * X) + 1 +
      (X + 1))) ≤ 16 * (X + 1) ^ 2 := by nlinarith
  omega

/-! ### The verifier, copied or adapted from other modules -/

-- Adapted from the private `checkRaw` of `ConjunctiveBooleanQueryMemNP`.
/-- The check on a raw instance `x` and a raw certificate `w`. -/
private def checkRaw (x w : List Bool) : Bool :=
  checkF (firstFrame x) (firstFrame (afterFrame x)) (firstFrame (afterFrame (afterFrame x)))
    (afterFrame (afterFrame (afterFrame x))) (firstFrame w) (firstFrame (afterFrame w))
    (firstFrame (afterFrame (afterFrame w))) (afterFrame (afterFrame (afterFrame w)))

-- This module's own lemma, not a copy, placed here because `verify_of_decode` uses it.
/-- On a decoded instance and certificate, the raw check is the check. -/
private theorem checkRaw_eq {x w : List Bool} {i : MonroeApprovalInstance} {T : Certificate}
    (hx : bitDecode x = some i) (hw : bitDecode w = some T) : checkRaw x w = check i T := by
  obtain ⟨m, rows, k, r⟩ := i
  obtain ⟨cs, ps, us, s⟩ := T
  obtain ⟨hM, hx₁⟩ := decode_pair_fields hx
  obtain ⟨hV, hx₂⟩ := decode_pair_fields hx₁
  obtain ⟨hK, hR⟩ := decode_pair_fields hx₂
  obtain ⟨hC, hw₁⟩ := decode_pair_fields hw
  obtain ⟨hP, hw₂⟩ := decode_pair_fields hw₁
  obtain ⟨hU, hS⟩ := decode_pair_fields hw₂
  exact checkF_eq hM hV hK hR hC hP hU hS

-- Adapted from the private `verify` of `ConjunctiveBooleanQueryMemNP`.
/-- **The verifier.** The instance and the certificate decode, and the check passes. -/
private def verify (q : List Bool × List Bool) : Bool :=
  (bitDecode (α := MonroeApprovalInstance) q.1).isSome &&
    (bitDecode (α := Certificate) q.2).isSome && checkRaw q.1 q.2

-- Adapted from the private `verify_of_decode` of `ConjunctiveBooleanQueryMemNP`.
private theorem verify_of_decode {x w : List Bool} {i : MonroeApprovalInstance}
    {T : Certificate} (hx : bitDecode x = some i) (hw : bitDecode w = some T) :
    verify (x, w) = check i T := by
  simp [verify, hx, hw, checkRaw_eq hx hw]

-- Adapted from the private `verify_of_decode_none_left` of `ConjunctiveBooleanQueryMemNP`.
private theorem verify_of_decode_none_left {x : List Bool}
    (hx : bitDecode (α := MonroeApprovalInstance) x = none) (w : List Bool) :
    verify (x, w) = false := by
  simp [verify, hx]

-- Adapted from the private `verify_of_decode_none_right` of `ConjunctiveBooleanQueryMemNP`.
private theorem verify_of_decode_none_right {w : List Bool}
    (hw : bitDecode (α := Certificate) w = none) (x : List Bool) : verify (x, w) = false := by
  simp [verify, hw]

-- Adapted from the private `polyCheckRaw` of `ConjunctiveBooleanQueryMemNP`.
private theorem polyCheckRaw {X W : List Bool → List Bool} (hX : IsPolyTime X)
    (hW : IsPolyTime W) : IsPolyTime fun s => checkRaw (X s) (W s) := by
  have hF := polyFirstFrame
  have hA := polyAfterFrame
  exact polyCheckF (hX.comp hF) ((hX.comp hA).comp hF) (((hX.comp hA).comp hA).comp hF)
    (((hX.comp hA).comp hA).comp hA) (hW.comp hF) ((hW.comp hA).comp hF)
    (((hW.comp hA).comp hA).comp hF) (((hW.comp hA).comp hA).comp hA)

-- Adapted from the private `polyVerify` of `ConjunctiveBooleanQueryMemNP`.
private theorem polyVerify : IsPolyTime verify := by
  have hu : IsPolyTime unframeBits := polyBlocks _ _ _
  have hX := polyFirstFrame.comp hu
  have hW := polyAfterFrame.comp hu
  have hinst : PolyDecodable MonroeApprovalInstance :=
    polyDecodable_prod polyDecodable_nat (polyDecodable_prod
      (polyDecodable_list (polyDecodable_list polyDecodable_bool))
      (polyDecodable_prod polyDecodable_nat polyDecodable_nat))
  have hcert : PolyDecodable Certificate :=
    polyDecodable_prod (polyDecodable_list polyDecodable_nat) (polyDecodable_prod
      (polyDecodable_list (polyDecodable_prod polyDecodable_nat polyDecodable_bool))
      (polyDecodable_prod (polyDecodable_list polyDecodable_bool) polyDecodable_nat))
  have h := combine Bool.and (combine Bool.and (hinst _ hX) (hcert _ hW)) (polyCheckRaw hX hW)
  refine polyFromRaw h fun q => ?_
  obtain ⟨x, w⟩ := q
  have he : bitEncode (x, w) = delimit (bitEncode x) ++ bitEncode w := rfl
  simp only [he, Function.comp_apply, firstFrame_delimit, afterFrame_delimit,
    unframeBits_encode, verify]

/-- **MONROE MULTIWINNER (approval misrepresentation) belongs to NP.** A yes-instance has a
polynomially bounded certificate checkable in polynomial time. -/
public theorem monroeApproval_mem_NP :
    monroeApprovalDec ∈ Cslib.Complexity.NP := by
  classical
  refine ⟨Polynomial.C 16 * (Polynomial.X + 1) ^ 2, verify, polyVerify, fun x => ?_⟩
  cases hx : bitDecode (α := MonroeApprovalInstance) x with
  | none =>
    simp [monroeApprovalDec, hx, verify_of_decode_none_left hx]
  | some i =>
    simp only [monroeApprovalDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨hwf, C', hC', w, h₁, h₂, h₃, h₄⟩
      refine ⟨bitEncode (certificateOf i C' w), ?_, ?_⟩
      · simpa using length_certificateOf_le hx hC' h₂
      · rw [verify_of_decode hx (bitDecode_bitEncode _)]
        exact check_complete hwf hC' h₁ h₂ h₃ h₄
    · rintro ⟨w, -, hv⟩
      cases hw : bitDecode (α := Certificate) w with
      | none => simp [verify_of_decode_none_right hw] at hv
      | some T =>
        rw [verify_of_decode hx hw] at hv
        exact check_sound hv

end MetaMathlibExt.Complexity.NPComplete.MonroeApproval
