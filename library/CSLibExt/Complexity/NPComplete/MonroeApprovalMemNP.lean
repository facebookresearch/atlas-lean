/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.MonroeApprovalDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.NPComplete.BanksWinnerMemNP
import CSLibExt.Complexity.NPComplete.DecodedInputTests
import CSLibExt.Complexity.NPComplete.DirectedTwoCommodityIntegralFlowMemNP
import CSLibExt.Complexity.NPComplete.MinimumEquivalentDigraphMemNP
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.Decoded
import CSLibExt.Computability.Complexity.PolyTimeKit.Bounds
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Sort

/-!
# MONROE MULTIWINNER (approval misrepresentation) belongs to NP

* `monroeApproval_mem_NP`: MONROE MULTIWINNER (approval misrepresentation) belongs to NP.
  As in `CSLibExt.Complexity.NPComplete.TreewidthLocallyConnectedMemNP`, the outer verifier
  comes from `DecodedInputTests.mem_NP_of_checks`.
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
* `checkPoly`: the decoded checks compare the approval vectors and voter pairs in lockstep.
  Summing unit weights over selected pairs counts both the voters assigned to a given candidate
  and the misrepresented voters.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.MonroeApproval

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory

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

/-! ### Polynomial-time checks on decoded inputs -/

open DecodedInputTests
open Cslib.Complexity.PolynomialEncoding FrameLoop
open Cslib.Complexity.PolyTimeKit (length_bitEncode_list_le length_bitEncode_prod
  length_bitEncode_bool)
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst)
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)

-- Count matches in either field of the voters' pairs by giving each match weight one.
private theorem readCount {α β : Type} [enc : BitstringEncoding α] [eq : DecidableEq β]
    {ps : α → List (ℕ × Bool)} (hp : Reads ps) (field : ℕ × Bool → β) (v : α → β)
    (matchTest : Checks (fun z : α × ℕ × Bool => field z.2 = v z.1)) :
    Reads (fun x => ((ps x).map field).count (v x)) := by
  have ht := DirectedTwoCommodityIntegralFlow.Reads.totalOf
    (P := fun x p => field p = v x) (W := fun _ => 1) hp matchTest
    (polyConst (bitEncode (1 : ℕ))) (fun b => by change 1 ≤ b.length + 1; omega)
    (fun _ => bitDecode_bitEncode _)
  have he (l : List (ℕ × Bool)) (a : β) :
      DirectedTwoCommodityIntegralFlow.total l (fun p => field p = a) (fun _ => 1) =
        (l.map field).count a := by
    simpa [DirectedTwoCommodityIntegralFlow.total, Function.comp_def] using
      List.sum_map_eq_nsmul_single (l := l.map field) a (fun b => if b = a then 1 else (0 : ℕ))
        (fun _ h _ => ite_eq_right h)
  simp only [he] at ht
  exact ht

private theorem checkVoter :
    Checks (fun z : List Bool × ℕ × Bool => voterOk z.1 z.2 = true) := by
  have h : Decoded.Readable (fun z : List Bool × ℕ × Bool => z) := Decoded.Readable.input
  simp only [voterOk, Bool.and_eq_true, decide_eq_true_eq]
  apply Checks.and (Decoded.Test.lt h.snd.fst h.fst.len)
  obtain ⟨_, hA, eA⟩ := h.fst.get h.snd.fst false
  obtain ⟨_, hB, eB⟩ := h.snd.snd
  refine ⟨_, combine (fun a b => a == !b) (polyHead hA) (polyHead hB), ?_⟩
  intro s x hx
  simp only [bool_eq_of_decode (eA s x hx), bool_eq_of_decode (eB s x hx), List.headD_cons]

private theorem checkPoly :
    Checks (fun z : MonroeApprovalInstance × Certificate => check z.1 z.2 = true) := by
  have h : Reads (fun z : MonroeApprovalInstance × Certificate => z) := Reads.self
  have hm := h.fst.fst
  have hv := h.fst.snd.fst
  have hc := h.snd.fst
  have hp := h.snd.snd.fst
  have hq := Decoded.Readable.len h.snd.snd.snd.fst
  have hgroup := readCount (hp.lift (γ := ℕ × Bool)) Prod.fst (fun x => x.2.1)
    (Checks.eq Reads.self.snd.fst Reads.self.fst.snd.fst)
  have hmiss := readCount hp Prod.snd (fun _ => true) (by
    have hbit : Reads (fun z : (MonroeApprovalInstance × Certificate) × ℕ × Bool => z.2.2) :=
      Reads.self.snd.snd
    obtain ⟨_, hB, eB⟩ := hbit
    refine ⟨_, polyHead hB, ?_⟩
    intro s x hx
    simp only [bool_eq_of_decode (eB hx), List.headD_cons])
  conv => arg 1; ext z; rw [check_iff]
  apply Checks.and
  · apply Checks.all hv
    exact Checks.lengthEq Reads.self.snd hm.lift
  apply Checks.and
  · obtain ⟨_, hC, eC⟩ := hc
    exact ⟨_, BanksWinner.polyNodupRaw true hC, fun hx => by
      rw [BanksWinner.nodupRaw_nat (eC hx), decide_eq_true_eq]⟩
  apply Checks.and
  · apply Checks.all hc
    exact Checks.lt Reads.self.snd hm.lift
  apply Checks.and (Checks.lengthEq hc h.fst.snd.snd.fst)
  apply Checks.and
  · have pairs := DirectedTwoCommodityIntegralFlow.Reads.both
      (p := fun row p => voterOk row p = true) hv hp checkVoter
    simpa only [List.forall₂_iff_zip, Prod.forall] using! pairs
  apply Checks.and
  · apply Checks.all hp
    apply Checks.any hc.lift
    exact Checks.eq Reads.self.fst.snd.fst Reads.self.snd
  apply Checks.and
  · apply Checks.all hc
    apply Checks.any hp.lift
    exact Checks.eq Reads.self.snd.fst Reads.self.fst.snd
  apply Checks.and
  · apply Checks.all hp
    exact Decoded.Test.le hq.lift hgroup
  apply Checks.and
  · apply Checks.all hp
    exact Checks.lt hgroup (hq.lift.add (Decoded.Readable.const 2))
  apply Checks.and
  · apply Checks.any hp
    exact Checks.lt hgroup (hq.lift.add (Decoded.Readable.const 1))
  · exact Checks.eq (Decoded.Readable.add hmiss h.snd.snd.snd.snd) h.fst.snd.snd.snd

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
  have em := Option.some.inj hMp
  have er := Option.some.inj hRp
  dsimp only at hC' w h₂ ⊢
  have hn : V.length ≤ Vp.length := Cslib.Complexity.PolynomialEncoding.decoded_list_length_le hVp
  have hsm : m.size ≤ Mp.length + 1 := em ▸ MinimumEquivalentDigraph.size_decodeNat_le Mp
  have hsr : R.size ≤ Rp.length + 1 := er ▸ MinimumEquivalentDigraph.size_decodeNat_le Rp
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
    refine (length_bitEncode_list_le (m := 2 * m.size + 2) ?_).trans ?_
    · intro p hp
      obtain ⟨v, rfl⟩ := List.mem_ofFn.mp hp
      simp only [length_bitEncode_prod, BinaryNatEncoding.length_bitEncode, length_bitEncode_bool]
      have := Nat.size_le_size (w v).2.le
      omega
    · rw [List.length_ofFn, show 2 * (2 * m.size + 2) + 1 = 4 * m.size + 5 by omega]
  have hU : (bitEncode (List.replicate (V.length / k) true)).length ≤ 3 * V.length := by
    rw [length_bitEncode_bits, List.length_replicate]
    exact Nat.mul_le_mul_left _ (Nat.div_le_self _ _)
  have hS : (bitEncode (R - misrepresentation (m, V, k, R) w)).length ≤ Rp.length + 1 := by
    rw [BinaryNatEncoding.length_bitEncode]
    exact (Nat.size_le_size (Nat.sub_le _ _)).trans hsr
  simp only [certificateOf, length_bitEncode_prod, List.length_append, length_delimit]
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

/-- **MONROE MULTIWINNER (approval misrepresentation) belongs to NP.** A yes-instance has a
polynomially bounded certificate checkable in polynomial time. -/
public theorem monroeApproval_mem_NP :
    monroeApprovalDec ∈ Cslib.Complexity.NP := by
  classical
  have hn := polyDecodable_nat
  have hbits := polyDecodable_list polyDecodable_bool
  have hi : PolyDecodable MonroeApprovalInstance := polyDecodable_prod hn
    (polyDecodable_prod (polyDecodable_list hbits) (polyDecodable_prod hn hn))
  have hc : PolyDecodable Certificate := polyDecodable_prod (polyDecodable_list hn)
    (polyDecodable_prod (polyDecodable_list (polyDecodable_prod hn polyDecodable_bool))
      (polyDecodable_prod hbits hn))
  refine mem_NP_of_checks (good := fun i => WellFormed i ∧ MonroeApprovalFeasible i)
    (check := fun i c => check i c = true) hi hc (Polynomial.C 16 * (Polynomial.X + 1) ^ 2)
    (fun x => ?_) checkPoly (fun _ _ => check_sound) (fun x i hx hg => ?_)
  · cases hx : bitDecode (α := MonroeApprovalInstance) x <;> simp [monroeApprovalDec, hx]
  · obtain ⟨hwf, C', hC', w, h₁, h₂, h₃, h₄⟩ := hg
    exact ⟨certificateOf i C' w, check_complete hwf hC' h₁ h₂ h₃ h₄,
      by simpa using length_certificateOf_le hx hC' h₂⟩

end MetaMathlibExt.Complexity.NPComplete.MonroeApproval
