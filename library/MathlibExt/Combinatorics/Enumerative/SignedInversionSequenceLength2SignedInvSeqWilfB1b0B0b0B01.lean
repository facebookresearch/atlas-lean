/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Enumerative.SignedInversionSequenceLength2
import Mathlib.Data.Finset.Max

/-!
# Wilf-equivalence of the three-pattern sets in Lemma 6

The two pattern sets $\{\bar{1}\bar{0}, \bar{0}\bar{0}, \bar{0}1\}$ and
$\{\bar{1}\bar{0}, \bar{0}0, \bar{0}1\}$ have equally many avoiders at every length. Scanning a
word from left to right, an unbarred entry repeating the minimum barred magnitude seen so far
is exchanged with a barred entry of the maximum barred magnitude seen so far; this yields
mutually inverse bijections `phi` and `psi` between the avoiders of the two sets, hence the
Wilf-equivalence `signedInvSeq_wilf_b1b0_b0b0_b01`.

Statements from Toufik Mansour and Amir Safadi, *Signed Inversion Sequences Avoiding a Set of
Length-2 Signed Patterns*, INTEGERS 26 (2026), Article A74.
-/

namespace MetaMathlibExt

namespace signedInvSeq_wilf_b1b0_b0b0_b01

-- The two three-pattern sets: `patterns true` is the left-hand set, `patterns false` the right.
private abbrev patterns (b : Bool) : Finset SignedPattern2 :=
  {⟨.gt, true, true⟩, ⟨.eq, true, b⟩, ⟨.lt, true, false⟩}

-- Each forbidden pattern as an implication on the two entries of a pair.
private def PairOK (b : Bool) (x y : ℕ × Bool) : Prop :=
  (x.2 = true → y.2 = true → x.1 ≤ y.1) ∧
  (x.2 = true → y.2 = b → x.1 ≠ y.1) ∧
  (x.2 = true → y.2 = false → ¬ x.1 < y.1)

private theorem pairOK_iff (b : Bool) (x y : ℕ × Bool) :
    ⟨compare x.1 y.1, x.2, y.2⟩ ∉ patterns b ↔ PairOK b x y := by
  cases b <;> cases hx : x.2 <;> cases hy : y.2 <;>
    simp [patterns, PairOK, hx, hy, SignedPattern2.mk.injEq, compare_lt_iff_lt,
      compare_gt_iff_gt]

-- All pairs ending at position `k` avoid the patterns.
private def Valid (b : Bool) {n : ℕ} (e : Fin n → ℕ × Bool) (k : Fin n) : Prop :=
  ∀ j, j < k → PairOK b (e j) (e k)

private theorem avoids_iff_valid {n : ℕ} {e : Fin n → ℕ × Bool} {b : Bool} :
    (∀ p ∈ patterns b, ¬ SignedInvSeqContains e p) ↔ ∀ k, Valid b e k := by
  constructor
  · intro h k j hjk
    rw [← pairOK_iff]
    intro hm
    exact h _ hm ⟨j, k, hjk, rfl, rfl, rfl⟩
  · intro h p hm hc
    obtain ⟨i, j, hij, ho, hs, ht⟩ := hc
    have hpair := h j i hij
    rw [← pairOK_iff] at hpair
    exact hpair (by simpa only [ho, hs, ht] using hm)

-- Magnitudes barred strictly before position `k`.
private def barredVals {n : ℕ} (e : Fin n → ℕ × Bool) (k : Fin n) : Finset ℕ :=
  (Finset.univ.filter (fun j => j < k ∧ (e j).2 = true)).image (fun j => (e j).1)

private theorem mem_barredVals {n : ℕ} (e : Fin n → ℕ × Bool) (k : Fin n) (v : ℕ) :
    v ∈ barredVals e k ↔ ∃ j < k, (e j).2 = true ∧ (e j).1 = v := by
  simp only [barredVals, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨a, ⟨hak, hb⟩, hv⟩
    exact ⟨a, hak, hb, hv⟩
  · rintro ⟨a, hak, hb, hv⟩
    exact ⟨a, ⟨hak, hb⟩, hv⟩

private theorem subset_prefix {n : ℕ} (e : Fin n → ℕ × Bool) {j k : Fin n} (hjk : j < k) :
    barredVals e j ⊆ barredVals e k := by
  intro v hv
  obtain ⟨i, hij, hib, hiv⟩ := (mem_barredVals e j v).mp hv
  exact (mem_barredVals e k v).mpr ⟨i, hij.trans hjk, hib, hiv⟩

private theorem nonemptyOfMinNeTop {s : Finset ℕ} (h : s.min ≠ ⊤) : s.Nonempty := by
  rw [Finset.nonempty_iff_ne_empty]
  intro he
  exact h (by rw [he, Finset.min_empty])

private theorem min_ne_top_of_nonempty {n : ℕ} (e : Fin n → ℕ × Bool) (k : Fin n)
    (hne : (barredVals e k).Nonempty) : (barredVals e k).min ≠ ⊤ :=
  fun hcon => Finset.nonempty_iff_ne_empty.mp hne (Finset.min_eq_top.mp hcon)

-- Send an unbarred minimum of earlier barred magnitudes to the barred maximum.
private def phi {n : ℕ} (e : Fin n → ℕ × Bool) (k : Fin n) : ℕ × Bool :=
  if h : (barredVals e k).min = ⊤ then (e k)
  else if (e k) = ((barredVals e k).min' (nonemptyOfMinNeTop h), false) then
    ((barredVals e k).max' (nonemptyOfMinNeTop h), true)
  else (e k)

-- Send a barred maximum of earlier barred magnitudes to the unbarred minimum.
private def psi {n : ℕ} (e : Fin n → ℕ × Bool) (k : Fin n) : ℕ × Bool :=
  if h : (barredVals e k).min = ⊤ then (e k)
  else if (e k) = ((barredVals e k).max' (nonemptyOfMinNeTop h), true) then
    ((barredVals e k).min' (nonemptyOfMinNeTop h), false)
  else (e k)

private theorem phi_of_mintop {n : ℕ} (e : Fin n → ℕ × Bool) (k : Fin n)
    (h : (barredVals e k).min = ⊤) : phi e k = (e k) := by
  simp only [phi, dite_eq_left h]

private theorem psi_of_mintop {n : ℕ} (e : Fin n → ℕ × Bool) (k : Fin n)
    (h : (barredVals e k).min = ⊤) : psi e k = (e k) := by
  simp only [psi, dite_eq_left h]

private theorem phi_of_trigger {n : ℕ} (e : Fin n → ℕ × Bool) (k : Fin n)
    (hne : (barredVals e k).Nonempty)
    (h : (e k) = ((barredVals e k).min' hne, false)) :
    phi e k = ((barredVals e k).max' hne, true) := by
  simp only [phi, dite_eq_right (min_ne_top_of_nonempty e k hne)]
  split
  · rfl
  · rename_i hcon
    exact absurd h hcon

private theorem psi_of_trigger {n : ℕ} (e : Fin n → ℕ × Bool) (k : Fin n)
    (hne : (barredVals e k).Nonempty)
    (h : (e k) = ((barredVals e k).max' hne, true)) :
    psi e k = ((barredVals e k).min' hne, false) := by
  simp only [psi, dite_eq_right (min_ne_top_of_nonempty e k hne)]
  split
  · rfl
  · rename_i hcon
    exact absurd h hcon

private theorem phi_self_of_ne {n : ℕ} (e : Fin n → ℕ × Bool) (k : Fin n)
    (hne : (barredVals e k).Nonempty)
    (h : (e k) ≠ ((barredVals e k).min' hne, false)) : phi e k = (e k) := by
  simp only [phi, dite_eq_right (min_ne_top_of_nonempty e k hne)]
  split
  · rename_i hcon
    exact absurd hcon h
  · rfl

private theorem psi_self_of_ne {n : ℕ} (e : Fin n → ℕ × Bool) (k : Fin n)
    (hne : (barredVals e k).Nonempty)
    (h : (e k) ≠ ((barredVals e k).max' hne, true)) : psi e k = (e k) := by
  simp only [psi, dite_eq_right (min_ne_top_of_nonempty e k hne)]
  split
  · rename_i hcon
    exact absurd hcon h
  · rfl

private theorem phi_of_barred {n : ℕ} (e : Fin n → ℕ × Bool) (k : Fin n)
    (hb : (e k).2 = true) : phi e k = (e k) := by
  by_cases htop : (barredVals e k).min = ⊤
  · exact phi_of_mintop e k htop
  · have hne := nonemptyOfMinNeTop htop
    apply phi_self_of_ne e k hne
    intro hcon
    have h2 := congrArg Prod.snd hcon
    simp [hb] at h2

private theorem psi_of_unbarred {n : ℕ} (e : Fin n → ℕ × Bool) (k : Fin n)
    (hb : (e k).2 = false) : psi e k = (e k) := by
  by_cases htop : (barredVals e k).min = ⊤
  · exact psi_of_mintop e k htop
  · have hne := nonemptyOfMinNeTop htop
    apply psi_self_of_ne e k hne
    intro hcon
    have h2 := congrArg Prod.snd hcon
    simp [hb] at h2

private theorem valid_true_iff {n : ℕ} {e : Fin n → ℕ × Bool} {k : Fin n} :
    Valid true e k ↔
      ((e k).2 = true → ∀ v ∈ barredVals e k, v < (e k).1) ∧
      ((e k).2 = false → ∀ v ∈ barredVals e k, (e k).1 ≤ v) := by
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · intro hkT v hv
      obtain ⟨j, hjk, hjb, hjv⟩ := (mem_barredVals e k v).mp hv
      have hpair := h j hjk
      simp only [PairOK] at hpair
      obtain ⟨h1, h2, -⟩ := hpair
      have hle := h1 hjb hkT
      have hne := h2 hjb hkT
      rw [← hjv]
      exact lt_of_le_of_ne hle hne
    · intro hkF v hv
      obtain ⟨j, hjk, hjb, hjv⟩ := (mem_barredVals e k v).mp hv
      have hpair := h j hjk
      simp only [PairOK] at hpair
      obtain ⟨-, -, h3⟩ := hpair
      have hnge := h3 hjb hkF
      rw [← hjv]
      exact not_lt.mp hnge
  · intro h j hjk
    obtain ⟨hT, hF⟩ := h
    simp only [PairOK]
    refine ⟨?_, ?_, ?_⟩
    · intro hjb hkT
      exact (hT hkT _ ((mem_barredVals e k _).mpr ⟨j, hjk, hjb, rfl⟩)).le
    · intro hjb hkT
      exact (hT hkT _ ((mem_barredVals e k _).mpr ⟨j, hjk, hjb, rfl⟩)).ne
    · intro hjb hkF
      exact not_lt.mpr (hF hkF _ ((mem_barredVals e k _).mpr ⟨j, hjk, hjb, rfl⟩))

private theorem valid_false_iff {n : ℕ} {e : Fin n → ℕ × Bool} {k : Fin n} :
    Valid false e k ↔
      ((e k).2 = true → ∀ v ∈ barredVals e k, v ≤ (e k).1) ∧
      ((e k).2 = false → ∀ v ∈ barredVals e k, (e k).1 < v) := by
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · intro hkT v hv
      obtain ⟨j, hjk, hjb, hjv⟩ := (mem_barredVals e k v).mp hv
      have hpair := h j hjk
      simp only [PairOK] at hpair
      obtain ⟨h1, -, -⟩ := hpair
      have hle := h1 hjb hkT
      rw [← hjv]
      exact hle
    · intro hkF v hv
      obtain ⟨j, hjk, hjb, hjv⟩ := (mem_barredVals e k v).mp hv
      have hpair := h j hjk
      simp only [PairOK] at hpair
      obtain ⟨-, h2, h3⟩ := hpair
      have hne := h2 hjb hkF
      have hnge := h3 hjb hkF
      rw [← hjv]
      exact lt_of_le_of_ne (not_lt.mp hnge) (Ne.symm hne)
  · intro h j hjk
    obtain ⟨hT, hF⟩ := h
    simp only [PairOK]
    refine ⟨?_, ?_, ?_⟩
    · intro hjb hkT
      exact hT hkT _ ((mem_barredVals e k _).mpr ⟨j, hjk, hjb, rfl⟩)
    · intro hjb hkF
      exact ne_of_gt (hF hkF _ ((mem_barredVals e k _).mpr ⟨j, hjk, hjb, rfl⟩))
    · intro hjb hkF
      exact not_lt.mpr (hF hkF _ ((mem_barredVals e k _).mpr ⟨j, hjk, hjb, rfl⟩)).le

-- The only bars added by `phi` repeat a maximum already barred in a shorter prefix.
private theorem barredVals_phi {n : ℕ} (e : Fin n → ℕ × Bool) (k : Fin n) :
    barredVals (phi e) k = barredVals e k := by
  apply Finset.Subset.antisymm
  · intro v hv
    obtain ⟨j, hjk, hjb, hjv⟩ := (mem_barredVals (phi e) k v).mp hv
    have keep (h : phi e j = e j) : v ∈ barredVals e k := by
      rw [h] at hjb hjv
      exact (mem_barredVals e k v).mpr ⟨j, hjk, hjb, hjv⟩
    by_cases htop : (barredVals e j).min = ⊤
    · exact keep (phi_of_mintop e j htop)
    have hne := nonemptyOfMinNeTop htop
    by_cases htrig : e j = ((barredVals e j).min' hne, false)
    · rw [← hjv, phi_of_trigger e j hne htrig]
      exact subset_prefix e hjk (Finset.max'_mem _ hne)
    exact keep (phi_self_of_ne e j hne htrig)
  · intro v hv
    obtain ⟨j, hjk, hjb, hjv⟩ := (mem_barredVals e k v).mp hv
    refine (mem_barredVals (phi e) k v).mpr ⟨j, hjk, ?_⟩
    rw [phi_of_barred e j hjb]
    exact ⟨hjb, hjv⟩

private theorem subset_barredVals_psi {n : ℕ} (e : Fin n → ℕ × Bool) (k : Fin n) :
    barredVals (psi e) k ⊆ barredVals e k := by
  intro v hv
  obtain ⟨j, hjk, hjb, hjv⟩ := (mem_barredVals (psi e) k v).mp hv
  have hj : (e j).2 = true := by
    cases hj2 : (e j).2
    · have hpsi := psi_of_unbarred e j hj2
      rw [hpsi, hj2] at hjb
      exact absurd hjb Bool.false_ne_true
    · rfl
  have hpsi : psi e j = (e j) := by
    by_cases htop : (barredVals e j).min = ⊤
    · exact psi_of_mintop e j htop
    · have hnej := nonemptyOfMinNeTop htop
      by_cases htrig : (e j) = ((barredVals e j).max' hnej, true)
      · have hpsitrig := psi_of_trigger e j hnej htrig
        simp only [hpsitrig] at hjb
        exact absurd hjb Bool.false_ne_true
      · exact psi_self_of_ne e j hnej htrig
  have hjv' : (e j).1 = v := by rw [← hpsi]; exact hjv
  exact (mem_barredVals e k v).mpr ⟨j, hjk, hj, hjv'⟩

private theorem barredVals_psi_mem {n : ℕ} (e : Fin n → ℕ × Bool) (k : Fin n) (v : ℕ)
    (hv : v ∈ barredVals e k) : v ∈ barredVals (psi e) k := by
  set S : Finset (Fin n) :=
    Finset.univ.filter (fun j => j < k ∧ (e j).2 = true ∧ (e j).1 = v) with hS
  have hneS : S.Nonempty := by
    obtain ⟨j, hjk, hjb, hjv⟩ := (mem_barredVals e k v).mp hv
    refine ⟨j, ?_⟩
    simp only [hS, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨hjk, hjb, hjv⟩
  set j₀ := S.min' hneS
  have hj₀mem : j₀ ∈ S := Finset.min'_mem _ _
  simp only [hS, Finset.mem_filter, Finset.mem_univ, true_and] at hj₀mem
  obtain ⟨hj₀k, hj₀b, hj₀v⟩ := hj₀mem
  have hkeep : psi e j₀ = (e j₀) := by
    by_cases htop : (barredVals e j₀).min = ⊤
    · exact psi_of_mintop e j₀ htop
    · have hnej₀ := nonemptyOfMinNeTop htop
      apply psi_self_of_ne e j₀ hnej₀
      intro hcon
      have hval : v = (barredVals e j₀).max' hnej₀ :=
        hj₀v.symm.trans (congrArg Prod.fst hcon)
      have hmaxmem := Finset.max'_mem (barredVals e j₀) hnej₀
      obtain ⟨j, hjj₀, hjb, hjv⟩ := (mem_barredVals e j₀ _).mp hmaxmem
      have hjS : j ∈ S := by
        simp only [hS, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨hjj₀.trans hj₀k, hjb, hjv.trans hval.symm⟩
      have hle : j₀ ≤ j := Finset.min'_le _ _ hjS
      exact absurd hle (not_le_of_gt hjj₀)
  refine (mem_barredVals (psi e) k v).mpr ⟨j₀, hj₀k, ?_, ?_⟩
  · rw [hkeep]
    exact hj₀b
  · rw [hkeep]
    exact hj₀v

private theorem barredVals_psi {n : ℕ} (e : Fin n → ℕ × Bool) (k : Fin n) :
    barredVals (psi e) k = barredVals e k := by
  apply le_antisymm
  · exact subset_barredVals_psi e k
  · intro v hv
    exact barredVals_psi_mem e k v hv

private theorem phi_valid {n : ℕ} (e : Fin n → ℕ × Bool) (k : Fin n)
    (hvalid : Valid true e k) : Valid false (phi e) k := by
  rw [valid_false_iff, barredVals_phi]
  by_cases htop : (barredVals e k).min = ⊤
  · simp [Finset.min_eq_top.mp htop]
  have hne := nonemptyOfMinNeTop htop
  by_cases htrig : e k = ((barredVals e k).min' hne, false)
  · rw [phi_of_trigger e k hne htrig]
    exact ⟨fun _ => Finset.le_max' _, fun h => absurd h.symm Bool.false_ne_true⟩
  rw [phi_self_of_ne e k hne htrig]
  obtain ⟨hT, hF⟩ := valid_true_iff.mp hvalid
  refine ⟨fun hk v hv => (hT hk v hv).le, fun hk => ?_⟩
  apply (Finset.lt_min'_iff _ hne).mp
  exact lt_of_le_of_ne (hF hk _ (Finset.min'_mem _ hne)) fun heq => htrig (Prod.ext heq hk)

private theorem psi_valid {n : ℕ} (e : Fin n → ℕ × Bool) (k : Fin n)
    (hvalid : Valid false e k) : Valid true (psi e) k := by
  rw [valid_true_iff, barredVals_psi]
  by_cases htop : (barredVals e k).min = ⊤
  · simp [Finset.min_eq_top.mp htop]
  have hne := nonemptyOfMinNeTop htop
  by_cases htrig : e k = ((barredVals e k).max' hne, true)
  · rw [psi_of_trigger e k hne htrig]
    exact ⟨fun h => absurd h Bool.false_ne_true, fun _ => Finset.min'_le _⟩
  rw [psi_self_of_ne e k hne htrig]
  obtain ⟨hT, hF⟩ := valid_false_iff.mp hvalid
  refine ⟨fun hk => ?_, fun hk v hv => (hF hk v hv).le⟩
  apply (Finset.max'_lt_iff _ hne).mp
  exact lt_of_le_of_ne (hT hk _ (Finset.max'_mem _ hne)) fun heq => htrig (Prod.ext heq.symm hk)

private theorem psi_phi {n : ℕ} (e : Fin n → ℕ × Bool)
    (hvalid : ∀ k, Valid true e k) : psi (phi e) = e := by
  funext k
  simp only [psi, barredVals_phi]
  by_cases htop : (barredVals e k).min = ⊤
  · rw [dite_eq_left htop, phi_of_mintop e k htop]
  rw [dite_eq_right htop]
  have hne := nonemptyOfMinNeTop htop
  by_cases htrig : e k = ((barredVals e k).min' hne, false)
  · rw [phi_of_trigger e k hne htrig, ite_eq_left rfl, ← htrig]
  rw [phi_self_of_ne e k hne htrig]
  apply ite_eq_right
  intro h
  have hT := (valid_true_iff.mp (hvalid k)).1
  rw [h] at hT
  exact lt_irrefl _ (hT rfl _ (Finset.max'_mem _ hne))

private theorem phi_psi {n : ℕ} (e : Fin n → ℕ × Bool)
    (hvalid : ∀ k, Valid false e k) : phi (psi e) = e := by
  funext k
  simp only [phi, barredVals_psi]
  by_cases htop : (barredVals e k).min = ⊤
  · rw [dite_eq_left htop, psi_of_mintop e k htop]
  rw [dite_eq_right htop]
  have hne := nonemptyOfMinNeTop htop
  by_cases htrig : e k = ((barredVals e k).max' hne, true)
  · rw [psi_of_trigger e k hne htrig, ite_eq_left rfl, ← htrig]
  rw [psi_self_of_ne e k hne htrig]
  apply ite_eq_right
  intro h
  have hF := (valid_false_iff.mp (hvalid k)).2
  rw [h] at hF
  exact lt_irrefl _ (hF rfl _ (Finset.min'_mem _ hne))

private theorem phi_bound {n : ℕ} (e : Fin n → ℕ × Bool) (k : Fin n)
    (hbound : ∀ i, (e i).1 ≤ i) : ((phi e) k).1 ≤ k := by
  by_cases htop : (barredVals e k).min = ⊤
  · rw [phi_of_mintop e k htop]
    exact hbound k
  · have hne := nonemptyOfMinNeTop htop
    by_cases htrig : (e k) = ((barredVals e k).min' hne, false)
    · rw [phi_of_trigger e k hne htrig]
      have hmem := Finset.max'_mem (barredVals e k) hne
      obtain ⟨j, hjk, -, hjv⟩ := (mem_barredVals e k _).mp hmem
      have hjk' : (j : ℕ) < (k : ℕ) := hjk
      have hred : (((barredVals e k).max' hne, true)).1 =
        (barredVals e k).max' hne := rfl
      rw [hred, ← hjv]
      exact le_trans (hbound j) (le_of_lt hjk')
    · rw [phi_self_of_ne e k hne htrig]
      exact hbound k

private theorem psi_bound {n : ℕ} (e : Fin n → ℕ × Bool) (k : Fin n)
    (hbound : ∀ i, (e i).1 ≤ i) : ((psi e) k).1 ≤ k := by
  by_cases htop : (barredVals e k).min = ⊤
  · rw [psi_of_mintop e k htop]
    exact hbound k
  · have hne := nonemptyOfMinNeTop htop
    by_cases htrig : (e k) = ((barredVals e k).max' hne, true)
    · rw [psi_of_trigger e k hne htrig]
      have hmem := Finset.min'_mem (barredVals e k) hne
      obtain ⟨j, hjk, -, hjv⟩ := (mem_barredVals e k _).mp hmem
      have hjk' : (j : ℕ) < (k : ℕ) := hjk
      have hred : (((barredVals e k).min' hne, false)).1 =
        (barredVals e k).min' hne := rfl
      rw [hred, ← hjv]
      exact le_trans (hbound j) (le_of_lt hjk')
    · rw [psi_self_of_ne e k hne htrig]
      exact hbound k

private theorem avoids_phi {n : ℕ} (e : Fin n → ℕ × Bool)
    (h : ∀ p ∈ patterns true, ¬ SignedInvSeqContains e p) :
    ∀ p ∈ patterns false, ¬ SignedInvSeqContains (phi e) p := by
  rw [avoids_iff_valid]
  intro k
  exact phi_valid e k ((avoids_iff_valid.mp h) k)

private theorem avoids_psi {n : ℕ} (e : Fin n → ℕ × Bool)
    (h : ∀ p ∈ patterns false, ¬ SignedInvSeqContains e p) :
    ∀ p ∈ patterns true, ¬ SignedInvSeqContains (psi e) p := by
  rw [avoids_iff_valid]
  intro k
  exact psi_valid e k ((avoids_iff_valid.mp h) k)

private theorem count_eq :
    signedInvAvoidCount (patterns true) = signedInvAvoidCount (patterns false) := by
  funext n
  apply Nat.card_congr
  exact {
    toFun := fun e => ⟨phi e.val, fun i => phi_bound e.val i e.property.1,
      avoids_phi e.val e.property.2⟩
    invFun := fun e => ⟨psi e.val, fun i => psi_bound e.val i e.property.1,
      avoids_psi e.val e.property.2⟩
    left_inv := fun e => Subtype.ext (psi_phi e.val (avoids_iff_valid.mp e.property.2))
    right_inv := fun e => Subtype.ext (phi_psi e.val (avoids_iff_valid.mp e.property.2)) }

end signedInvSeq_wilf_b1b0_b0b0_b01

open signedInvSeq_wilf_b1b0_b0b0_b01 in
/-- **Mansour–Safadi Lemma 6.** Write $\bar{I}_n(B)$ for the set of signed inversion
sequences of length $n$ that avoid every length-2 signed pattern in $B$, where a pattern is
one of $00$, $01$, $10$ with a bar over each barred letter. Then for every $n \ge 0$,
$|\bar{I}_n(\{\bar{1}\bar{0}, \bar{0}\bar{0}, \bar{0}1\})| =
|\bar{I}_n(\{\bar{1}\bar{0}, \bar{0}0, \bar{0}1\})|$.

Source: Toufik Mansour and Amir Safadi, *Signed Inversion Sequences Avoiding a Set of Length-2
Signed Patterns*, INTEGERS 26 (2026), Article A74, Lemma 6 (`integers-2026-A74-lem-6`). -/
public theorem signedInvSeq_wilf_b1b0_b0b0_b01 :
    signedInvAvoidCount {⟨.gt, true, true⟩, ⟨.eq, true, true⟩, ⟨.lt, true, false⟩} =
      signedInvAvoidCount {⟨.gt, true, true⟩, ⟨.eq, true, false⟩, ⟨.lt, true, false⟩} := by
  have h1 : patterns true = {⟨.gt, true, true⟩, ⟨.eq, true, true⟩, ⟨.lt, true, false⟩} := rfl
  have h2 : patterns false = {⟨.gt, true, true⟩, ⟨.eq, true, false⟩, ⟨.lt, true, false⟩} := rfl
  rw [← h1, ← h2]
  exact count_eq

end MetaMathlibExt
