/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.Digits.ZeckendorfPeriodicBlocks
import Mathlib.Data.Nat.Find

/-!
# Decomposition along L-star blocks

`MetaMathlibExt.IsPeriodicZeckendorfPair` records the standing hypotheses for nested periodic
Zeckendorf collections. `MetaMathlibExt.IsPeriodicZeckendorfPair.subset` gives their inclusion.

## Main results

`MetaMathlibExt.lStarBar_decomposition` characterizes membership by the absence of a decomposition
index and proves uniqueness of the index for a nonmember. Coefficient functions may have infinite
support. The Lean statement uses zero-based indices: its prefix keeps the indices `i < b`,
whereas the theorem docstring retains the source's one-based interval `[1, b]`. The source's maximal
block starting at index `b + 1` is `MetaMathlibExt.maxLStarBlock L b` in Lean.

## References

* Sungkon Chang, *Distribution of Zeckendorf Expressions*, INTEGERS 25 (2025), Article A25,
  Corollary 1 (`integers-2025-A25-cor-1`).
-/

namespace MetaMathlibExt

@[expose] public section

/-- **Periodic Zeckendorf pairs.** Two lists $L$ and $\tilde L$ of natural numbers form a periodic
Zeckendorf pair when both have length at least $2$ and a nonzero first entry, and the periodic
Zeckendorf collection $E$ determined by $L$ is a proper subset of the periodic Zeckendorf
collection $\tilde E$ determined by $\tilde L$.

This is the standing assumption of Sections 3 and 4 of the source.

Source: Sungkon Chang, *Distribution of Zeckendorf Expressions*, INTEGERS 25 (2025), Article A25,
Section 3.1. -/
public structure IsPeriodicZeckendorfPair (L L' : List ℕ) : Prop where
  two_le_length : 2 ≤ L.length
  head_ne_zero : L.getD 0 0 ≠ 0
  two_le_length' : 2 ≤ L'.length
  head_ne_zero' : L'.getD 0 0 ≠ 0
  ssubset : periodicZeckendorfCollection L ⊂ periodicZeckendorfCollection L'

/-- **Periodic Zeckendorf pairs are nested.** If the lists $L$ and $\tilde L$ form a periodic
Zeckendorf pair, then the periodic Zeckendorf collection determined by $L$ is contained in the
periodic Zeckendorf collection determined by $\tilde L$.

Source: Sungkon Chang, *Distribution of Zeckendorf Expressions*, INTEGERS 25 (2025), Article A25,
Section 3.1. -/
public theorem IsPeriodicZeckendorfPair.subset {L L' : List ℕ} (h : IsPeriodicZeckendorfPair L L') :
    periodicZeckendorfCollection L ⊆ periodicZeckendorfCollection L' :=
  h.ssubset.subset

private def Boundary (I : Set (ℕ × ℕ)) (i s : ℕ) : Prop :=
  (∃ p ∈ I, i ∈ Set.Icc p.1 p.2 ∧ s = p.1) ∨
    ((∀ p ∈ I, i ∉ Set.Icc p.1 p.2) ∧ s = i)

private theorem boundary_exists (I : Set (ℕ × ℕ)) (i : ℕ) : ∃ s, Boundary I i s := by
  classical
  by_cases h : ∃ p ∈ I, i ∈ Set.Icc p.1 p.2
  · obtain ⟨p, hp, hi⟩ := h
    exact ⟨p.1, Or.inl ⟨p, hp, hi, rfl⟩⟩
  · exact ⟨i, Or.inr ⟨fun p hp hi => h ⟨p, hp, hi⟩, rfl⟩⟩

private theorem boundary_inside {L : List ℕ} {x : ℕ → ℕ} {I : Set (ℕ × ℕ)}
    (hI : IsLStarBlockSum L I x) {i s : ℕ} (hs : Boundary I i s)
    {p : ℕ × ℕ} (hp : p ∈ I) (hi : i ∈ Set.Icc p.1 p.2) : s = p.1 := by
  rcases hs with ⟨q, hq, hqi, rfl⟩ | ⟨hn, rfl⟩
  · have : q = p := by
      by_contra hne
      exact Set.disjoint_left.mp (hI.2.1 hq hp hne) hqi hi
    rw [this]
  · exact (hn p hp hi).elim

private theorem boundary_reset {L : List ℕ} (he : L.getD 0 0 ≠ 0) {x : ℕ → ℕ}
    {I : Set (ℕ × ℕ)} (hI : IsLStarBlockSum L I x) {i s : ℕ} (hs : Boundary I i s)
    (hstop : ∀ p ∈ I, i ∈ Set.Icc p.1 p.2 → p.2 = i) :
    x i ≠ maxLStarBlock L s i := by
  rcases hs with ⟨p, hp, hi, rfl⟩ | ⟨hn, hsi⟩
  · have := (hI.2.2.1 p hp).2
    rw [hstop p hp hi] at this
    exact this.ne
  · rw [hsi, hI.2.2.2 i hn, maxLStarBlock_of_le le_rfl]
    simpa using he.symm

private theorem boundary_step {L : List ℕ} (he : L.getD 0 0 ≠ 0) {x : ℕ → ℕ}
    {I : Set (ℕ × ℕ)} (hI : IsLStarBlockSum L I x) {i s t : ℕ}
    (hs : Boundary I i s) (ht : Boundary I (i + 1) t) :
    t = if x i = maxLStarBlock L s i then s else i + 1 := by
  rcases ht with ⟨p, hp, hi, rfl⟩ | ⟨hn, rfl⟩
  · by_cases hpi : p.1 ≤ i
    · have hsi := boundary_inside hI hs hp ⟨hpi, by have := hi.2; omega⟩
      have hd := (hI.2.2.1 p hp).1 i hpi (by have := hi.2; omega)
      rw [hsi, ite_eq_left hd]
    · have hstart : p.1 = i + 1 := by have := hi.1; omega
      have hne := boundary_reset he hI hs (fun q hq hqi => by
        by_contra! hqi'
        have hqp : q ≠ p := by rintro rfl; exact hpi hqi.1
        exact Set.disjoint_left.mp (hI.2.1 hq hp hqp)
          ⟨by have := hqi.1; omega, by have := hqi.2; omega⟩ hi)
      rw [hstart, ite_eq_right hne]
  · have hne := boundary_reset he hI hs (fun p hp hi => by
      by_contra! hi'
      exact hn p hp ⟨by have := hi.1; omega, by have := hi.2; omega⟩)
    rw [ite_eq_right hne]

private theorem boundary_sync {L : List ℕ} (he : L.getD 0 0 ≠ 0)
    {x y : ℕ → ℕ} {I J : Set (ℕ × ℕ)} (hI : IsLStarBlockSum L I x)
    (hJ : IsLStarBlockSum L J y) (b : ℕ) (hxy : ∀ i < b, x i = y i)
    {s t : ℕ} (hs : Boundary I b s) (ht : Boundary J b t) : s = t := by
  induction b generalizing s t with
  | zero =>
    have hz (K : Set (ℕ × ℕ)) (u : ℕ) (hu : Boundary K 0 u) : u = 0 := by
      rcases hu with ⟨p, _, hi, rfl⟩ | ⟨_, rfl⟩
      · exact Nat.eq_zero_of_le_zero hi.1
      · rfl
    exact (hz I s hs).trans (hz J t ht).symm
  | succ b ih =>
    obtain ⟨s', hs'⟩ := boundary_exists I b
    obtain ⟨t', ht'⟩ := boundary_exists J b
    have hst := ih (fun i hi => hxy i (by omega)) hs' ht'
    rw [boundary_step he hI hs' hs, boundary_step he hJ ht' ht,
      hst, hxy b (by omega)]

private abbrev Prefix (L : List ℕ) (x : ℕ → ℕ) (b : ℕ) : Prop :=
  ∃ I, IsLStarBlockSum L I (fun i => if i < b then x i else 0) ∧ ∀ p ∈ I, p.2 < b

private abbrev Cut (L : List ℕ) (x : ℕ → ℕ) (b : ℕ) : Prop :=
  ∃ I, IsLStarBlockSum L I (fun i => if i < b then x i else 0) ∧
    (∀ p ∈ I, p.2 < b) ∧ (maxLStarBlock L b = (fun i => if i < b then 0 else x i) ∨
      DescLexLT (maxLStarBlock L b) (fun i => if i < b then 0 else x i))

private theorem smaller_at_boundary {L : List ℕ} (he : L.getD 0 0 ≠ 0)
    {x y : ℕ → ℕ} {J : Set (ℕ × ℕ)} (hJ : IsLStarBlockSum L J y)
    {b : ℕ} (hb : Prefix L x b) (hxy : ∀ i < b, x i = y i) :
    ∃ k, (k = b ∨ ∃ p ∈ J, k = p.2) ∧ b ≤ k ∧
      y k < maxLStarBlock L b k ∧ ∀ i, b ≤ i → i < k → y i = maxLStarBlock L b i := by
  obtain ⟨I, hI, hIb⟩ := hb
  have hboundary : Boundary I b b :=
    Or.inr ⟨fun p hp hi => (hIb p hp).not_ge hi.2, rfl⟩
  have align {s : ℕ} (hs : Boundary J b s) : s = b := by
    exact (boundary_sync he hI hJ b (fun i hi => by simp [hi, hxy i hi]) hboundary hs).symm
  obtain ⟨s, hs⟩ := boundary_exists J b
  have heq := align hs
  rcases hs with ⟨p, hp, hi, hsp⟩ | ⟨hn, _⟩
  · have hpb : p.1 = b := hsp.symm.trans heq
    refine ⟨p.2, Or.inr ⟨p, hp, rfl⟩, hi.2, ?_, ?_⟩
    · simpa [hpb] using (hJ.2.2.1 p hp).2
    · intro i hbi hik
      simpa [hpb] using (hJ.2.2.1 p hp).1 i (by simpa [hpb] using hbi) hik
  · refine ⟨b, Or.inl rfl, le_rfl, ?_, fun i hbi hib => (hib.not_ge hbi).elim⟩
    rw [hJ.2.2.2 b hn, maxLStarBlock_of_le le_rfl]
    simpa using Nat.pos_of_ne_zero he

private theorem lex_incompatible {x y : ℕ → ℕ} (h : DescLexLT x y) :
    ¬ (y = x ∨ DescLexLT y x) := by
  rintro (rfl | ⟨j, hj, hbefore⟩)
  · obtain ⟨k, hk, _⟩ := h
    exact hk.false
  · obtain ⟨k, hk, hprefix⟩ := h
    rcases lt_trichotomy j k with hlt | rfl | hgt
    · rw [hprefix j hlt] at hj
      exact hj.false
    · exact (hk.trans hj).false
    · rw [hbefore k hgt] at hk
      exact hk.false

private theorem lex_cases (x y : ℕ → ℕ) : x = y ∨ DescLexLT x y ∨ DescLexLT y x := by
  classical
  by_cases h : x = y
  · exact Or.inl h
  · have hd : ∃ k, x k ≠ y k := Function.ne_iff.mp h
    let k := Nat.find hd
    have hk : x k ≠ y k := Nat.find_spec hd
    have hp : ∀ i < k, x i = y i := fun i hi => not_not.mp (Nat.find_min hd hi)
    rcases lt_or_gt_of_ne hk with hlt | hgt
    · exact Or.inr (Or.inl ⟨k, hlt, hp⟩)
    · exact Or.inr (Or.inr ⟨k, hgt, fun i hi => (hp i hi).symm⟩)

private theorem member_no_cut {L : List ℕ} (he : L.getD 0 0 ≠ 0) {x : ℕ → ℕ}
    (hx : x ∈ lStarCollection L) : ¬ ∃ b, Cut L x b := by
  rintro ⟨b, I, hI, hIb, hge⟩
  obtain ⟨J, hJ⟩ := hx.2
  obtain ⟨k, _, hbk, hk, hp⟩ := smaller_at_boundary he hJ ⟨I, hI, hIb⟩ (fun _ _ => rfl)
  apply lex_incompatible (x := fun i => if i < b then 0 else x i)
    (y := maxLStarBlock L b) ?_ hge
  refine ⟨k, by simpa [not_lt.mpr hbk] using hk, ?_⟩
  intro i hik
  by_cases hib : i < b
  · simp [hib, maxLStarBlock_of_lt hib]
  · simpa [hib] using hp i (le_of_not_gt hib) hik

private theorem cut_unique {L : List ℕ} (he : L.getD 0 0 ≠ 0) {x : ℕ → ℕ}
    {b c : ℕ} (hb : Cut L x b) (hc : Cut L x c) : b = c := by
  have impossible {b c : ℕ} (hbc : b < c) (hb : Cut L x b) (hc : Cut L x c) : False := by
    obtain ⟨I, hI, hIb, hge⟩ := hb
    obtain ⟨J, hJ, hJc, _⟩ := hc
    obtain ⟨k, hwhere, hbk, hk, hp⟩ := smaller_at_boundary he hJ ⟨I, hI, hIb⟩
      (fun i hi => by simp [hi.trans hbc])
    have hkc : k < c := by
      rcases hwhere with rfl | ⟨p, hpmem, rfl⟩
      · exact hbc
      · exact hJc p hpmem
    apply lex_incompatible (x := fun i => if i < b then 0 else x i)
      (y := maxLStarBlock L b) ?_ hge
    refine ⟨k, by simpa [not_lt.mpr hbk, hkc] using hk, ?_⟩
    intro i hik
    by_cases hib : i < b
    · simp [hib, maxLStarBlock_of_lt hib]
    · simpa [hib, hik.trans hkc] using hp i (le_of_not_gt hib) hik
  rcases lt_trichotomy b c with hlt | heq | hgt
  · exact (impossible hlt hb hc).elim
  · exact heq
  · exact (impossible hgt hc hb).elim

private theorem extend_prefix {L : List ℕ} {x : ℕ → ℕ} {b k : ℕ}
    (hb : Prefix L x b) (hbk : b ≤ k)
    (hp : ∀ i, b ≤ i → i < k → x i = maxLStarBlock L b i)
    (hk : x k < maxLStarBlock L b k) : Prefix L x (k + 1) := by
  classical
  obtain ⟨I, hI, hIb⟩ := hb
  refine ⟨insert (b, k) I, ?_, ?_⟩
  · refine ⟨?_, ?_, ?_, ?_⟩
    · intro p hpi
      rcases hpi with rfl | hpi
      · exact hbk
      · exact hI.1 p hpi
    · intro p hpi q hqi hne
      apply Set.disjoint_left.mpr
      intro i hip hiq
      rcases hpi with rfl | hpi <;> rcases hqi with rfl | hqi
      · exact hne rfl
      · exact (hIb q hqi).not_ge (hip.1.trans hiq.2)
      · exact (hIb p hpi).not_ge (hiq.1.trans hip.2)
      · exact Set.disjoint_left.mp (hI.2.1 hpi hqi hne) hip hiq
    · intro p hpi
      rcases hpi with rfl | hpi
      · exact ⟨fun i hbi hik => by simpa [show i < k + 1 by omega] using hp i hbi hik,
          by simpa using hk⟩
      · have hpk : p.2 < k + 1 := (hIb p hpi).trans_le (by omega)
        refine ⟨fun i hstart hip => ?_, ?_⟩
        · have hib := hip.trans (hIb p hpi)
          simpa [hib, hip.trans hpk] using (hI.2.2.1 p hpi).1 i hstart hip
        · simpa [hIb p hpi, hpk] using (hI.2.2.1 p hpi).2
    · intro i hi
      by_cases hik : i < k + 1
      · have hib : i < b := by
          by_contra! hib
          exact hi (b, k) (Set.mem_insert _ _) ⟨hib, by omega⟩
        have hzero := hI.2.2.2 i (fun p hp => hi p (Set.mem_insert_of_mem _ hp))
        simpa [hik, hib] using hzero
      · simp [hik]
  · intro p hpi
    rcases hpi with rfl | hpi
    · exact Nat.lt_succ_self k
    · exact (hIb p hpi).trans_le (by omega)

private theorem no_cut_extension {L : List ℕ} {x : ℕ → ℕ} (hn : ¬ ∃ b, Cut L x b)
    {b : ℕ} (hb : Prefix L x b) :
    ∃ k, b ≤ k ∧ (∀ i, b ≤ i → i < k → x i = maxLStarBlock L b i) ∧
      x k < maxLStarBlock L b k ∧ Prefix L x (k + 1) := by
  have hlt : DescLexLT (fun i => if i < b then 0 else x i) (maxLStarBlock L b) := by
    rcases lex_cases (fun i => if i < b then 0 else x i) (maxLStarBlock L b) with h | h | h
    · obtain ⟨I, hI, hIb⟩ := hb
      exact (hn ⟨b, I, hI, hIb, Or.inl h.symm⟩).elim
    · exact h
    · obtain ⟨I, hI, hIb⟩ := hb
      exact (hn ⟨b, I, hI, hIb, Or.inr h⟩).elim
  obtain ⟨k, hk, hp⟩ := hlt
  have hbk : b ≤ k := by
    by_contra! hkb
    simp [hkb, maxLStarBlock_of_lt hkb] at hk
  have hk' : x k < maxLStarBlock L b k := by simpa [not_lt.mpr hbk] using hk
  have hp' : ∀ i, b ≤ i → i < k → x i = maxLStarBlock L b i :=
    fun i hbi hik => by simpa [not_lt.mpr hbi] using hp i hik
  exact ⟨k, hbk, hp', hk', extend_prefix hb hbk hp' hk'⟩

private theorem no_cut_member {L : List ℕ} {x : ℕ → ℕ} (hx : x ≠ 0)
    (hn : ¬ ∃ b, Cut L x b) : x ∈ lStarCollection L := by
  classical
  have hzero : Prefix L x 0 := by
    refine ⟨∅, ?_, by simp⟩
    simp [IsLStarBlockSum]
  let S := {b : ℕ // Prefix L x b}
  have edge (b : S) : ∃ c : S, b.val < c.val ∧
      (∀ i, b.val ≤ i → i < c.val - 1 → x i = maxLStarBlock L b.val i) ∧
      x (c.val - 1) < maxLStarBlock L b.val (c.val - 1) := by
    obtain ⟨k, hbk, hp, hk, hc⟩ := no_cut_extension hn b.property
    exact ⟨⟨k + 1, hc⟩, by change b.val < k + 1; omega, by simpa using hp, by simpa using hk⟩
  let next (b : S) : S := (edge b).choose
  have next_spec (b : S) : b.val < (next b).val ∧
      (∀ i, b.val ≤ i → i < (next b).val - 1 → x i = maxLStarBlock L b.val i) ∧
      x ((next b).val - 1) < maxLStarBlock L b.val ((next b).val - 1) :=
    (edge b).choose_spec
  let seq : ℕ → S := fun n => Nat.rec ⟨0, hzero⟩ (fun _ b => next b) n
  let a : ℕ → ℕ := fun n => (seq n).val
  have ha0 : a 0 = 0 := rfl
  have ha (n : ℕ) : a n < a (n + 1) ∧
      (∀ i, a n ≤ i → i < a (n + 1) - 1 → x i = maxLStarBlock L (a n) i) ∧
      x (a (n + 1) - 1) < maxLStarBlock L (a n) (a (n + 1) - 1) := next_spec (seq n)
  have hmono : StrictMono a := strictMono_nat_of_lt_succ (fun n => (ha n).1)
  have hlarge (n : ℕ) : n ≤ a n := by
    induction n with
    | zero => exact Nat.zero_le _
    | succ n ih => have := (ha n).1; omega
  let I : Set (ℕ × ℕ) := Set.range (fun n => (a n, a (n + 1) - 1))
  have cover (i : ℕ) : ∃ p ∈ I, i ∈ Set.Icc p.1 p.2 := by
    have h : ∃ n, i < a n := ⟨i + 1, by have := hlarge (i + 1); omega⟩
    let n := Nat.find h
    have hin : i < a n := Nat.find_spec h
    have hn0 : n ≠ 0 := by intro hn0; simp [hn0, ha0] at hin
    have hprev : a (n - 1) ≤ i := le_of_not_gt (Nat.find_min h (by omega))
    refine ⟨(a (n - 1), a n - 1), ?_, hprev, by omega⟩
    exact ⟨n - 1, by simp [show n - 1 + 1 = n by omega]⟩
  refine ⟨hx, I, ?_, ?_, ?_, ?_⟩
  · rintro p ⟨n, rfl⟩
    exact Nat.le_sub_one_of_lt (ha n).1
  · rintro p ⟨n, rfl⟩ q ⟨m, rfl⟩ hne
    apply Set.disjoint_left.mpr
    intro i hin him
    have hnm : n ≠ m := by rintro rfl; exact hne rfl
    rcases lt_or_gt_of_ne hnm with hnm | hmn
    · have hle : a (n + 1) ≤ a m := hmono.monotone (Nat.succ_le_of_lt hnm)
      have hpos : 0 < a (n + 1) := by have := (ha n).1; omega
      have h₁ := hin.2
      have h₂ := him.1
      dsimp only at h₁ h₂
      omega
    · have hle : a (m + 1) ≤ a n := hmono.monotone (Nat.succ_le_of_lt hmn)
      have hpos : 0 < a (m + 1) := by have := (ha m).1; omega
      have h₁ := him.2
      have h₂ := hin.1
      dsimp only at h₁ h₂
      omega
  · rintro p ⟨n, rfl⟩
    exact (ha n).2
  · intro i hi
    obtain ⟨p, hp, hip⟩ := cover i
    exact (hi p hp hip).elim

/-- A nonzero sequence belongs to the collection if, starting at every index `b`, its digits
match the maximal block from `b` up to a first strictly smaller digit. -/
public theorem mem_lStarCollection_of_forall_tail {L : List ℕ} {x : ℕ → ℕ} (hx : x ≠ 0)
    (h : ∀ b, ∃ k, b ≤ k ∧ x k < maxLStarBlock L b k ∧
      ∀ i, b ≤ i → i < k → x i = maxLStarBlock L b i) : x ∈ lStarCollection L := by
  apply no_cut_member hx
  rintro ⟨b, _, _, _, hge⟩
  obtain ⟨k, hbk, hk, hp⟩ := h b
  apply lex_incompatible (x := fun i => if i < b then 0 else x i)
    (y := maxLStarBlock L b) ?_ hge
  refine ⟨k, by simpa [not_lt.mpr hbk] using hk, ?_⟩
  intro i hik
  dsimp only
  split
  · exact (maxLStarBlock_of_lt ‹i < b›).symm
  · exact hp i (by omega) hik

/-- **Decomposition along $L^*$-blocks (Corollary 1).** Let $L$ and $\tilde L$ be a periodic
Zeckendorf pair, let $E^*$ and $\tilde E^*$ be the collections determined by $L$ and $\tilde L$,
and let $\varepsilon \in \tilde E^*$. Index coefficient functions from $1$. For $b \ge 0$, let
$\eta_b$ agree with $\varepsilon$ at the indices $\le b$ and vanish elsewhere, and let
$\mu_b = \varepsilon - \eta_b$. Call $b$ a decomposition index of $\varepsilon$ if $\eta_b$ is a
sum of disjoint proper $L^*$-blocks with support intervals inside $[1, b]$ and
$\bar\beta^{b+1} \le_d \mu_b$, where $\bar\beta^{b+1}$ is the maximal $L^*$-block starting at
index $b + 1$ and $\le_d$ means equal or smaller in the descending lexicographic order. Then
$\varepsilon \in E^*$ if and only if $\varepsilon$ has no decomposition index, and if
$\varepsilon \notin E^*$, then $\varepsilon$ has exactly one decomposition index.

Source: Sungkon Chang, *Distribution of Zeckendorf Expressions*, INTEGERS 25 (2025), Article A25,
Corollary 1 (`integers-2025-A25-cor-1`). -/
public theorem lStarBar_decomposition {L L' : List ℕ} (hp : IsPeriodicZeckendorfPair L L')
    {ε : ℕ → ℕ} (hε : ε ∈ lStarCollection L') :
    (ε ∈ lStarCollection L ↔ ¬ ∃ b I, IsLStarBlockSum L I (fun i => if i < b then ε i else 0) ∧
        (∀ p ∈ I, p.2 < b) ∧ (maxLStarBlock L b = (fun i => if i < b then 0 else ε i) ∨
          DescLexLT (maxLStarBlock L b) (fun i => if i < b then 0 else ε i))) ∧
    (ε ∉ lStarCollection L → ∃! b, ∃ I, IsLStarBlockSum L I (fun i => if i < b then ε i else 0) ∧
        (∀ p ∈ I, p.2 < b) ∧ (maxLStarBlock L b = (fun i => if i < b then 0 else ε i) ∨
          DescLexLT (maxLStarBlock L b) (fun i => if i < b then 0 else ε i)))
    := by
  have hne : ε ≠ 0 := hε.1
  have hiff : ε ∈ lStarCollection L ↔ ¬ ∃ b, Cut L ε b :=
    ⟨member_no_cut hp.head_ne_zero, no_cut_member hne⟩
  refine ⟨?_, ?_⟩
  · simpa only [Cut, exists_and_left] using hiff
  · intro hn
    have hex : ∃ b, Cut L ε b := by
      by_contra h
      exact hn (hiff.mpr h)
    obtain ⟨b, hb⟩ := hex
    exact ⟨b, hb, fun c hc => cut_unique hp.head_ne_zero hc hb⟩

end

end MetaMathlibExt
