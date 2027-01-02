/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.RingTheory.PowerSeries.Basic
public import Mathlib.RingTheory.PowerSeries.NoZeroDivisors
public import Mathlib.RingTheory.Localization.FractionRing
public import Mathlib.RingTheory.Polynomial.Chebyshev
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Nat.Find
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

@[expose] public section

namespace MetaMathlibExt

/-! # Peak generating function for set partitions, Chebyshev form

This file proves the Mansour-Shattuck peak generating function for set partitions,
encoded as surjective restricted-growth strings.
-/

/-- **Surjective restricted-growth strings.** A word $w = w_0 w_1 \cdots w_{n-1}$ of length $n$
with letters in $\{0, 1, \dots, k-1\}$ is a surjective restricted-growth string if every letter
$0, \dots, k-1$ occurs in $w$ and, for every position $i$ and every letter $m < w_i$, some
position $j < i$ has $w_j = m$. -/
def IsSurjectiveRestrictedGrowthString {n k : ℕ} (w : Fin n → Fin k) : Prop :=
  Function.Surjective w ∧
    ∀ i : Fin n, ∀ m : Fin k,
      m.val < (w i).val → ∃ j : Fin n, j.val < i.val ∧ w j = m

/-- Decidability of the restricted-growth predicate (finite quantification). -/
instance (n k : ℕ) : DecidablePred (@IsSurjectiveRestrictedGrowthString n k) := by
  intro w
  unfold IsSurjectiveRestrictedGrowthString Function.Surjective
  infer_instance

private abbrev pgfR := PowerSeries (Polynomial ℤ)

private abbrev pgfK := FractionRing pgfR

private noncomputable def pgf_x : pgfR := PowerSeries.X

private noncomputable def pgf_q : pgfR := PowerSeries.C Polynomial.X

private noncomputable def pgf_y : pgfR := pgf_x ^ 2 * (1 - pgf_q)

private noncomputable def pgf_G : ℕ → pgfR
  | 0 => 1
  | 1 => 1
  | n + 2 => (2 + pgf_y) * pgf_G (n + 1) - pgf_G n

private lemma pgf_G_constantCoeff (n : ℕ) :
    PowerSeries.constantCoeff (pgf_G n) = 1 := by
  induction n using Nat.twoStepInduction with
  | zero => simp [pgf_G]
  | one => simp [pgf_G]
  | more n hn hn1 =>
      rw [pgf_G]
      simp [pgf_y, pgf_x, hn, hn1, map_ofNat]
      ring

private lemma pgf_G_ne_zero (n : ℕ) : pgf_G n ≠ 0 := by
  intro h
  have hc := congrArg PowerSeries.constantCoeff h
  rw [pgf_G_constantCoeff, map_zero] at hc
  exact one_ne_zero hc

private noncomputable def pgf_map (f : pgfR) : pgfK :=
  algebraMap pgfR pgfK f

/-- A nonzero power series `f` stays nonzero in the fraction field. -/
private lemma pgf_map_ne_zero {f : pgfR} (hf : f ≠ 0) : pgf_map f ≠ 0 :=
  (map_ne_zero_iff _ (IsFractionRing.injective pgfR pgfK)).2 hf

private noncomputable def pgf_t : pgfK :=
  1 + pgf_map pgf_x ^ 2 * (1 - pgf_map pgf_q) / 2

private noncomputable def pgf_U (m : ℤ) : pgfK :=
  (Polynomial.Chebyshev.U pgfK m).eval pgf_t

private lemma pgf_two_ne_zero : (2 : pgfK) ≠ 0 := by
  have hR : (2 : pgfR) ≠ 0 := by
    intro h
    have hc := congrArg PowerSeries.constantCoeff h
    rw [map_ofNat, map_zero] at hc
    norm_num at hc
  have hK := pgf_map_ne_zero hR
  rwa [pgf_map, map_ofNat] at hK

private lemma pgf_two_mul_t : 2 * pgf_t = 2 + pgf_map pgf_y := by
  unfold pgf_t pgf_y pgf_map
  simp only [map_mul, map_pow, map_sub, map_one]
  field_simp [pgf_two_ne_zero]

private lemma pgf_U_add_two (n : ℤ) :
    pgf_U (n + 2) = 2 * pgf_t * pgf_U (n + 1) - pgf_U n := by
  unfold pgf_U
  rw [Polynomial.Chebyshev.U_add_two]
  simp

private lemma pgf_U_diff_recurrence (n : ℤ) :
    pgf_U (n + 1) - pgf_U n =
      (2 + pgf_map pgf_y) * (pgf_U n - pgf_U (n - 1)) -
        (pgf_U (n - 1) - pgf_U (n - 2)) := by
  have h1 : pgf_U (n + 1) = 2 * pgf_t * pgf_U n - pgf_U (n - 1) := by
    convert pgf_U_add_two (n - 1) using 1 <;> ring_nf
  have h0 : pgf_U n = 2 * pgf_t * pgf_U (n - 1) - pgf_U (n - 2) := by
    convert pgf_U_add_two (n - 2) using 1 <;> ring_nf
  rw [h1, h0, ← pgf_two_mul_t]
  ring

private lemma pgf_G_eq_U_diff (n : ℕ) :
    pgf_map (pgf_G n) = pgf_U ((n : ℤ) - 1) - pgf_U ((n : ℤ) - 2) := by
  induction n using Nat.twoStepInduction with
  | zero =>
      simp [pgf_G, pgf_map, pgf_U, Polynomial.Chebyshev.U_neg_one,
        Polynomial.Chebyshev.U_neg_two]
  | one =>
      simp [pgf_G, pgf_map, pgf_U, Polynomial.Chebyshev.U_zero,
        Polynomial.Chebyshev.U_neg_one]
  | more n hn hn1 =>
      rw [pgf_G]
      unfold pgf_map at hn hn1 ⊢
      rw [map_sub, map_mul, map_add, map_ofNat, hn, hn1]
      have hrec := pgf_U_diff_recurrence (n : ℤ)
      unfold pgf_map at hrec
      have e1 : ((n + 1 : ℕ) : ℤ) - 1 = (n : ℤ) := by omega
      have e2 : ((n + 1 : ℕ) : ℤ) - 2 = (n : ℤ) - 1 := by omega
      have e3 : ((n + 2 : ℕ) : ℤ) - 1 = (n : ℤ) + 1 := by omega
      have e4 : ((n + 2 : ℕ) : ℤ) - 2 = (n : ℤ) := by omega
      rw [e1, e2, e3, e4]
      exact hrec.symm

private noncomputable def pgf_A : pgfR := pgf_x * (pgf_q - 1)

private noncomputable def pgf_B : pgfR := 1 - pgf_x * (pgf_q - 1)

private noncomputable def pgf_C : pgfR :=
  1 - pgf_x * (1 - pgf_q) * (1 - pgf_x)

private noncomputable def pgf_D : pgfR :=
  -pgf_x * (pgf_x + pgf_q * (1 - pgf_x))

private lemma pgf_A_add_B : pgf_A + pgf_B = 1 := by
  unfold pgf_A pgf_B
  ring

private lemma pgf_BC_sub_AD : pgf_B * pgf_C - pgf_A * pgf_D = 1 := by
  unfold pgf_A pgf_B pgf_C pgf_D
  ring

private lemma pgf_B_add_C : pgf_B + pgf_C = 2 + pgf_y := by
  unfold pgf_B pgf_C pgf_y
  ring

/-- The number of peaks of the word `w`, counted by their three consecutive positions. -/
private def pgf_peak {n m : ℕ} (w : Fin n → Fin m) : ℕ :=
  (Finset.univ.filter fun s : Fin n × Fin n × Fin n =>
    s.1.val + 1 = s.2.1.val ∧ s.2.1.val + 1 = s.2.2.val ∧
      w s.1 < w s.2.1 ∧ w s.2.2 < w s.2.1).card

/-- The letter of `w : Fin n → Fin m` at position `v`, as a natural number, read as `m` (above
every letter) when `v` is past the end of `w`. -/
private def pgf_letter {n m : ℕ} (w : Fin n → Fin m) (v : ℕ) : ℕ :=
  if h : v < n then (w ⟨v, h⟩).val else m

/-- The peak indicator of the word `w` at position `v`: `1` if `v` has a letter on each side and
both are smaller than the letter at `v`, and `0` otherwise. -/
private def pgf_peakNat {n m : ℕ} (w : Fin n → Fin m) (v : ℕ) : ℕ :=
  if 0 < v ∧ pgf_letter w (v - 1) < pgf_letter w v ∧ pgf_letter w (v + 1) < pgf_letter w v
  then 1 else 0

/-- The number of peaks of a word `w : Fin n → Fin m` is the sum of its peak indicators
`pgf_peakNat w v` over the positions `v < n`. -/
private lemma pgf_peak_eq_sum {n m : ℕ} (w : Fin n → Fin m) :
    pgf_peak w = ∑ v ∈ Finset.range n, pgf_peakNat w v := by
  simp only [pgf_peakNat, ← Finset.card_filter]
  refine Finset.card_bij (fun s _ => s.2.1.val) ?_ ?_ ?_
  · rintro ⟨⟨a, ha⟩, ⟨b, hb⟩, ⟨c, hc⟩⟩ h
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h
    obtain ⟨rfl, rfl, hl, hr⟩ := h
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hb, Nat.succ_pos a, ?_⟩
    simpa [pgf_letter, ha, hb, hc] using And.intro hl hr
  · rintro ⟨a, b, c⟩ h ⟨a', b', c'⟩ h' e
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h h' e
    simp only [Prod.mk.injEq, Fin.ext_iff]
    omega
  · intro v hv
    simp only [Finset.mem_filter, Finset.mem_range] at hv
    obtain ⟨hvn, h0, hl, hr⟩ := hv
    have hv1 : v + 1 < n := by
      by_contra h
      simp only [pgf_letter, h, hvn, dite_true, dite_false] at hr
      omega
    refine ⟨(⟨v - 1, by omega⟩, ⟨v, hvn⟩, ⟨v + 1, hv1⟩), ?_, rfl⟩
    simpa [pgf_letter, hvn, hv1, show v - 1 < n by omega, Nat.sub_add_cancel h0] using
      And.intro hl hr

private abbrev pgfFirstData (n m : ℕ) :=
  Σ i : Fin n, (Fin i.val → Fin m) × (Fin (n - 1 - i.val) → Fin (m + 1))

private def pgf_joinFirst {n m : ℕ} (d : pgfFirstData n m) : Fin n → Fin (m + 1) :=
  fun j =>
    if hlt : j.val < d.1.val then d.2.1 ⟨j.val, hlt⟩ |>.castSucc
    else if heq : j.val = d.1.val then Fin.last m
    else d.2.2 ⟨j.val - d.1.val - 1, by omega⟩

private lemma pgf_joinFirst_top {n m : ℕ} (d : pgfFirstData n m) :
    pgf_joinFirst d d.1 = Fin.last m := by
  simp [pgf_joinFirst]

private lemma pgf_joinFirst_before {n m : ℕ} (i : Fin n) (u : Fin i.val → Fin m)
    (v : Fin (n - 1 - i.val) → Fin (m + 1)) (j : Fin i.val) :
    pgf_joinFirst ⟨i, u, v⟩ ⟨j.val, lt_trans j.isLt i.isLt⟩ = (u j).castSucc := by
  simp [pgf_joinFirst, j.isLt]

private lemma pgf_joinFirst_after {n m : ℕ} (i : Fin n) (u : Fin i.val → Fin m)
    (v : Fin (n - 1 - i.val) → Fin (m + 1)) (j : Fin (n - 1 - i.val)) :
    pgf_joinFirst ⟨i, u, v⟩ ⟨i.val + 1 + j.val, by omega⟩ = v j := by
  unfold pgf_joinFirst
  dsimp
  have hnlt : ¬i.val + 1 + j.val < i.val := by omega
  have hneq : i.val + 1 + j.val ≠ i.val := by omega
  rw [dite_eq_right hnlt, dite_eq_right hneq]
  congr 1
  apply Fin.ext
  change (i.val + 1 + j.val - i.val - 1) = j.val
  omega

private lemma pgf_joinFirst_top_le {n m : ℕ} (d : pgfFirstData n m) (j : Fin n)
    (h : pgf_joinFirst d j = Fin.last m) : d.1.val ≤ j.val := by
  by_contra hnle
  have hlt : j.val < d.1.val := by omega
  unfold pgf_joinFirst at h
  rw [dite_eq_left hlt] at h
  exact Fin.castSucc_ne_last _ h

private lemma pgf_joinFirst_injective (n m : ℕ) :
    Function.Injective (@pgf_joinFirst n m) := by
  rintro ⟨i, u, v⟩ ⟨i', u', v'⟩ h
  have hii' : i.val ≤ i'.val := by
    apply pgf_joinFirst_top_le ⟨i, u, v⟩ i'
    have hi' := congrFun h i'
    rw [pgf_joinFirst_top] at hi'
    exact hi'
  have hi'i : i'.val ≤ i.val := by
    apply pgf_joinFirst_top_le ⟨i', u', v'⟩ i
    have hi := congrFun h i
    rw [pgf_joinFirst_top] at hi
    exact hi.symm
  have heq : i = i' := Fin.ext (by omega)
  subst i'
  have hu : u = u' := by
    funext j
    apply Fin.castSucc_injective
    have hj := congrFun h ⟨j.val, lt_trans j.isLt i.isLt⟩
    simpa only [pgf_joinFirst_before] using hj
  have hv : v = v' := by
    funext j
    have hj := congrFun h ⟨i.val + 1 + j.val, by omega⟩
    simpa only [pgf_joinFirst_after] using hj
  subst u'
  subst v'
  rfl

private def pgf_decodeFirst (n m : ℕ) :
    (Fin n → Fin m) ⊕ pgfFirstData n m → Fin n → Fin (m + 1)
  | Sum.inl u => Fin.castSucc ∘ u
  | Sum.inr d => pgf_joinFirst d

private lemma pgf_decodeFirst_injective (n m : ℕ) :
    Function.Injective (pgf_decodeFirst n m) := by
  rintro (u | d) (u' | d') h
  · congr 1
    funext j
    apply Fin.castSucc_injective
    exact congrFun h j
  · have hi := congrFun h d'.1
    simp only [pgf_decodeFirst, Function.comp_apply, pgf_joinFirst_top] at hi
    exact False.elim (Fin.castSucc_ne_last _ hi)
  · have hi := congrFun h d.1
    simp only [pgf_decodeFirst, Function.comp_apply, pgf_joinFirst_top] at hi
    exact False.elim (Fin.castSucc_ne_last _ hi.symm)
  · congr 1
    exact pgf_joinFirst_injective n m h

private lemma pgf_decodeFirst_surjective (n m : ℕ) :
    Function.Surjective (pgf_decodeFirst n m) := by
  intro w
  by_cases htop : ∃ i, w i = Fin.last m
  · have hex : ∃ r : ℕ, ∃ hr : r < n, w ⟨r, hr⟩ = Fin.last m := by
      obtain ⟨i, hi⟩ := htop
      exact ⟨i.val, i.isLt, hi⟩
    let p := Nat.find hex
    have hpspec : ∃ hp : p < n, w ⟨p, hp⟩ = Fin.last m := by
      simpa [p] using Nat.find_spec hex
    obtain ⟨hp, hptop⟩ := hpspec
    have hbefore : ∀ r < p, ∀ hr : r < n, w ⟨r, hr⟩ ≠ Fin.last m := by
      intro r hr hrn heq
      exact (Nat.find_min hex (by simpa [p] using hr)) ⟨hrn, heq⟩
    let i : Fin n := ⟨p, hp⟩
    let u : Fin p → Fin m := fun j =>
      (w ⟨j.val, lt_trans j.isLt hp⟩).castPred (hbefore j.val j.isLt _)
    let v : Fin (n - 1 - p) → Fin (m + 1) := fun j =>
      w ⟨p + 1 + j.val, by omega⟩
    refine ⟨Sum.inr ⟨i, u, v⟩, ?_⟩
    funext j
    change pgf_joinFirst ⟨i, u, v⟩ j = w j
    unfold pgf_joinFirst
    dsimp only [i]
    by_cases hjp : j.val < p
    · rw [dite_eq_left hjp]
      dsimp only [u]
      rw [Fin.castSucc_castPred]
    · rw [dite_eq_right hjp]
      by_cases hjpeq : j.val = p
      · rw [dite_eq_left hjpeq]
        have hji : j = ⟨p, hp⟩ := Fin.ext hjpeq
        rw [hji, hptop]
      · rw [dite_eq_right hjpeq]
        dsimp only [v]
        congr 1
        apply Fin.ext
        dsimp
        omega
  · let u : Fin n → Fin m := fun i => (w i).castPred (fun hi => htop ⟨i, hi⟩)
    refine ⟨Sum.inl u, ?_⟩
    funext i
    change (u i).castSucc = w i
    exact Fin.castSucc_castPred _ _

private noncomputable def pgf_firstTopEquiv (n m : ℕ) :
    ((Fin n → Fin m) ⊕ pgfFirstData n m) ≃ (Fin n → Fin (m + 1)) :=
  Equiv.ofBijective (pgf_decodeFirst n m)
    ⟨pgf_decodeFirst_injective n m, pgf_decodeFirst_surjective n m⟩

/-- At every position `j ≤ i`, the splice of `u` and `v` at `i` reads as `u` does. At `j = i` both
read as `m`: there the splice has its first top letter, and `u` has ended. -/
private lemma pgf_letter_join_le {n m : ℕ} (i : Fin n) (u : Fin i.val → Fin m)
    (v : Fin (n - 1 - i.val) → Fin (m + 1)) (j : ℕ) (hj : j ≤ i.val) :
    pgf_letter (pgf_joinFirst ⟨i, u, v⟩) j = pgf_letter u j := by
  have hjn : j < n := by omega
  rcases hj.lt_or_eq with h | rfl
  · simp [pgf_letter, pgf_joinFirst, hjn, h]
  · simp [pgf_letter, pgf_joinFirst]

/-- From position `i + 1` on, the splice of `u` and `v` at `i` reads as `v` does. -/
private lemma pgf_letter_join_after {n m : ℕ} (i : Fin n) (u : Fin i.val → Fin m)
    (v : Fin (n - 1 - i.val) → Fin (m + 1)) (j : ℕ) :
    pgf_letter (pgf_joinFirst ⟨i, u, v⟩) (i.val + 1 + j) = pgf_letter v j := by
  unfold pgf_letter
  by_cases hj : j < n - 1 - i.val
  · rw [dite_eq_left hj, dite_eq_left (by omega), pgf_joinFirst_after i u v ⟨j, hj⟩]
  · rw [dite_eq_right hj, dite_eq_right (by omega)]

/-- The splice of `u` and `v` at `i` has the peaks of `u` and of `v`, and one more at `i` exactly
when `i` is not the first position and `v` starts with a letter below the top letter `m`. -/
private lemma pgf_peak_join {n m : ℕ} (i : Fin n) (u : Fin i.val → Fin m)
    (v : Fin (n - 1 - i.val) → Fin (m + 1)) :
    pgf_peak (pgf_joinFirst ⟨i, u, v⟩) =
      pgf_peak u + (if 0 < i.val ∧ pgf_letter v 0 < m then 1 else 0) + pgf_peak v := by
  have hle := pgf_letter_join_le i u v
  have hafter := pgf_letter_join_after i u v
  have htop : pgf_letter u i.val = m := by simp [pgf_letter]
  rw [pgf_peak_eq_sum, pgf_peak_eq_sum, pgf_peak_eq_sum,
    show Finset.range n = Finset.range (i.val + 1 + (n - 1 - i.val)) by congr 1; omega,
    Finset.sum_range_add, Finset.sum_range_succ]
  refine congrArg₂ _ (congrArg₂ _ ?_ ?_) ?_
  · refine Finset.sum_congr rfl fun j hj => ?_
    have hj := Finset.mem_range.mp hj
    simp only [pgf_peakNat]
    rw [hle _ (by omega), hle _ (by omega), hle _ (by omega)]
  · have hprev (hi : 0 < i.val) : pgf_letter u (i.val - 1) < m := by simp [pgf_letter, hi]
    simp only [pgf_peakNat]
    rw [hle _ (by omega), hle _ le_rfl, htop, hafter 0]
    exact if_congr ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, hprev h.1, h.2⟩⟩ rfl rfl
  · refine Finset.sum_congr rfl fun j hj => ?_
    rw [pgf_peakNat, pgf_peakNat, hafter,
      show pgf_letter _ (i.val + 1 + j + 1) = _ from hafter (j + 1)]
    refine if_congr ?_ rfl rfl
    rcases j with _ | j
    · have hprev : pgf_letter (pgf_joinFirst ⟨i, u, v⟩) (i.val + 1 + 0 - 1) = m :=
        (hle i.val le_rfl).trans htop
      have hv0 : pgf_letter v 0 ≤ m := by
        simp [pgf_letter, Finset.mem_range.mp hj, Fin.is_le]
      omega
    · simp [hafter j]

/-- Putting the top letter in front of a word `v` keeps its number of peaks: this is the splice of
the empty word and `v` at the first position. -/
private lemma pgf_peak_cons_last {n m : ℕ} (v : Fin n → Fin (m + 1)) :
    pgf_peak (Fin.cons (Fin.last m) v : Fin (n + 1) → Fin (m + 1)) = pgf_peak v := by
  have h (i : Fin (n + 1)) (hi : i.val = 0) (u : Fin i.val → Fin m)
      (v' : Fin (n + 1 - 1 - i.val) → Fin (m + 1)) :
      pgf_peak (pgf_joinFirst ⟨i, u, v'⟩) = pgf_peak v' := by
    rw [pgf_peak_join, pgf_peak_eq_sum u]
    simp [hi]
  refine (congrArg pgf_peak ?_).trans (h 0 rfl Fin.elim0 v)
  funext j
  refine Fin.cases ?_ (fun j => ?_) j <;> simp [pgf_joinFirst]

/-- The generating function `∑ₙ (∑_{w : Fin n → Fin m, P n w} q ^ peak w) xⁿ` of the words over `m`
letters that satisfy a decidable predicate `P`, by length and number of peaks. -/
private noncomputable def pgf_S (m : ℕ) (P : ∀ n, (Fin n → Fin m) → Prop)
    [∀ n, DecidablePred (P n)] : pgfR :=
  PowerSeries.mk fun n => ∑ w ∈ Finset.univ.filter (P n), Polynomial.X ^ pgf_peak w

/-- The generating function of all words over `m` letters. -/
private noncomputable def pgf_W (m : ℕ) : pgfR := pgf_S m fun _ _ => True

/-- The generating function of the surjective restricted-growth strings over `k` letters. -/
private noncomputable def pgf_PP (k : ℕ) : pgfR :=
  pgf_S k fun _ => IsSurjectiveRestrictedGrowthString

/-- The generating function of the words over `m + 1` letters that start below the top letter `m`;
the empty word is not one of them. -/
private noncomputable def pgf_L (m : ℕ) : pgfR :=
  pgf_S (m + 1) fun _ w => pgf_letter w 0 < m

private lemma pgf_L_eq (m : ℕ) :
    pgf_L m = pgf_W (m + 1) - 1 - pgf_x * pgf_W (m + 1) := by
  apply PowerSeries.ext
  intro n
  cases n with
  | zero => simp [pgf_L, pgf_W, pgf_S, pgf_x, pgf_peak, pgf_letter]
  | succ n =>
      simp [pgf_L, pgf_W, pgf_S, pgf_x, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_one,
        pgf_letter, Finset.sum_filter, ← (Fin.consEquiv fun _ => Fin (m + 1)).sum_comp,
        Fintype.sum_prod_type, Fin.sum_univ_castSucc, Fin.consEquiv_apply, pgf_peak_cons_last]

/-- For decidable predicates `P` and `Q` on words, the coefficient of `xⁿ` in
`pgf_S a P * pgf_S b Q` is the sum of `q ^ peak u * q ^ peak v` over the positions `i ≤ n` and the
pairs `(u, v)` of words of lengths `i` and `n - i` with `P i u` and `Q (n - i) v`. -/
private lemma pgf_coeff_S_mul_S (n a b : ℕ) (P : ∀ n, (Fin n → Fin a) → Prop)
    (Q : ∀ n, (Fin n → Fin b) → Prop) [∀ n, DecidablePred (P n)] [∀ n, DecidablePred (Q n)] :
    PowerSeries.coeff n (pgf_S a P * pgf_S b Q) =
      ∑ i : Fin (n + 1), ∑ uv : (Fin i.val → Fin a) × (Fin (n - i.val) → Fin b),
        if P _ uv.1 ∧ Q _ uv.2 then
          (Polynomial.X : Polynomial ℤ) ^ pgf_peak uv.1 * Polynomial.X ^ pgf_peak uv.2
        else 0 := by
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    ← Fin.sum_univ_eq_sum_range fun i =>
      PowerSeries.coeff i (pgf_S a P) * PowerSeries.coeff (n - i) (pgf_S b Q)]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [pgf_S, PowerSeries.coeff_mk]
  rw [Finset.sum_mul_sum, ← Finset.sum_product', ← Finset.filter_product,
    Finset.univ_product_univ, Finset.sum_filter]

/-- **First-occurrence decomposition.** Let `P` and `Q` be decidable predicates on the words over
`m` and over `m + 1` letters such that a splice `pgf_joinFirst d` satisfies `Q` exactly when its
first word `d.2.1` satisfies `P`. A word with `Q` either has no top letter (first summand) or is
the splice of a word `u` with `P` and any word `v` (second summand). The last term adds the extra
peak that the splice has when `u` is nonempty and `v` starts below the top letter. -/
private lemma pgf_S_succ (m : ℕ) (P : ∀ n, (Fin n → Fin m) → Prop)
    (Q : ∀ n, (Fin n → Fin (m + 1)) → Prop) [∀ n, DecidablePred (P n)]
    [∀ n, DecidablePred (Q n)]
    (hQ : ∀ n (d : pgfFirstData n m), Q n (pgf_joinFirst d) ↔ P _ d.2.1) :
    pgf_S (m + 1) Q = pgf_S m (fun n u => Q n (Fin.castSucc ∘ u)) +
      pgf_x * (pgf_S m P * pgf_W (m + 1) +
        (pgf_q - 1) * (pgf_S m (fun n u => 0 < n ∧ P n u) * pgf_L m)) := by
  apply PowerSeries.ext
  intro n
  have hsplit : PowerSeries.coeff n (pgf_S (m + 1) Q) =
      PowerSeries.coeff n (pgf_S m fun n u => Q n (Fin.castSucc ∘ u)) +
        ∑ d : pgfFirstData n m,
          if P _ d.2.1 then (Polynomial.X : Polynomial ℤ) ^ pgf_peak (pgf_joinFirst d) else 0 := by
    simp only [pgf_S, PowerSeries.coeff_mk, Finset.sum_filter, ← hQ]
    rw [← (pgf_firstTopEquiv n m).sum_comp, Fintype.sum_sum_type]
    rfl
  rw [map_add, hsplit]
  congr 1
  cases n with
  | zero => simp [pgf_x]
  | succ n =>
      rw [pgf_x, PowerSeries.coeff_succ_X_mul, map_add,
        show pgf_q - 1 = PowerSeries.C ((Polynomial.X : Polynomial ℤ) - 1) by simp [pgf_q],
        PowerSeries.coeff_C_mul, pgf_W, pgf_L, pgf_coeff_S_mul_S, pgf_coeff_S_mul_S,
        Fintype.sum_sigma, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun ⟨u, v⟩ _ => ?_
      have hweight : (Polynomial.X : Polynomial ℤ) ^ pgf_peak (pgf_joinFirst ⟨i, u, v⟩) =
          Polynomial.X ^ pgf_peak u * Polynomial.X ^ pgf_peak v +
            (Polynomial.X - 1) * if 0 < i.val ∧ pgf_letter v 0 < m then
              Polynomial.X ^ pgf_peak u * Polynomial.X ^ pgf_peak v else 0 := by
        rw [pgf_peak_join]
        split_ifs <;> ring
      by_cases hP : P _ u
      · simpa [hP] using hweight
      · simp [hP]

private lemma pgf_W_raw_recurrence (m : ℕ) :
    pgf_W (m + 1) = pgf_W m +
      pgf_x * pgf_W m * pgf_W (m + 1) +
      pgf_x * (pgf_q - 1) * (pgf_W m - 1) *
        (pgf_W (m + 1) - 1 - pgf_x * pgf_W (m + 1)) := by
  have hpos : pgf_S m (fun n _ => 0 < n ∧ True) = pgf_W m - 1 := by
    apply PowerSeries.ext
    intro n
    cases n <;> simp [pgf_W, pgf_S, pgf_peak, PowerSeries.coeff_one]
  have h := pgf_S_succ m (fun _ _ => True) (fun _ _ => True) (by simp)
  rw [hpos, pgf_L_eq] at h
  change pgf_W (m + 1) = pgf_W m + pgf_x * (pgf_W m * pgf_W (m + 1) + _) at h
  linear_combination h

private lemma pgf_W_recurrence (m : ℕ) :
    (pgf_C + pgf_D * pgf_W m) * pgf_W (m + 1) =
      pgf_A + pgf_B * pgf_W m := by
  have h := pgf_W_raw_recurrence m
  unfold pgf_A pgf_B pgf_C pgf_D at ⊢
  linear_combination h

/-- Over the empty alphabet the only word is the empty one, so the generating function of a
decidable predicate `P` that holds for the word of length `0` is `1`. -/
private lemma pgf_S_zero (P : ∀ n, (Fin n → Fin 0) → Prop) [∀ n, DecidablePred (P n)]
    (hP : ∀ w, P 0 w) : pgf_S 0 P = 1 := by
  apply PowerSeries.ext
  intro n
  cases n with
  | zero => simp [pgf_S, pgf_peak, hP]
  | succ n => simp [pgf_S, PowerSeries.coeff_one]

private lemma pgf_W_zero : pgf_W 0 = 1 := pgf_S_zero _ fun _ => trivial

private lemma pgf_G_recurrence (m : ℕ) :
    pgf_G (m + 2) = (pgf_B + pgf_C) * pgf_G (m + 1) - pgf_G m := by
  rw [pgf_G, pgf_B_add_C]

private lemma pgf_DA_sub_CB : pgf_D * pgf_A - pgf_C * pgf_B = -1 := by
  have h := pgf_BC_sub_AD
  linear_combination -h

private noncomputable def pgf_den (m : ℕ) : pgfR :=
  pgf_G (m + 1) - pgf_B * pgf_G m

private lemma pgf_W_G_identity (m : ℕ) :
    pgf_W m * pgf_den m = pgf_A * pgf_G m := by
  induction m with
  | zero =>
      rw [pgf_W_zero]
      simp only [pgf_den, pgf_G, one_mul, mul_one]
      rw [← pgf_A_add_B]
      ring
  | succ m ih =>
      have hden : (pgf_C + pgf_D * pgf_W m) * pgf_den m = pgf_den (m + 1) := by
        calc
          (pgf_C + pgf_D * pgf_W m) * pgf_den m =
              pgf_C * pgf_den m + pgf_D * (pgf_W m * pgf_den m) := by ring
          _ = pgf_C * pgf_den m + pgf_D * (pgf_A * pgf_G m) := by rw [ih]
          _ =
              pgf_C * pgf_G (m + 1) +
                (pgf_D * pgf_A - pgf_C * pgf_B) * pgf_G m := by
            rw [pgf_den]
            ring
          _ = pgf_C * pgf_G (m + 1) - pgf_G m := by rw [pgf_DA_sub_CB]; ring
          _ = pgf_den (m + 1) := by
            rw [pgf_den, pgf_G_recurrence]
            ring
      have hnum : (pgf_A + pgf_B * pgf_W m) * pgf_den m =
          pgf_A * pgf_G (m + 1) := by
        rw [add_mul, mul_assoc, ih, pgf_den]
        ring
      calc
        pgf_W (m + 1) * pgf_den (m + 1) =
            pgf_W (m + 1) * ((pgf_C + pgf_D * pgf_W m) * pgf_den m) := by
          rw [hden]
        _ = ((pgf_C + pgf_D * pgf_W m) * pgf_W (m + 1)) * pgf_den m := by ring
        _ = (pgf_A + pgf_B * pgf_W m) * pgf_den m := by rw [pgf_W_recurrence]
        _ = pgf_A * pgf_G (m + 1) := hnum

private lemma pgf_A_ne_zero : pgf_A ≠ 0 := by
  have hcoeff : PowerSeries.coeff 1 pgf_A = (Polynomial.X : Polynomial ℤ) - 1 := by
    unfold pgf_A pgf_x
    rw [show 1 = 0 + 1 by omega, PowerSeries.coeff_succ_X_mul]
    simp [pgf_q]
  intro h
  have hc := congrArg (PowerSeries.coeff 1) h
  rw [hcoeff, map_zero] at hc
  have hp := congrArg (fun p : Polynomial ℤ => p.coeff 1) hc
  norm_num [Polynomial.coeff_sub, Polynomial.coeff_X, Polynomial.coeff_one] at hp

private lemma pgf_den_ne_zero (m : ℕ) : pgf_den m ≠ 0 := by
  intro hden
  have h := pgf_W_G_identity m
  rw [hden, mul_zero] at h
  exact (mul_ne_zero pgf_A_ne_zero (pgf_G_ne_zero m)) h.symm

private noncomputable def pgf_r (j : ℕ) : pgfK :=
  pgf_map (pgf_G (j + 1)) / pgf_map (pgf_G j)

/-- In the fraction field the denominator `pgf_den j` is `(r_j - B) * G_j`. -/
private lemma pgf_map_den (j : ℕ) :
    pgf_map (pgf_den j) = (pgf_r j - pgf_map pgf_B) * pgf_map (pgf_G j) := by
  have hg := pgf_map_ne_zero (pgf_G_ne_zero j)
  rw [pgf_r, sub_mul, div_mul_cancel₀ _ hg]
  simp [pgf_map, pgf_den]

private lemma pgf_r_sub_B_ne_zero (j : ℕ) : pgf_r j - pgf_map pgf_B ≠ 0 :=
  left_ne_zero_of_mul (pgf_map_den j ▸ pgf_map_ne_zero (pgf_den_ne_zero j))

private lemma pgf_W_ratio (m : ℕ) :
    pgf_map (pgf_W m) = pgf_map pgf_A / (pgf_r m - pgf_map pgf_B) := by
  rw [eq_div_iff (pgf_r_sub_B_ne_zero m)]
  apply mul_right_cancel₀ (pgf_map_ne_zero (pgf_G_ne_zero m))
  rw [mul_assoc, ← pgf_map_den]
  simpa [pgf_map] using congrArg pgf_map (pgf_W_G_identity m)

/-- The splice of `u` and `v` at `i` is a surjective restricted-growth string over `k + 1` letters
exactly when `u` is one over `k` letters. -/
private lemma pgf_rg_join_iff {n k : ℕ} (i : Fin n) (u : Fin i.val → Fin k)
    (v : Fin (n - 1 - i.val) → Fin (k + 1)) :
    IsSurjectiveRestrictedGrowthString (pgf_joinFirst ⟨i, u, v⟩) ↔
      IsSurjectiveRestrictedGrowthString u := by
  have hocc (c : ℕ) (hc : c ≤ i.val) (a : Fin k) :
      (∃ l : Fin n, l.val < c ∧ pgf_joinFirst ⟨i, u, v⟩ l = a.castSucc) ↔
        ∃ l : Fin i.val, l.val < c ∧ u l = a := by
    constructor
    · rintro ⟨l, hl, h⟩
      refine ⟨⟨l.val, by omega⟩, hl, Fin.castSucc_injective _ ?_⟩
      rw [← h, ← pgf_joinFirst_before i u v]
    · rintro ⟨l, hl, rfl⟩
      exact ⟨⟨l.val, by omega⟩, hl, pgf_joinFirst_before i u v l⟩
  constructor
  · rintro ⟨_, hgrowth⟩
    refine ⟨fun a => ?_, fun j a ha => (hocc j.val j.isLt.le a).1
      (hgrowth ⟨j.val, by omega⟩ a.castSucc ?_)⟩
    · obtain ⟨l, _, hl⟩ := (hocc i.val le_rfl a).1 (hgrowth i a.castSucc (by
        rw [pgf_joinFirst_top]
        exact Fin.castSucc_lt_last a))
      exact ⟨l, hl⟩
    · rw [pgf_joinFirst_before]
      exact ha
  · rintro ⟨hsurj, hgrowth⟩
    have hbefore (a : Fin k) := (hocc i.val le_rfl a).2
      ((hsurj a).imp fun l hl => ⟨l.isLt, hl⟩)
    constructor
    · refine Fin.lastCases ⟨i, pgf_joinFirst_top _⟩ fun a => ?_
      exact (hbefore a).imp fun _ => And.right
    · intro j a ha
      induction a using Fin.lastCases with
      | last => exact absurd ha (Fin.le_last _).not_gt
      | cast a =>
          by_cases hji : j.val < i.val
          · refine (hocc j.val hji.le a).2 (hgrowth ⟨j.val, hji⟩ a ?_)
            rwa [← Fin.val_castSucc (u _), ← pgf_joinFirst_before i u v]
          · obtain ⟨l, hl, hla⟩ := hbefore a
            exact ⟨l, by omega, hla⟩

/-- The empty word is the only surjective restricted-growth string over the empty alphabet. -/
private lemma pgf_PP_zero : pgf_PP 0 = 1 :=
  pgf_S_zero _ fun _ => ⟨fun a => a.elim0, fun j => j.elim0⟩

private noncomputable def pgf_F (j : ℕ) : pgfR :=
  1 + pgf_x * (1 - pgf_q) * pgf_W j + pgf_q * (pgf_W j - 1)

/-- The surjective restricted-growth strings over `k + 1` letters are the splices whose first word
is one over `k` letters, which gives the factor `x * F_{k+1}`. -/
private lemma pgf_PP_next (k : ℕ) :
    pgf_PP (k + 1) = pgf_x * pgf_PP k * pgf_F (k + 1) := by
  have h := pgf_S_succ k (fun _ => IsSurjectiveRestrictedGrowthString)
    (fun _ => IsSurjectiveRestrictedGrowthString) fun _ d => pgf_rg_join_iff d.1 d.2.1 d.2.2
  have hnone : pgf_S k (fun n u => IsSurjectiveRestrictedGrowthString
      (Fin.castSucc ∘ u : Fin n → Fin (k + 1))) = 0 := by
    apply PowerSeries.ext
    intro n
    have (u : Fin n → Fin k) :
        ¬IsSurjectiveRestrictedGrowthString (Fin.castSucc ∘ u : Fin n → Fin (k + 1)) := by
      rintro ⟨hsurj, _⟩
      obtain ⟨j, hj⟩ := hsurj (Fin.last k)
      exact Fin.castSucc_ne_last _ hj
    simp [pgf_S, this]
  have hpos : pgf_S k (fun n u => 0 < n ∧ IsSurjectiveRestrictedGrowthString u) * pgf_L k =
      pgf_PP k * pgf_L k := by
    cases k with
    | zero =>
        have hL : pgf_L 0 = 0 := PowerSeries.ext fun n => by simp [pgf_L, pgf_S]
        rw [hL, mul_zero, mul_zero]
    | succ k =>
        refine congrArg (· * _) (PowerSeries.ext fun n => ?_)
        simp only [pgf_PP, pgf_S, PowerSeries.coeff_mk]
        exact Finset.sum_congr (Finset.filter_congr fun u _ =>
          and_iff_right_of_imp fun hu => (hu.1 0).elim fun j _ => j.pos) fun _ _ => rfl
  rw [hnone, hpos, pgf_L_eq] at h
  change pgf_PP (k + 1) = _ + pgf_x * (pgf_PP k * _ + _) at h
  rw [pgf_F]
  linear_combination h

private lemma pgf_PP_product (k : ℕ) (hk : 1 ≤ k) :
    pgf_PP k = pgf_x ^ k * ∏ j ∈ Finset.Icc 1 k, pgf_F j := by
  induction k, hk using Nat.le_induction with
  | base => simp [pgf_PP_next, pgf_PP_zero]
  | succ k hk ih =>
      rw [pgf_PP_next, ih]
      rw [Finset.prod_Icc_succ_top (by omega)]
      rw [pow_succ]
      ring

private lemma pgf_map_F (j : ℕ) :
    pgf_map (pgf_F j) =
      (1 - pgf_map pgf_q) *
        (1 + pgf_map pgf_x + pgf_map pgf_x ^ 2 * (1 - pgf_map pgf_q) - pgf_r j) /
        (1 + pgf_map pgf_x * (1 - pgf_map pgf_q) - pgf_r j) := by
  have hd := pgf_r_sub_B_ne_zero j
  have hB : pgf_map pgf_B = 1 + pgf_map pgf_x * (1 - pgf_map pgf_q) := by
    unfold pgf_B pgf_map
    simp only [map_sub, map_one, map_mul]
    ring
  have hd' : 1 + pgf_map pgf_x * (1 - pgf_map pgf_q) - pgf_r j ≠ 0 := by
    rw [← hB]
    exact sub_ne_zero.mpr (Ne.symm (sub_ne_zero.mp hd))
  have hW := pgf_W_ratio j
  have hA : pgf_map pgf_A = pgf_map pgf_x * (pgf_map pgf_q - 1) := by
    unfold pgf_A pgf_map
    simp only [map_mul, map_sub, map_one]
  unfold pgf_F
  change algebraMap pgfR pgfK
      (1 + pgf_x * (1 - pgf_q) * pgf_W j + pgf_q * (pgf_W j - 1)) = _
  simp only [map_add, map_mul, map_sub, map_one]
  unfold pgf_map at hW hA hB hd hd' ⊢
  rw [hW]
  rw [hA]
  field_simp [hd, hd']
  rw [hB]
  ring

private lemma pgf_r_eq_U (j : ℕ) :
    pgf_r j =
      (pgf_U (j : ℤ) - pgf_U ((j : ℤ) - 1)) /
        (pgf_U ((j : ℤ) - 1) - pgf_U ((j : ℤ) - 2)) := by
  unfold pgf_r
  rw [pgf_G_eq_U_diff, pgf_G_eq_U_diff]
  have h0 : ((j + 1 : ℕ) : ℤ) - 1 = (j : ℤ) := by omega
  have h1 : ((j + 1 : ℕ) : ℤ) - 2 = (j : ℤ) - 1 := by omega
  rw [h0, h1]

private lemma pgf_map_PP_closed (k : ℕ) (hk : 1 ≤ k) :
    pgf_map (pgf_PP k) =
      pgf_map pgf_x ^ k * (1 - pgf_map pgf_q) ^ k * ∏ j ∈ Finset.Icc 1 k,
        (1 + pgf_map pgf_x + pgf_map pgf_x ^ 2 * (1 - pgf_map pgf_q) -
          (pgf_U (j : ℤ) - pgf_U ((j : ℤ) - 1)) /
            (pgf_U ((j : ℤ) - 1) - pgf_U ((j : ℤ) - 2))) /
        (1 + pgf_map pgf_x * (1 - pgf_map pgf_q) -
          (pgf_U (j : ℤ) - pgf_U ((j : ℤ) - 1)) /
            (pgf_U ((j : ℤ) - 1) - pgf_U ((j : ℤ) - 2))) := by
  calc
    pgf_map (pgf_PP k) = pgf_map
        (pgf_x ^ k * ∏ j ∈ Finset.Icc 1 k, pgf_F j) := by rw [pgf_PP_product k hk]
    _ = pgf_map pgf_x ^ k * ∏ j ∈ Finset.Icc 1 k, pgf_map (pgf_F j) := by
      unfold pgf_map
      rw [map_mul, map_pow, map_prod]
    _ = _ := by
      simp_rw [pgf_map_F, pgf_r_eq_U]
      simp_rw [mul_div_assoc]
      rw [Finset.prod_mul_distrib, Finset.prod_const, Nat.card_Icc]
      have hcard : k + 1 - 1 = k := by omega
      rw [hcard]
      ring

/--
**Peak generating function for set partitions.** Let $k \ge 1$. Work in the fraction field of
the ring $\mathbb{Z}[q][[x]]$ of power series in $x$ with coefficients in $\mathbb{Z}[q]$. For
a word $w = w_0 \cdots w_{n-1}$, let $\mathrm{pk}(w)$ be the number of positions $a$ with
$a + 2 < n$ and $w_a < w_{a+1} > w_{a+2}$, and let $W_{n,k}$ be the set of surjective
restricted-growth strings of length $n$ with letters in $\{0, \dots, k-1\}$. Let
$t = 1 + x^2 (1-q)/2$, let $U_m = U_m(t)$ for $m \in \mathbb{Z}$, where $U_m$ is the Chebyshev
polynomial of the second kind extended to negative indices by its recurrence (so $U_{-1} = 0$
and $U_{-2} = -1$), and let $R_j = (U_j - U_{j-1})/(U_{j-1} - U_{j-2})$. Then
$$\sum_{n \ge 0} \sum_{w \in W_{n,k}} q^{\mathrm{pk}(w)} x^n = x^k (1-q)^k \prod_{j=1}^{k}
\frac{1 + x + x^2 (1-q) - R_j}{1 + x (1-q) - R_j}.$$

Set partitions of $\{1, \dots, n\}$ with $k$ blocks are encoded by the strings in $W_{n,k}$, and
$\mathrm{pk}(w)$ counts the peaks of the encoded partition. Division is total in the fraction
field, so the statement carries no nonvanishing hypotheses.

Proves `Wanted` entry `peak_generating_function_set_partitions`.

Proof: Following Mansour and Shattuck, Lemmas 2.1, 2.2, and 2.6 and Theorem 2.7,
the proof combines first-occurrence decompositions with the Chebyshev recurrence.

Source: Toufik Mansour and Mark Shattuck, "Counting Peaks and Valleys in
a Partition of a Set," Journal of Integer Sequences 13 (2010),
Article 10.6.8, Theorem (label th_peak_part), lines 313–317,
<https://cs.uwaterloo.ca/journals/JIS/VOL13/Shattuck/shattuck3.tex>.
-/
public theorem peak_generating_function_set_partitions
    (k : ℕ) (hk : 1 ≤ k)
    (t x q : FractionRing (PowerSeries (Polynomial ℤ)))
    (hx : x = algebraMap (PowerSeries (Polynomial ℤ))
      (FractionRing (PowerSeries (Polynomial ℤ))) PowerSeries.X)
    (hq : q = algebraMap (PowerSeries (Polynomial ℤ))
      (FractionRing (PowerSeries (Polynomial ℤ))) (PowerSeries.C Polynomial.X))
    (ht : t = 1 + x ^ 2 * (1 - q) / 2) :
    let U : ℤ → FractionRing (PowerSeries (Polynomial ℤ)) := fun m =>
      (Polynomial.Chebyshev.U (FractionRing (PowerSeries (Polynomial ℤ))) m).eval t
    algebraMap (PowerSeries (Polynomial ℤ))
      (FractionRing (PowerSeries (Polynomial ℤ)))
      (PowerSeries.mk (fun n => ∑ w ∈ Finset.univ.filter
        (fun w : Fin n → Fin k => IsSurjectiveRestrictedGrowthString w),
        Polynomial.X ^ (Finset.filter
          (fun s : Fin n × Fin n × Fin n =>
            s.1.val + 1 = s.2.1.val ∧ s.2.1.val + 1 = s.2.2.val ∧
            w s.1 < w s.2.1 ∧ w s.2.2 < w s.2.1) Finset.univ).card)) =
    x ^ k * (1 - q) ^ k * ∏ j ∈ Finset.Icc 1 k,
      (1 + x + x ^ 2 * (1 - q) -
        (U (j : ℤ) - U ((j : ℤ) - 1)) / (U ((j : ℤ) - 1) - U ((j : ℤ) - 2))) /
      (1 + x * (1 - q) -
        (U (j : ℤ) - U ((j : ℤ) - 1)) / (U ((j : ℤ) - 1) - U ((j : ℤ) - 2))) := by
  dsimp only
  subst x
  subst q
  subst t
  change pgf_map (pgf_PP k) = _
  simpa [pgf_map, pgf_x, pgf_q, pgf_t, pgf_U] using pgf_map_PP_closed k hk

end MetaMathlibExt
