/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Finset.Sort
public import MathlibExt.Combinatorics.Enumerative.MeteredParkingFunctions
import Mathlib.Data.Fintype.Powerset
import MathlibExt.Combinatorics.Enumerative.PollakPartialParkingFunctions

/-!
# Counting parking-function shuffles

For $1 \le m \le n$ and $1 \le k \le n$, the $(m,n)$-parking-function shuffles with
parameter $k$ are counted by choosing the positions of their high letters and then choosing
one parking word on each side of the gap. Either word may be empty. For an admissible first
preference $1 \le j \le n$, partitioning the tails by their maximum admissible head gives the
first-entry count.

## References

* Spencer Daugherty, Pamela E. Harris, Ian Klein, and Matt McClinton, *Metered Parking Functions*,
  INTEGERS 25 (2025), Article A73, pp. 1–37, Definition 5 (p. 20), Theorem 3 (pp. 20–22),
  Lemma 4 (p. 22) and Corollary 6 (pp. 22–23),
  https://math.colgate.edu/~integers/z73/z73.pdf.
* Persi Diaconis and Angela Hicks, *Probabilizing parking functions*, Advances in Applied
  Mathematics 89 (2017), pp. 125–155, p. 129 (the square parking shuffle).
* Richard Kenyon and Mei Yin, *Parking Functions: From Combinatorics to Probability*, Methodology
  and Computing in Applied Probability 25 (2023), Article 32, pp. 1–30, Section 2 (partial
  parking functions and their count).
-/

namespace MetaMathlibExt

open Finset

private theorem card_filter_restrict {a b : ℕ} (s : Finset (Fin b)) (e : Fin a ≃ ↥s)
    (p : Fin b → Prop) [DecidablePred p] (hp : ∀ i, p i → i ∈ s) :
    (univ.filter fun i => p (e i)).card = (univ.filter p).card := by
  refine card_nbij (fun i => (e i).val) ?_ ?_ ?_
  · intro i hi
    simpa only [mem_coe, mem_filter, mem_univ, true_and] using hi
  · intro i _ j _ h
    exact e.injective (Subtype.ext h)
  · intro i hi
    have hpi : p i := by simpa only [mem_coe, mem_filter, mem_univ, true_and] using hi
    obtain ⟨j, hj⟩ := e.surjective ⟨i, hp i hpi⟩
    have hv : (e j).val = i := congrArg Subtype.val hj
    exact ⟨j, mem_filter.mpr ⟨mem_univ _, hv.symm ▸ hpi⟩, hv⟩

/-- **Parking shuffles split into two parking words.** Let `0 < k ≤ n` and let `π` be a word of
length `m'` in the letters `Fin n`. Let `s` be a set of `n - k` positions of `π`, enumerated by
`eh`, with complement enumerated by `el`. If the letter of `π` at the `i`th position outside `s`
is `a i` and the letter at the `i`th position in `s` is `k + b i`, then `π` is a parking shuffle
with parameter `k` exactly when `a` is a partial parking function of length `m' - (n - k)` on
`k - 1` spots and `b` is a parking function of length `n - k`. -/
public theorem isParkingShuffle_iff_parts {m' n k : ℕ} (hk : 0 < k) (hkn : k ≤ n)
    {s : Finset (Fin m')} (hs : s.card = n - k)
    (el : Fin (m' - (n - k)) ≃ ↥(sᶜ : Finset (Fin m'))) (eh : Fin (n - k) ≃ ↥s)
    (π : Fin m' → Fin n) (a : Fin (m' - (n - k)) → Fin (k - 1))
    (b : Fin (n - k) → Fin (n - k))
    (ha : ∀ i, (π (el i)).val = (a i).val) (hb : ∀ i, (π (eh i)).val = k + (b i).val) :
    IsParkingShuffle m' n k π ↔
      IsPartialParkingFunction (m' - (n - k)) (k - 1) a ∧ IsParkingFunction (n - k) b := by
  have high : ∀ i, i ∈ s ↔ k ≤ (π i).val := by
    intro i
    by_cases hi : i ∈ s
    · obtain ⟨j, hj⟩ := eh.surjective ⟨i, hi⟩
      have h := hb j
      rw [hj] at h
      simp [hi, h]
    · obtain ⟨j, hj⟩ := el.surjective ⟨i, mem_compl.mpr hi⟩
      have h := ha j
      rw [hj] at h
      have := (a j).isLt
      simp [hi, h, show ¬ k ≤ (a j).val by omega]
  have low : ∀ i, i ∈ (sᶜ : Finset (Fin m')) ↔ (π i).val < k - 1 := by
    intro i
    by_cases hi : i ∈ s
    · have := (high i).mp hi
      simp [hi, show ¬ (π i).val < k - 1 by omega]
    · obtain ⟨j, hj⟩ := el.surjective ⟨i, mem_compl.mpr hi⟩
      have h := ha j
      rw [hj] at h
      simp [hi, h, (a j).isLt]
  have gap (i : Fin m') : (π i).val + 1 ≠ k := by
    by_cases hi : i ∈ s
    · have := (high i).mp hi
      omega
    · have := (low i).mp (mem_compl.mpr hi)
      omega
  have highs : univ.filter (fun i => k < (π i).val + 1) = s := by
    ext i
    simp only [mem_filter, mem_univ, true_and, high]
    omega
  have lows : univ.filter (fun i => (π i).val + 1 < k) = sᶜ := by
    ext i
    simp only [mem_filter, mem_univ, true_and, low]
    omega
  have lo_count (j : Fin (k - 1)) :
      (univ.filter fun i => j ≤ a i).card =
        (univ.filter fun i => j.val ≤ (π i).val ∧ (π i).val < k - 1).card := by
    have h := card_filter_restrict _ el (fun i => j.val ≤ (π i).val ∧ (π i).val < k - 1)
      (fun i hi => (low i).mpr hi.2)
    simpa only [ha, (a _).isLt, and_true, Fin.le_def] using h
  have hi_count (j : Fin (n - k)) :
      (univ.filter fun i => j ≤ b i).card =
        (univ.filter fun i => k + j.val ≤ (π i).val).card := by
    have h := card_filter_restrict _ eh (fun i => k + j.val ≤ (π i).val)
      (fun i hi => (high i).mpr (by omega))
    simpa only [hb, Nat.add_le_add_iff_left, Fin.le_def] using h
  have hlo : (sᶜ : Finset (Fin m')).card = m' + 1 + k - n - 1 := by
    rw [card_compl, Fintype.card_fin, hs]
    omega
  unfold IsParkingShuffle IsPartialParkingFunction
  rw [isParkingFunction_iff_card_filter_ge, highs, lows, hs, hlo]
  constructor
  · rintro ⟨_, _, _, hl, hh⟩
    refine ⟨fun j => ?_, fun j => ?_⟩
    · rw [lo_count]
      exact hl _ j.isLt
    · rw [hi_count, Nat.sub_sub]
      exact hh _ (mem_Ico.mpr ⟨by omega, by have := j.isLt; omega⟩)
  · rintro ⟨hl, hh⟩
    refine ⟨gap, rfl, rfl, fun j hj => ?_, fun j hj => ?_⟩
    · exact (lo_count ⟨j, hj⟩).symm ▸ hl ⟨j, hj⟩
    · obtain ⟨hj₁, hj₂⟩ := mem_Ico.mp hj
      let l : Fin (n - k) := ⟨j - k, by omega⟩
      have h := hh l
      rw [hi_count] at h
      have h₁ : k + l.val = j := by dsimp [l]; omega
      have h₂ : n - k - l.val = n - j := by dsimp [l]; omega
      rwa [h₁, h₂] at h

/-- **Parking shuffle from its parts.** Let $k \le n$, let $s$ be a set of $n - k$ positions in a
word of length $m'$, let $a$ be a word of length $m' - (n - k)$ over the letters
$\{0, \dots, k - 2\}$ and let $b$ be a word of length $n - k$ over the letters
$\{0, \dots, n - k - 1\}$. The joined word has length $m'$ over the letters $\{0, \dots, n - 1\}$:
its letter at the $j$-th position of $s$ is $k + b_j$ and its letter at the $j$-th position outside
$s$ is $a_j$, positions taken in increasing order and counted from $0$. -/
@[expose]
public def parkingShuffleJoin {m' n k : ℕ} (hkn : k ≤ n)
    (s : {s : Finset (Fin m') // s.card = n - k})
    (a : Fin (m' - (n - k)) → Fin (k - 1))
    (b : Fin (n - k) → Fin (n - k)) (i : Fin m') : Fin n :=
  let el : Fin (m' - (n - k)) ≃ ↥(s.valᶜ : Finset (Fin m')) :=
    have hc : (s.valᶜ : Finset (Fin m')).card = m' - (n - k) := by
      rw [card_compl, Fintype.card_fin, s.property]
    ((s.valᶜ : Finset (Fin m')).orderIsoOfFin hc).toEquiv
  let eh : Fin (n - k) ≃ ↥s.val := (s.val.orderIsoOfFin s.property).toEquiv
  if hi : i ∈ s.val then
    ⟨k + (b (eh.symm ⟨i, hi⟩)).val, by
      have := (b (eh.symm ⟨i, hi⟩)).isLt
      omega⟩
  else
    ⟨(a (el.symm ⟨i, mem_compl.mpr hi⟩)).val, by
      have := (a (el.symm ⟨i, mem_compl.mpr hi⟩)).isLt
      omega⟩

/-- **Parking shuffles split into positions and two parking words.** Let $0 < k \le n$. The
parking shuffles $\pi$ of length $m'$ over the letters $\{0, \dots, n - 1\}$ with parameter $k$
correspond bijectively to the triples $(s, a, b)$ of a set $s$ of $n - k$ positions, a partial
parking function $a$ of length $m' - (n - k)$ on $k - 1$ spots and a parking function $b$ of length
$n - k$: the set $s$ holds the positions of the letters at least $k$. The inverse map puts $k + b_j$
at the $j$-th position of $s$ and $a_j$ at the $j$-th position outside $s$, positions taken in
increasing order and counted from $0$. -/
public noncomputable def parkingShuffleEquiv {m' n k : ℕ} (hk : 0 < k) (hkn : k ≤ n) :
    {π : Fin m' → Fin n // IsParkingShuffle m' n k π} ≃
      {s : Finset (Fin m') // s.card = n - k} ×
        ({a : Fin (m' - (n - k)) → Fin (k - 1) // IsPartialParkingFunction _ _ a} ×
          {b : Fin (n - k) → Fin (n - k) // IsParkingFunction _ b}) := by
  classical
  let S := {s : Finset (Fin m') // s.card = n - k}
  let A := {a : Fin (m' - (n - k)) → Fin (k - 1) // IsPartialParkingFunction _ _ a}
  let B := {b : Fin (n - k) → Fin (n - k) // IsParkingFunction _ b}
  let el (s : S) : Fin (m' - (n - k)) ≃ ↥(s.valᶜ : Finset (Fin m')) :=
    have hc : (s.valᶜ : Finset (Fin m')).card = m' - (n - k) := by
      rw [card_compl, Fintype.card_fin, s.property]
    ((s.valᶜ : Finset (Fin m')).orderIsoOfFin hc).toEquiv
  let eh (s : S) : Fin (n - k) ≃ ↥s.val := (s.val.orderIsoOfFin s.property).toEquiv
  have join_low (s : S) (a : Fin (m' - (n - k)) → Fin (k - 1))
      (b : Fin (n - k) → Fin (n - k)) (i : Fin (m' - (n - k))) :
      (parkingShuffleJoin hkn s a b (el s i)).val = (a i).val := by
    have hi := mem_compl.mp (el s i).property
    simp only [parkingShuffleJoin, dite_eq_right hi]
    change (a ((el s).symm (el s i))).val = _
    rw [Equiv.symm_apply_apply]
  have join_high (s : S) (a : Fin (m' - (n - k)) → Fin (k - 1))
      (b : Fin (n - k) → Fin (n - k)) (i : Fin (n - k)) :
      (parkingShuffleJoin hkn s a b (eh s i)).val = k + (b i).val := by
    simp only [parkingShuffleJoin, dite_eq_left (eh s i).property]
    change k + (b ((eh s).symm (eh s i))).val = _
    rw [Equiv.symm_apply_apply]
  let assemble (v : S × (A × B)) : {π : Fin m' → Fin n // IsParkingShuffle m' n k π} :=
    ⟨parkingShuffleJoin hkn v.1 v.2.1 v.2.2,
      (isParkingShuffle_iff_parts hk hkn v.1.property (el v.1) (eh v.1) _ _ _
        (join_low v.1 _ _) (join_high v.1 _ _)).mpr ⟨v.2.1.property, v.2.2.property⟩⟩
  have high_indices (v : S × (A × B)) : univ.filter (fun i => k ≤ ((assemble v).val i).val) =
      v.1.val := by
    ext i
    change (i ∈ univ.filter fun j => k ≤ (parkingShuffleJoin hkn v.1 v.2.1 v.2.2 j).val) ↔ _
    simp only [mem_filter, mem_univ, true_and, parkingShuffleJoin]
    split <;> rename_i hi
    · simp [hi]
    · have := (v.2.1.val ((el v.1).symm ⟨i, mem_compl.mpr hi⟩)).isLt
      exact iff_of_false (by dsimp; omega) hi
  refine (Equiv.ofBijective assemble ⟨?_, ?_⟩).symm
  · rintro ⟨s, a, b⟩ ⟨s', a', b'⟩ h
    have heq : s = s' := Subtype.ext ((high_indices ⟨s, a, b⟩).symm.trans
      ((congrArg (fun v => univ.filter fun i => k ≤ (v.val i).val) h).trans
        (high_indices ⟨s', a', b'⟩)))
    subst s'
    have hal : a = a' := by
      apply Subtype.ext
      funext i
      apply Fin.ext
      exact (join_low s a b i).symm.trans ((congrArg (fun v => (v.val (el s i)).val) h).trans
        (join_low s a' b' i))
    have hbh : b = b' := by
      apply Subtype.ext
      funext i
      apply Fin.ext
      exact Nat.add_left_cancel ((join_high s a b i).symm.trans
        ((congrArg (fun v => (v.val (eh s i)).val) h).trans (join_high s a' b' i)))
    rw [hal, hbh]
  · rintro ⟨π, hπ⟩
    have hshape := hπ
    unfold IsParkingShuffle at hshape
    obtain ⟨hgap, _, hcard, _, _⟩ := hshape
    let s : S := ⟨univ.filter fun i => k ≤ (π i).val, by
      convert hcard using 2
      ext i
      simp only [mem_filter, mem_univ, true_and]
      omega⟩
    have mem_high (i : Fin (n - k)) : k ≤ (π (eh s i)).val :=
      (mem_filter.mp (eh s i).property).2
    have mem_low (i : Fin (m' - (n - k))) : (π (el s i)).val < k - 1 := by
      have hl := mem_compl.mp (el s i).property
      change ¬ (el s i).val ∈ univ.filter (fun i => k ≤ (π i).val) at hl
      simp only [mem_filter, mem_univ, true_and] at hl
      have := hgap (el s i)
      omega
    let a (i : Fin (m' - (n - k))) : Fin (k - 1) := ⟨(π (el s i)).val, mem_low i⟩
    let b (i : Fin (n - k)) : Fin (n - k) := ⟨(π (eh s i)).val - k, by
      have hlt := (π (eh s i)).isLt
      change (π (eh s i)).val < n at hlt
      have := mem_high i
      omega⟩
    have hb (i : Fin (n - k)) : (π (eh s i)).val = k + (b i).val := by
      dsimp [b]
      have := mem_high i
      omega
    have hparts :=
      (isParkingShuffle_iff_parts hk hkn s.property (el s) (eh s) π a b (fun _ => rfl) hb).mp hπ
    refine ⟨⟨s, ⟨a, hparts.1⟩, ⟨b, hparts.2⟩⟩, Subtype.ext ?_⟩
    funext i
    by_cases hi : i ∈ s.val
    · obtain ⟨j, hj⟩ := (eh s).surjective ⟨i, hi⟩
      have hji := congrArg Subtype.val hj
      change ((eh s j).val : Fin m') = i at hji
      rw [← hji]
      apply Fin.ext
      exact (join_high s a b j).trans (hb j).symm
    · obtain ⟨j, hj⟩ := (el s).surjective ⟨i, mem_compl.mpr hi⟩
      have hji := congrArg Subtype.val hj
      change ((el s j).val : Fin m') = i at hji
      rw [← hji]
      exact Fin.ext (join_low s a b j)

/-- **The parking-shuffle decomposition inverts by joining the parts.** The parking shuffle
assigned to a triple $(s, a, b)$ of parts is the word with $k + b_j$ at the $j$-th position of $s$
and $a_j$ at the $j$-th position outside $s$, positions taken in increasing order and counted
from $0$. -/
public theorem parkingShuffleEquiv_symm_apply_coe {m' n k : ℕ} (hk : 0 < k) (hkn : k ≤ n)
    (s : {s : Finset (Fin m') // s.card = n - k})
    (a : {a : Fin (m' - (n - k)) → Fin (k - 1) // IsPartialParkingFunction _ _ a})
    (b : {b : Fin (n - k) → Fin (n - k) // IsParkingFunction _ b}) :
    ((parkingShuffleEquiv hk hkn).symm ⟨s, a, b⟩ : Fin m' → Fin n) =
      parkingShuffleJoin hkn s a b := by
  unfold parkingShuffleEquiv
  rfl

private theorem card_partial (s t : ℕ) (hst : s ≤ t) :
    Fintype.card {f : Fin s → Fin t // IsPartialParkingFunction s t f} =
      if s = 0 then 1 else (t + 1 - s) * (t + 1) ^ (s - 1) := by
  by_cases hs : s = 0
  · subst s
    have h : IsPartialParkingFunction 0 t Fin.elim0 := by intro j; simp
    let : Unique {f : Fin 0 → Fin t // IsPartialParkingFunction 0 t f} :=
      ⟨⟨⟨Fin.elim0, h⟩⟩, fun f => Subtype.ext (funext fun i => i.elim0)⟩
    exact (Fintype.card_unique
      (α := {f : Fin 0 → Fin t // IsPartialParkingFunction 0 t f})).trans
        (ite_eq_left (show (0 : ℕ) = 0 from rfl)).symm
  · rw [ite_eq_right hs, ← Nat.card_eq_fintype_card]
    exact PollakPartialParking.pollak_partial_parking_functions_card s t (Nat.pos_of_ne_zero hs) hst

/-- **Number of parking functions.** There are `(r + 1) ^ (r - 1)` parking functions of
length `r`. -/
public theorem card_isParkingFunction (r : ℕ) :
    Fintype.card {f : Fin r → Fin r // IsParkingFunction r f} = (r + 1) ^ (r - 1) := by
  change Fintype.card {f : Fin r → Fin r // IsPartialParkingFunction r r f} = _
  rw [card_partial r r le_rfl, Nat.add_sub_cancel_left, one_mul]
  split <;> rename_i hr
  · simp [hr]
  · rfl

/-- **Number of parking-function shuffles.** Let $1 \le m \le n$ and $1 \le k \le n$, and write
$\mathrm{Sh}_m(k - 1, n - k)$ for the set of $(m, n)$-parking-function shuffles with parameter
$k$, words of length $m - 1$ with entries in $\{0, \dots, n-1\}$. Then
$|\mathrm{Sh}_m(k - 1, n - k)|$ equals $\binom{m-1}{n-k}(n-m+1)\,k^{m-n+k-2}(n-k+1)^{n-k-1}$
if $k > n - m + 1$, equals $m^{m-2}$ if $k = n - m + 1$, and equals $0$ if $k < n - m + 1$.
The exponent $-1$ occurs only on the base $1$ (at $k = n$, and at $m = 1$), and $1^{-1} = 1$.

Source: Spencer Daugherty, Pamela E. Harris, Ian Klein, and Matt McClinton, *Metered Parking
Functions*, INTEGERS 25 (2025), Article A73, Lemma 4 (`integers-2025-A73-lem-4`). -/
public theorem isParkingShuffle_card {m' n k : ℕ} (hmn : m' + 1 ≤ n)
    (hk : k ∈ Finset.Icc 1 n) :
    (Finset.univ.filter fun π : Fin m' → Fin n => IsParkingShuffle m' n k π).card =
      if n - (m' + 1) + 1 < k then
        m'.choose (n - k) * (n - (m' + 1) + 1) * k ^ (m' + 1 + k - n - 2) *
          (n - k + 1) ^ (n - k - 1)
      else if k = n - (m' + 1) + 1 then (m' + 1) ^ (m' + 1 - 2)
      else 0 := by
  classical
  obtain ⟨hkpos, hkn⟩ := mem_Icc.mp hk
  have hpos : 0 < k := hkpos
  have hbase : n - (m' + 1) + 1 = n - m' := by omega
  have hcount : (univ.filter fun π : Fin m' → Fin n => IsParkingShuffle m' n k π).card =
      m'.choose (n - k) *
        (Fintype.card {a : Fin (m' - (n - k)) → Fin (k - 1) // IsPartialParkingFunction _ _ a} *
          (n - k + 1) ^ (n - k - 1)) := by
    rw [← Fintype.card_subtype, Fintype.card_congr (parkingShuffleEquiv hpos hkn),
      Fintype.card_prod, Fintype.card_prod, Fintype.card_finset_len, Fintype.card_fin,
      card_isParkingFunction]
  rw [hcount, card_partial _ _ (by omega)]
  rcases lt_trichotomy (n - (m' + 1) + 1) k with hlt | heq | hgt
  · rw [ite_eq_left hlt, ite_eq_right (show m' - (n - k) ≠ 0 by omega)]
    have h₁ : k - 1 + 1 - (m' - (n - k)) = n - (m' + 1) + 1 := by omega
    have h₂ : m' - (n - k) - 1 = m' + 1 + k - n - 2 := by omega
    rw [h₁, show k - 1 + 1 = k by omega, h₂]
    simp only [mul_assoc]
  · rw [ite_eq_right (show ¬ n - (m' + 1) + 1 < k by omega), ite_eq_left heq.symm,
      ite_eq_left (show m' - (n - k) = 0 by omega), one_mul,
      show n - k = m' by omega, Nat.choose_self, one_mul, show m' + 1 - 2 = m' - 1 by omega]
  · rw [ite_eq_right (show ¬ n - (m' + 1) + 1 < k by omega),
      ite_eq_right (show k ≠ n - (m' + 1) + 1 by omega),
      Nat.choose_eq_zero_of_lt (by omega), zero_mul]

-- A nonempty set of admissible heads is the initial interval ending at its maximum.
private theorem admissible_heads_interval {r n : ℕ} (π : Fin r → Fin n) (a : Fin n)
    (ha : IsPartialParkingFunction (r + 1) n (Fin.cons a π)) :
    ∃ k ∈ Icc (a.val + 1) n,
      (univ.filter fun b : Fin n => IsPartialParkingFunction (r + 1) n (Fin.cons b π)) =
        univ.filter (fun b : Fin n => b.val < k) := by
  let s := univ.filter fun b : Fin n => IsPartialParkingFunction (r + 1) n (Fin.cons b π)
  have ham : a ∈ s := mem_filter_univ _ |>.mpr ha
  let b := s.max' ⟨a, ham⟩
  have hbm : b ∈ s := max'_mem _ _
  have hb : IsPartialParkingFunction (r + 1) n (Fin.cons b π) := (mem_filter.mp hbm).2
  have hab : a ≤ b := le_max' s a ham
  refine ⟨b.val + 1, mem_Icc.mpr ⟨Nat.succ_le_succ hab, b.isLt⟩, ?_⟩
  change s = _
  ext c
  simp only [mem_filter_univ]
  constructor
  · intro hc
    exact Nat.lt_succ_of_le (le_max' s c hc)
  · intro hc
    have hcb : c ≤ b := Nat.le_of_lt_succ hc
    apply (mem_filter_univ _).mpr
    rw [isPartialParkingFunction_cons_iff]
    intro t
    have ht := (isPartialParkingFunction_cons_iff b π).mp hb t
    refine le_trans (Nat.add_le_add_right ?_ _) ht
    by_cases htc : t ≤ c
    · simp [htc, le_trans htc hcb]
    · simp [htc]

private theorem card_fixed_head_eq_sum_shuffles {r n : ℕ} (hrn : r + 1 ≤ n) (a : Fin n) :
    (univ.filter fun f : Fin (r + 1) → Fin n =>
      IsPartialParkingFunction (r + 1) n f ∧ f 0 = a).card =
      ∑ k ∈ Icc (a.val + 1) n,
        (univ.filter fun π : Fin r → Fin n => IsParkingShuffle r n k π).card := by
  let tails := univ.filter fun π : Fin r → Fin n =>
    IsPartialParkingFunction (r + 1) n (Fin.cons a π)
  let shuffles (k : ℕ) := univ.filter fun π : Fin r → Fin n => IsParkingShuffle r n k π
  have hhead : tails.card = (univ.filter fun f : Fin (r + 1) → Fin n =>
      IsPartialParkingFunction (r + 1) n f ∧ f 0 = a).card := by
    refine card_nbij (fun π : Fin r → Fin n => Fin.cons a π) ?_ ?_ ?_
    · intro π hπ
      exact (mem_filter_univ _).mpr ⟨(mem_filter.mp hπ).2, Fin.cons_zero _ _⟩
    · intro π _ σ _ h
      simpa only [Fin.tail_cons] using congrArg Fin.tail h
    · intro f hf
      obtain ⟨hpf, ha⟩ := (mem_filter.mp hf).2
      have he : Fin.cons a (Fin.tail f) = f := by rw [← ha, Fin.cons_self_tail]
      exact ⟨Fin.tail f, (mem_filter_univ _).mpr (he ▸ hpf), he⟩
  have hchar (π : Fin r → Fin n) {k : ℕ} (hk : k ∈ Icc (a.val + 1) n) :
      π ∈ shuffles k ↔
        (univ.filter fun b : Fin n => IsPartialParkingFunction (r + 1) n (Fin.cons b π)) =
          univ.filter (fun b : Fin n => b.val < k) :=
    (mem_filter_univ _).trans
      (firstEntrySet_eq_iff_isParkingShuffle hrn
        (mem_Icc.mpr ⟨by have := (mem_Icc.mp hk).1; omega, (mem_Icc.mp hk).2⟩) π).symm
  have hunion : (Icc (a.val + 1) n).biUnion shuffles = tails := by
    ext π
    rw [mem_biUnion]
    constructor
    · rintro ⟨k, hk, hπ⟩
      apply (mem_filter_univ _).mpr
      apply (mem_filter_univ a).mp
      rw [(hchar π hk).mp hπ]
      exact (mem_filter_univ _).mpr (mem_Icc.mp hk).1
    · intro hπ
      obtain ⟨k, hk, he⟩ := admissible_heads_interval π a (mem_filter.mp hπ).2
      exact ⟨k, hk, (hchar π hk).mpr he⟩
  have hdisj : (↑(Icc (a.val + 1) n) : Set ℕ).PairwiseDisjoint shuffles := by
    intro k hk l hl hne
    change Disjoint (shuffles k) (shuffles l)
    rw [disjoint_left]
    intro π hπk hπl
    have he := ((hchar π hk).mp hπk).symm.trans ((hchar π hl).mp hπl)
    have hkn := (mem_Icc.mp hk).2
    have hln := (mem_Icc.mp hl).2
    rcases lt_or_gt_of_ne hne with h | h
    · let b : Fin n := ⟨k, by omega⟩
      have hb : b ∈ univ.filter (fun c : Fin n => c.val < l) := (mem_filter_univ _).mpr h
      rw [← he] at hb
      exact (lt_irrefl k) (mem_filter.mp hb).2
    · let b : Fin n := ⟨l, by omega⟩
      have hb : b ∈ univ.filter (fun c : Fin n => c.val < k) := (mem_filter_univ _).mpr h
      rw [he] at hb
      exact (lt_irrefl l) (mem_filter.mp hb).2
  rw [← hhead, ← hunion, card_biUnion hdisj]

/-- **Parking functions with a given first entry.** Let $1 \le m \le n$ and $1 \le j \le n$, and
number the spots $1, \dots, n$. Write
$$S(i) = \binom{m-1}{n-i} (n-m+1)\, i^{i+m-n-2} (n-i+1)^{n-i-1}.$$
If $j > n - m + 1$, the number of partial parking functions with $m$ cars and $n$ spots
(classical $(m, n)$-parking functions) whose first entry is $a_1 = j$ is $\sum_{i=j}^{n} S(i)$;
if $j \le n - m + 1$, it is $m^{m-2} + \sum_{i=n-m+2}^{n} S(i)$. Exponents are natural numbers
with truncated subtraction; the only affected powers are $1^{-1}$, at $i = n$ and at $m = 1$,
which equal the truncated $1^0$.

The text prints the factor $n - m + 1$ as $n - m - 1$, which is false ($m = n = 2$, $j = 1$: two
parking functions, formula $0$); the factor $n - m + 1$ is the one in the source's Lemma 4
($|\mathrm{Sh}_m(k-1, n-k)|$), from which the source derives this corollary, and it matches
exact counts.

Source: Spencer Daugherty, Pamela E. Harris, Ian Klein, and Matt McClinton, *Metered Parking
Functions*, INTEGERS 25 (2025), Article A73, Corollary 6 (`integers-2025-A73-cor-6`). -/
public theorem parkingFunction_first_entry_card {m n j : ℕ} (hm : 0 < m) (hmn : m ≤ n)
    (hj : j ∈ Finset.Icc 1 n) :
    (Finset.univ.filter fun f : Fin m → Fin n =>
        IsPartialParkingFunction m n f ∧ (f ⟨0, hm⟩ : ℕ) + 1 = j).card =
      if n - m + 1 < j then
        ∑ i ∈ Finset.Icc j n, (m - 1).choose (n - i) * (n - m + 1) * i ^ (i + m - n - 2) *
          (n - i + 1) ^ (n - i - 1)
      else
        m ^ (m - 2) + ∑ i ∈ Finset.Icc (n - m + 2) n, (m - 1).choose (n - i) * (n - m + 1) *
          i ^ (i + m - n - 2) * (n - i + 1) ^ (n - i - 1) := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  obtain ⟨hj₁, hj₂⟩ := mem_Icc.mp hj
  let a : Fin n := ⟨j - 1, by omega⟩
  have ha : a.val + 1 = j := by dsimp [a]; omega
  have hhead (f : Fin (r + 1) → Fin n) : (f ⟨0, hm⟩ : ℕ) + 1 = j ↔ f 0 = a := by
    rw [Fin.ext_iff, ← ha]
    change ((f 0).val + 1 = a.val + 1) ↔ (f 0).val = a.val
    omega
  simp only [hhead]
  rw [card_fixed_head_eq_sum_shuffles hmn, ha]
  let b := n - (r + 1) + 1
  let term (i : ℕ) := r.choose (n - i) * b * i ^ (i + (r + 1) - n - 2) *
    (n - i + 1) ^ (n - i - 1)
  change _ = if b < j then ∑ i ∈ Icc j n, term i
    else (r + 1) ^ (r + 1 - 2) + ∑ i ∈ Icc (b + 1) n, term i
  have hcard (i : ℕ) (hi : i ∈ Icc j n) :
      (univ.filter fun π : Fin r → Fin n => IsParkingShuffle r n i π).card =
        (if i = b then (r + 1) ^ (r + 1 - 2) else 0) + (if b < i then term i else 0) := by
    obtain ⟨hji, hin⟩ := mem_Icc.mp hi
    rw [isParkingShuffle_card hmn (mem_Icc.mpr ⟨hj₁.trans hji, hin⟩)]
    change (if b < i then _ else if i = b then _ else _) = _
    by_cases hlt : b < i
    · have hne : i ≠ b := ne_of_gt hlt
      rw [ite_eq_left hlt, ite_eq_right hne, ite_eq_left hlt, zero_add]
      dsimp [term, b]
      rw [Nat.add_comm i (r + 1)]
    · rw [ite_eq_right hlt, ite_eq_right hlt, add_zero]
  rw [sum_congr rfl hcard, sum_add_distrib]
  have hn : b ≤ n := by dsimp [b]; omega
  by_cases hbj : b < j
  · rw [ite_eq_left hbj, sum_ite_eq', ite_eq_right (by simp [mem_Icc, not_le_of_gt hbj]),
      zero_add]
    exact sum_congr rfl fun i hi => ite_eq_left (hbj.trans_le (mem_Icc.mp hi).1)
  · have hjb : j ≤ b := le_of_not_gt hbj
    have hs : (Icc j n).filter (b < ·) = Icc (b + 1) n := by
      ext i
      simp only [mem_filter, mem_Icc]
      omega
    rw [ite_eq_right hbj, sum_ite_eq', ite_eq_left (mem_Icc.mpr ⟨hjb, hn⟩), ← sum_filter, hs]

end MetaMathlibExt
