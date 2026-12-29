/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Finset.BooleanAlgebra
public import Mathlib.Data.Fintype.Fin
public import Mathlib.Order.Fin.Basic
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Linarith

/-!
# Fitting nondecreasing subsequences through observations with interval error bars

A forbidden pair is an earlier lower bound strictly above a later upper bound. A run
of $k$ consecutive forbidden pairs cannot fit on $k$ nondecreasing tracks. Conversely,
if there is no such run, a bounded integer rank separates every forbidden pair. A running
maximum along each rank then chooses values inside all the prescribed intervals.
-/

public section

open Set Finset

namespace Real

/-- **Fit by interleaved nondecreasing tracks through interval observations.**
At each nonnegative integer index $n$, choose a value between $l_n$ and $u_n$ and one of
$k$ track labels. The values assigned to each track must be nondecreasing in index order.
A track may be unused.

Source: defined here. -/
@[expose] def HasMonotoneTrackFit (l u : ℕ → ℝ) (k : ℕ) : Prop :=
  ∃ (c : ℕ → Fin k) (v : ℕ → ℝ), (∀ n, v n ∈ Icc (l n) (u n)) ∧
    ∀ i j, i ≤ j → c i = c j → v i ≤ v j

private abbrev run (l u : ℕ → ℝ) (r i : ℕ) :=
  ∃ a : Fin (r + 1) → ℕ, a 0 = i ∧ StrictMono a ∧
    ∀ j : Fin r, u (a j.succ) < l (a j.castSucc)

private lemma run_zero (l u : ℕ → ℝ) (i : ℕ) : run l u 0 i :=
  ⟨fun _ ↦ i, rfl, fun _ _ h ↦ False.elim (by omega), Fin.elim0⟩

private lemma prepend {l u : ℕ → ℝ} {i j r : ℕ} (hij : i < j) (hb : u j < l i)
    (hr : run l u r j) : run l u (r + 1) i := by
  obtain ⟨a,ha,hs,he⟩ := hr
  refine ⟨Fin.cons i a, rfl, ?_, ?_⟩
  · apply Fin.strictMono_iff_lt_succ.mpr; intro q
    refine Fin.cases ?_ (fun p ↦ ?_) q
    · simpa only [Fin.castSucc_zero, Fin.cons_zero, Fin.cons_succ, ha] using hij
    · exact hs (Fin.castSucc_lt_succ (i := p))
  · intro q; refine Fin.cases ?_ (fun p ↦ ?_) q
    · simpa only [Fin.castSucc_zero, Fin.cons_zero, Fin.cons_succ, ha] using hb
    · exact he p

private lemma fit_of_no_run (l u : ℕ → ℝ) (hl : ∀ i, l i ≤ u i) {m : ℕ}
    (H : ∀ i, ¬ run l u (m + 1) i) : HasMonotoneTrackFit l u (m + 1) := by
  classical
  have ex (i : ℕ) : ∃ r, ¬ run l u (r + 1) i := ⟨m,H i⟩
  let c (i : ℕ) : Fin (m + 1) := ⟨Nat.find (ex i), Nat.lt_succ_of_le (Nat.find_min' _ (H i))⟩
  have att (i : ℕ) : run l u (c i).val i := by
    cases he : (c i).val with
    | zero => exact run_zero ..
    | succ r =>
      by_contra hh
      have hh' : (c i).val ≤ r := Nat.find_min' _ hh
      omega
  have good {i j} (hi : i ≤ j) (hc : c i = c j) : l i ≤ u j := by
    rcases hi.lt_or_eq with hi | rfl
    · by_contra! hb
      have R := prepend hi hb (att j)
      rw [← hc] at R; exact (Nat.find_spec (ex i)) R
    · exact hl i
  let S (j : ℕ) := (range (j + 1)).filter (fun i ↦ c i = c j)
  have ne (j : ℕ) : j ∈ S j := by simp [S]
  let v (j : ℕ) := (S j).sup' ⟨j,ne j⟩ l
  refine ⟨c,v,fun j ↦ ⟨le_sup' l (ne j),?_⟩,?_⟩
  · apply (sup'_le_iff ..).mpr; intro i hi
    have hx := mem_filter.mp hi; exact good (Nat.le_of_lt_succ (mem_range.mp hx.1)) hx.2
  · intro i j hij hc; apply sup'_mono l _ ⟨i,ne i⟩
    intro a ha; have hx := mem_filter.mp ha
    exact mem_filter.mpr ⟨mem_range.mpr (lt_of_lt_of_le (mem_range.mp hx.1) (by omega)),
      hx.2.trans hc⟩

private lemma sample_edge {k : ℕ} (l u : Fin (k + 1) → ℝ) (c : Fin (k + 1) → Fin k)
    (v : Fin (k + 1) → ℝ) (hv : ∀ i, v i ∈ Icc (l i) (u i))
    (hm : ∀ i j, i ≤ j → c i = c j → v i ≤ v j) : ∃ i : Fin k, l i.castSucc ≤ u i.succ := by
  by_contra! hh
  have dec : StrictAnti v := Fin.strictAnti_iff_succ_lt.mpr (fun i ↦
    ((hv _).2.trans_lt (hh i)).trans_le (hv _).1)
  have inj : Function.Injective c := by
    intro i j he; by_contra hne
    rcases lt_or_gt_of_ne hne with h | h
    · exact (dec h).not_ge (hm _ _ h.le he)
    · exact (dec h).not_ge (hm _ _ h.le he.symm)
  have H := Fintype.card_le_of_injective _ inj; simp at H

/-- **A descending-run test for fitting infinitely many observations on finitely many tracks.**
For nonempty closed real observation intervals indexed by the nonnegative integers, a
fit on $k$ nondecreasing tracks exists if and only if every chronological selection of
$k+1$ indices has consecutive selected indices $i,j$ with $l_i\le u_j$. Strictly
separated descending intervals obstruct the fit; equality alone does not.

Source: proved here. -/
theorem hasMonotoneTrackFit_iff (l u : ℕ → ℝ) (hl : ∀ i, l i ≤ u i) (k : ℕ) :
    HasMonotoneTrackFit l u k ↔ ∀ a : Fin (k + 1) → ℕ, StrictMono a →
      ∃ j : Fin k, l (a j.castSucc) ≤ u (a j.succ) := by
  constructor
  · rintro ⟨c,v,hv,hm⟩ a ha
    exact sample_edge (l ∘ a) (u ∘ a) (c ∘ a) (v ∘ a) (fun i ↦ hv (a i))
      (fun i j hij he ↦ hm _ _ (ha.monotone hij) he)
  · intro H; cases k with
    | zero => obtain ⟨j,_⟩ := H (fun _ ↦ 0) (fun _ _ h ↦ False.elim (by omega)); exact j.elim0
    | succ m =>
      apply fit_of_no_run l u hl; rintro i ⟨a,_,ha,hh⟩
      obtain ⟨j,hj⟩ := H a ha; exact (hh j).not_ge hj

/-- **Finite sampled track fits suffice without a consistent choice of labels.**
For nonempty observation intervals and $k$ available tracks, it suffices to fit every
chronologically ordered sample of $k+1$ observations on those tracks. The fitted values
and the labeling can be chosen afresh on each sample.

Source: proved here. -/
theorem hasMonotoneTrackFit_iff_samples (l u : ℕ → ℝ) (hl : ∀ i, l i ≤ u i) (k : ℕ) :
    HasMonotoneTrackFit l u k ↔ ∀ a : Fin (k + 1) → ℕ, StrictMono a →
      ∃ (c : Fin (k + 1) → Fin k) (v : Fin (k + 1) → ℝ), (∀ j, v j ∈ Icc (l (a j)) (u (a j))) ∧
        ∀ i j, i ≤ j → c i = c j → v i ≤ v j := by
  constructor
  · rintro ⟨c,v,hv,hm⟩ a ha
    exact ⟨c ∘ a,v ∘ a,fun j ↦ hv _,fun i j hij he ↦ hm _ _ (ha.monotone hij) he⟩
  · intro H; apply (hasMonotoneTrackFit_iff l u hl k).mpr
    intro a ha; obtain ⟨c,v,hv,hm⟩ := H a ha
    exact sample_edge (l ∘ a) (u ∘ a) c v hv hm

private noncomputable abbrev ratio {m : ℕ} (x w : ℕ → ℝ) (a : Fin (m + 2) → ℕ)
    (i : Fin (m + 1)) :=
  (x (a i.castSucc) - x (a i.succ)) / (w (a i.castSucc) + w (a i.succ))

/-- **Least weighted uniform error of an interleaving of nondecreasing subsequences.**
Let $m\ge0$ be an integer, and allow $m+1$ tracks for a real sequence $x$ with positive
tolerance weights $w$. On each chronological choice of $m+2$ indices take the minimum,
over its adjacent selected pairs $i,j$, of $(x_i-x_j)/(w_i+w_j)$. Let $D$ contain all
these minima and zero. If $D$ is bounded above, its supremum is the attained least scale
$r\ge0$ for fitting all the observations with errors at most $r w_i$ on $m+1$ tracks.

Source: proved here. -/
theorem isLeast_monotoneTrack_error (x w : ℕ → ℝ) (hw : ∀ i, 0 < w i) (m : ℕ) :
    let D := insert (0 : ℝ) {d | ∃ a : Fin (m + 2) → ℕ, StrictMono a ∧
      d = Finset.univ.inf' Finset.univ_nonempty (fun i : Fin (m + 1) ↦
        (x (a i.castSucc) - x (a i.succ)) / (w (a i.castSucc) + w (a i.succ)))}
    BddAbove D → IsLeast {r : ℝ | 0 ≤ r ∧ ∃ (c : ℕ → Fin (m + 1)) (v : ℕ → ℝ),
      (∀ i, |v i - x i| ≤ r * w i) ∧ ∀ i j, i ≤ j → c i = c j → v i ≤ v j} (sSup D) := by
  intro D hd
  have h0 : (0:ℝ) ∈ D := Or.inl rfl
  let fit (r : ℝ) := ∃ (c : ℕ → Fin (m + 1)) (v : ℕ → ℝ), (∀ i, |v i - x i| ≤ r * w i) ∧
    ∀ i j, i ≤ j → c i = c j → v i ≤ v j
  have hfit (r : ℝ) : fit r ↔
      HasMonotoneTrackFit (fun i ↦ x i - r*w i) (fun i ↦ x i + r*w i) (m + 1) := by
    have he (i : ℕ) (v : ℝ) : |v - x i| ≤ r*w i ↔ v ∈ Icc (x i - r*w i) (x i + r*w i) := by
      rw [abs_le, Set.mem_Icc]; constructor <;> rintro ⟨hl,hu⟩ <;> constructor <;> linarith
    simp only [fit,HasMonotoneTrackFit,he]
  have edge (a : Fin (m + 2) → ℕ) (i : Fin (m + 1)) (r : ℝ) : ratio x w a i ≤ r ↔
      x (a i.castSucc) - r*w (a i.castSucc) ≤ x (a i.succ) + r*w (a i.succ) := by
    rw [ratio,div_le_iff₀ (add_pos (hw _) (hw _)),mul_add]; constructor <;> intro h <;> linarith
  have feasible (r : ℝ) (hr : 0 ≤ r) : fit r ↔ ∀ d ∈ D, d ≤ r := by
    have hl (i : ℕ) : x i - r*w i ≤ x i + r*w i := by linarith [mul_nonneg hr (hw i).le]
    rw [hfit,hasMonotoneTrackFit_iff _ _ hl]; constructor
    · intro H d hd'; rcases hd' with rfl | ⟨a,ha,rfl⟩
      · exact hr
      · obtain ⟨i,hi⟩ := H a ha
        exact (inf'_le (ratio x w a) (Finset.mem_univ i)).trans ((edge a i r).mpr hi)
    · intro H a ha
      obtain ⟨i,_,hi⟩ := exists_mem_eq_inf' Finset.univ_nonempty (ratio x w a)
      exact ⟨i,(edge a i r).mp (hi ▸ H _ (Or.inr ⟨a,ha,rfl⟩))⟩
  have hz := le_csSup hd h0
  exact ⟨⟨hz,(feasible _ hz).mpr (fun _ hh ↦ le_csSup hd hh)⟩,
    fun r ⟨hr,h⟩ ↦ csSup_le ⟨0,h0⟩ ((feasible r hr).mp h)⟩

end Real
