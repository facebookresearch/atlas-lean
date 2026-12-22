/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Adapted from the following files in
https://github.com/RoaminS/erdos142-kelley-meka-lean4
at revision 8a4235794616e99183a65fa18779128a1e5c3535.
Copyright 2026 Romain Kocupyr.
Licensed under the Apache License, Version 2.0 (https://www.apache.org/licenses/LICENSE-2.0).
  `Erdos142/Iterate.lean`,
  `Erdos142/Basis.lean`,
  `Erdos142/Glue.lean`,
  `Erdos142/Bohr.lean`,
  `Erdos142/Packing.lean`,
  `Erdos142/Regular.lean`,
  `Erdos142/Sample.lean`,
  `Erdos142/CSConcentration.lean`,
  `Erdos142/Local.lean`,
  `Erdos142/CSWindow.lean`,
  `Erdos142/CSWalk.lean`,
  `Erdos142/CSNumeric.lean`,
  `Erdos142/AlmostPeriodsGroup.lean`,
  `Erdos142/RadiusBudget.lean`,
  `Erdos142/CSHandoff.lean`,
  `Erdos142/CFCharacters.lean`,
  `Erdos142/Sift.lean`,
  `Erdos142/Fibre.lean`,
  `Erdos142/Gram.lean`,
  `Erdos142/Moments.lean`,
  `Erdos142/Shift.lean`,
  `Erdos142/Transfer.lean`,
  `Erdos142/CFRelative.lean`,
  `Erdos142/CFNu.lean`,
  `Erdos142/CFParseval.lean`,
  `Erdos142/CFBudget.lean`,
  `Erdos142/CFGeometry.lean`,
  `Erdos142/ChangFourier.lean`,
  `Erdos142/Handoff.lean`,
  `Erdos142/Deficit.lean`,
  `Erdos142/DBKernel.lean`,
  `Erdos142/DBLift.lean`,
  `Erdos142/DBGeometry.lean`,
  `Erdos142/DBMoment.lean`,
  `Erdos142/DBTransfer.lean`,
  `Erdos142/DBExtract.lean`,
  `Erdos142/Numeric.lean`,
  `Erdos142/DeficitBridge.lean`,
  `Erdos142/Centre.lean`,
  `Erdos142/Gain.lean`,
  `Erdos142/Window.lean`,
  `Erdos142/LowerThreeClose.lean`
-/

module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Combinatorics.Additive.AP.Three.Defs

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import MathlibExt.Combinatorics.Additive.AP.Three.ImprovedBehrend

/-!
# Roth numbers below every power of the logarithm

The theorem `rothNumberLogPowerDecay_holds` bounds the size of every subset of
`{0, …, N - 1}` free of nontrivial three-term arithmetic progressions by
`K * N / (log N)^C`. For each real `C > 0`, one constant `K` works for all `N ≥ 2`.
The proof iterates a density increment on regular Bohr sets.

## References

* Z. Kelley and R. Meka, *Strong bounds for 3-progressions*, FOCS 2023, arXiv:2302.05537.
* T. F. Bloom and O. Sisask, *The Kelley–Meka bounds for sets free of three-term
  arithmetic progressions*, arXiv:2302.07211.

## Attribution
Source: T. F. Bloom, Erdős Problems, Problem #140, https://www.erdosproblems.com/140 (status PROVED
(LEAN)). UnsolvedMath record UM-30006739 (`EP-140`), dataset ulamai/UnsolvedMath v1.8.0, CC BY 4.0.
-/

namespace MathlibExt.Combinatorics

section

open Finset
namespace RothNumberEstimate
noncomputable section

def window (N c : ℕ) (S : Finset ℕ) (w : ℝ) : Finset ℕ :=
  (Icc 1 (2*N+1)).filter fun x =>
    ∀ a ∈ S, (min ((a*(x+2*N+1-c)) % (2*N+1))
      ((a*(c+2*N+1-x)) % (2*N+1)) : ℕ) ≤ w * ((2*N+1 : ℕ) : ℝ)

def region (N : ℕ) (A : Finset ℕ) (K L : ℝ) (j : ℕ) (t : ℝ) : Prop :=
  0 ≤ t ∧ ∃ (c : ℕ) (S : Finset ℕ) (w : ℝ), c ≤ 2*N+1 ∧
    (S.card:ℝ) ≤ j*K*(1+L)^6 ∧ Real.exp (-(j:ℝ)*K*(1+L)) ≤ w ∧ w ≤ 1 ∧
    (window N c S w).Nonempty ∧
    ((window N c S w).card:ℝ) ≤ Real.exp t * (A ∩ window N c S w).card

theorem heightExit (R : ℕ → ℝ → Prop) (L : ℝ) (P : Prop) (h0 : R 0 L)
    (low : ∀ j t, R j t → 0 ≤ t)
    (step : ∀ (j : ℕ) (t : ℝ), t + j / (200 : ℝ) ≤ L → R j t →
      P ∨ ∃ u : ℝ, u + 1 / 200 ≤ t ∧ R (j + 1) u) : P := by
  by_contra hp
  have reach (j : ℕ) : ∃ t : ℝ, t + j / (200:ℝ) ≤ L ∧ R j t := by
    induction j with
    | zero => exact ⟨L,by simp,h0⟩
    | succ j ih =>
      obtain ⟨t,ht,hr⟩ := ih
      obtain ⟨u,hu,hr'⟩ := (step j t ht hr).resolve_left hp
      refine ⟨u,?_,hr'⟩
      push_cast
      linarith
  obtain ⟨j,hj⟩ := exists_nat_gt (200*L)
  obtain ⟨t,ht,hr⟩ := reach j
  linarith [low _ _ hr]

theorem initialRegion (N : ℕ) (A : Finset ℕ) (ha : A ⊆ Icc 1 N)
    (hne : A.Nonempty) (K : ℝ) :
    region N A K (Real.log (((2*N+1:ℕ):ℝ)/A.card)) 0
      (Real.log (((2*N+1:ℕ):ℝ)/A.card)) := by
  have hp := card_pos.mpr hne
  have hsub : A ⊆ Icc 1 (2*N+1) := ha.trans (Icc_subset_Icc le_rfl (by omega))
  have hm : A.card ≤ 2*N+1 := by simpa [Nat.card_Icc] using card_le_card hsub
  have hx : (0:ℝ) < A.card := by positivity
  have hw : window N 0 ∅ 1 = Icc 1 (2*N+1) := by simp [window]
  refine ⟨Real.log_nonneg ((one_le_div hx).mpr (by exact_mod_cast hm)),
    0,∅,1,by omega,by simp,by simp,le_rfl,?_,?_⟩
  · rw [hw]
    exact hne.mono hsub
  · rw [hw,inter_eq_left.mpr hsub,Real.exp_log (by positivity),div_mul_cancel₀ _ hx.ne']
    simp [Nat.card_Icc]
end
end RothNumberEstimate

end

section

open Finset Real
namespace RothNumberEstimate
noncomputable section

variable {M : ℕ} [NeZero M]

def ball (M : ℕ) [NeZero M] (S : Finset ℕ) (w : ℝ) : Finset (ZMod M) :=
  univ.filter fun x => ∀ a ∈ S,
    ((min ((a : ZMod M)*x).val (-((a : ZMod M)*x)).val : ℕ) : ℝ) ≤ w*M

def thin (S : Finset ℕ) (ε : ℝ) := ε/(100*(S.card+1:ℝ))

def Reg (M : ℕ) [NeZero M] (S : Finset ℕ) (w ε : ℝ) : Prop :=
  ((ball M S ((1+thin S ε)*w)).card:ℝ) ≤
    (1+ε)*(ball M S ((1-thin S ε)*w)).card

def cut (A B : Finset (ZMod M)) (c : ZMod M) : Finset (ZMod M) :=
  B.filter fun x => x+c ∈ A

def den (A B : Finset (ZMod M)) (c : ZMod M) : ℝ :=
  ((cut A B c).card:ℝ)/B.card

def corr (A : Finset (ZMod M)) (v : ZMod M) : ℝ :=
  (cut A A v).card

def Free3 (A : Finset (ZMod M)) : Prop :=
  ∀ x ∈ A, ∀ y ∈ A, ∀ z ∈ A, x+z=y+y → x=y

def steps (L : ℝ) : ℕ := ⌈10*(1+L)⌉₊
def depth (L : ℝ) : ℕ := ⌈(10:ℝ)^22*(1+L)^6⌉₊

def AvgHigh (A X T : Finset (ZMod M)) (k : ℕ) (m : ℝ) : Prop :=
  ∀ a b : Fin k → ZMod M, (∀ i, a i ∈ T) → (∀ i, b i ∈ T) →
    1.18*m*(X.card:ℝ)^2 <
      ∑ x ∈ X, ∑ y ∈ X, corr A (x-y+∑ i, (a i-b i))

end
end RothNumberEstimate

end

section

open Finset
namespace RothNumberEstimate
noncomputable section

theorem largeFibre {α β : Type} [DecidableEq β] (A : Finset α) (B : Finset β)
    (hb : B.Nonempty) (f : α → β) (hf : ∀ a ∈ A, f a ∈ B) :
    ∃ b ∈ B, A.card ≤ B.card * (A.filter fun a => f a = b).card := by
  obtain ⟨b,hb',h⟩ := exists_max_image B (fun b => (A.filter fun a => f a=b).card) hb
  refine ⟨b,hb',?_⟩
  calc
    _ = ∑ y ∈ B, (A.filter fun a => f a=y).card :=
      card_eq_sum_card_fiberwise (f:=f) hf
    _ ≤ ∑ _y ∈ B, (A.filter fun a => f a=b).card := sum_le_sum h
    _ = _ := by simp

theorem glueProfiles {α : Type} (C : Finset α) (a b g : α → ℝ) (δ : ℝ)
    (ha : ∑ x ∈ C, |a x - g x| ≤ δ) (hb : ∑ x ∈ C, |b x - g x| ≤ δ) :
    ∑ x ∈ C, |a x-b x| ≤ 2*δ := by
  calc
    _ ≤ ∑ x ∈ C, (|a x-g x|+|b x-g x|) := by
      refine sum_le_sum fun x _ => ?_
      rw [abs_sub_comm (b x)]
      exact abs_sub_le _ _ _
    _ ≤ _ := by rw [sum_add_distrib] ; linarith

theorem chainProfiles {α : Type} (C : Finset α) (f g : ℕ → α → ℝ) (δ : ℝ)
    (n : ℕ) (h : ∀ j < n, (∑ x ∈ C, |f j x - g j x|) ≤ δ ∧
      (∑ x ∈ C, |f (j + 1) x - g j x|) ≤ δ) :
    ∑ x ∈ C, |f 0 x-f n x| ≤ n*(2*δ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    obtain ⟨a,b⟩ := h n (Nat.lt_succ_self _)
    calc
      _ ≤ ∑ x ∈ C, (|f 0 x-f n x|+|f n x-f (n+1) x|) :=
        sum_le_sum fun x _ => abs_sub_le _ _ _
      _ ≤ _ := by
        rw [sum_add_distrib,Nat.cast_succ,add_mul,one_mul]
        exact add_le_add (ih fun j hj => h j (by omega)) (glueProfiles C _ _ _ _ a b)
end
end RothNumberEstimate

end

section

open Finset Real
namespace RothNumberEstimate
noncomputable section
variable {M : ℕ} [NeZero M] {S : Finset ℕ} {u v ε : ℝ} {x y : ZMod M}

omit [NeZero M] in
lemma cast_small (z : ℕ) (hz : z < M) : (z : ZMod M).val = z := by
  rw [ZMod.val_natCast,Nat.mod_eq_of_lt hz]

lemma residue_inj (M : ℕ) [NeZero M] :
    Set.InjOn (fun i : ℕ => (i : ZMod M)) (↑(Icc 1 M) : Set ℕ) := by
  intro i hi j hj h
  have ha := mem_Icc.mp hi
  have hb := mem_Icc.mp hj
  have e := congrArg ZMod.val h
  simp only [ZMod.val_natCast] at e
  rcases Nat.eq_or_lt_of_le ha.2 with he|he <;>
    rcases Nat.eq_or_lt_of_le hb.2 with he'|he'
  · omega
  · rw [he,Nat.mod_self,Nat.mod_eq_of_lt he'] at e
    omega
  · rw [he',Nat.mod_self,Nat.mod_eq_of_lt he] at e
    omega
  · rwa [Nat.mod_eq_of_lt he,Nat.mod_eq_of_lt he'] at e

theorem embed {N : ℕ} {A : Finset ℕ} (ha : A ⊆ Icc 1 N)
    (hf : ThreeAPFree (A : Set ℕ)) :
    Free3 (A.image (fun i : ℕ => (i : ZMod (2*N+1)))) := by
  intro x hx y hy z hz h
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hy
  obtain ⟨k,hk,rfl⟩ := mem_image.mp hz
  have := mem_Icc.mp (ha hi)
  have := mem_Icc.mp (ha hj)
  have := mem_Icc.mp (ha hk)
  rw [← Nat.cast_add,← Nat.cast_add] at h
  have e := congrArg ZMod.val h
  rw [cast_small _ (by omega),cast_small _ (by omega)] at e
  have hik := (threeAPFree_iff_eq_right.mp hf) hi hj hk e
  have hij : i = j := by omega
  rw [hij]

lemma ball_zero (S : Finset ℕ) {w : ℝ} (hw : 0 ≤ w) : (0 : ZMod M) ∈ ball M S w := by
  simp [ball, mul_nonneg hw (Nat.cast_nonneg M : (0:ℝ) ≤ M)]

lemma ball_mono (M : ℕ) [NeZero M] (S : Finset ℕ) {u v : ℝ} (h : u ≤ v) :
    ball M S u ⊆ ball M S v := by
  intro x hx
  exact mem_filter.mpr ⟨mem_univ _,fun a ha => ((mem_filter.mp hx).2 a ha).trans
    (mul_le_mul_of_nonneg_right h (Nat.cast_nonneg M))⟩

lemma ball_neg (h : x ∈ ball M S u) : -x ∈ ball M S u := by
  refine mem_filter.mpr ⟨mem_univ _,fun a ha => ?_⟩
  simpa only [mul_neg,neg_neg,min_comm] using (mem_filter.mp h).2 a ha

lemma small_iff (z : ZMod M) (r : ℝ) :
    ((min z.val (-z).val : ℕ) : ℝ) ≤ r ↔
      ∃ k : ℤ, (k : ZMod M) = z ∧ |(k:ℝ)| ≤ r := by
  constructor
  · intro h
    rcases le_total z.val (-z).val with l|l
    · rw [min_eq_left l] at h
      refine ⟨z.val, by simp, ?_⟩
      simpa only [Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) _)] using h
    · rw [min_eq_right l] at h
      refine ⟨-((-z).val : ℤ), by simp, ?_⟩
      simpa only [Int.cast_neg, Int.cast_natCast, abs_neg,
        abs_of_nonneg (Nat.cast_nonneg (α := ℝ) _)] using h
  · rintro ⟨k,rfl,hk⟩
    cases k with
    | ofNat n =>
      have hv : ((n:ZMod M).val:ℝ) ≤ n := by
        rw [ZMod.val_natCast]
        exact_mod_cast Nat.mod_le n M
      simp only [Int.ofNat_eq_natCast, Int.cast_natCast, Nat.cast_min] at *
      exact (min_le_left _ _).trans (hv.trans (by simpa using hk))
    | negSucc n =>
      have hv : (((n+1:ℕ):ZMod M).val:ℝ) ≤ ((n+1:ℕ):ℝ) := by
        rw [ZMod.val_natCast]
        exact_mod_cast Nat.mod_le _ _
      simp only [Int.negSucc_eq, Int.cast_neg, Int.cast_add, Int.cast_one, Int.cast_natCast,
        neg_neg, Nat.cast_min]
      rw [Nat.cast_add,Nat.cast_one] at hv
      exact (min_le_right _ _).trans (hv.trans (by
        simp only [Int.negSucc_eq, Int.cast_neg, Int.cast_add, Int.cast_one, Int.cast_natCast,
          abs_neg] at hk
        rw [Nat.cast_add,Nat.cast_one]
        exact (le_abs_self _).trans hk))

lemma ball_add (hx : x ∈ ball M S u) (hy : y ∈ ball M S v) : x+y ∈ ball M S (u+v) := by
  refine mem_filter.mpr ⟨mem_univ _,fun a ha => ?_⟩
  obtain ⟨i,hi,ih⟩ := (small_iff _ _).mp ((mem_filter.mp hx).2 a ha)
  obtain ⟨j,hj,jh⟩ := (small_iff _ _).mp ((mem_filter.mp hy).2 a ha)
  refine (small_iff _ _).mpr ⟨i+j,by rw [Int.cast_add,hi,hj,mul_add],?_⟩
  rw [Int.cast_add,add_mul]
  exact (abs_add_le _ _).trans (add_le_add ih jh)

lemma ball_sub (hx : x ∈ ball M S u) (hy : y ∈ ball M S v) : x-y ∈ ball M S (u+v) := by
  rw [sub_eq_add_neg]
  exact ball_add hx (ball_neg hy)

lemma thin_pos (S : Finset ℕ) (he : 0 < ε) : 0 < thin S ε := by unfold thin ; positivity
lemma thin_le (S : Finset ℕ) (he : ε ≤ 1) : thin S ε ≤ 1/100 := by
  unfold thin
  rw [div_le_iff₀ (by positivity)]
  linarith [Nat.cast_nonneg (α:=ℝ) S.card]


lemma reg_large (hu : 0 < u) (he : 0 < ε) (hr : Reg M S u ε) :
    ((ball M S ((1+thin S ε)*u)).card:ℝ) ≤ (1+ε)*(ball M S u).card := by
  refine hr.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  exact_mod_cast card_le_card (ball_mono M S (show (1-thin S ε)*u ≤ u by
    nlinarith [thin_pos S he]))

lemma reg_shift (hu : 0 < u) (he : 0 < ε) (hr : Reg M S u ε)
    (hx : x ∈ ball M S (thin S ε * u)) :
    (((ball M S u).filter fun z => z+x ∉ ball M S u).card:ℝ) ≤ ε*(ball M S u).card := by
  have hh := thin_pos S he
  let B := ball M S u
  let C := ball M S ((1-thin S ε)*u)
  have hc : C ⊆ B := ball_mono _ _ (by nlinarith)
  have hb : B ⊆ ball M S ((1+thin S ε)*u) := ball_mono _ _ (by nlinarith)
  have h : B.filter (fun z => z+x ∉ B) ⊆ B \ C := by
    intro z hz
    obtain ⟨hz,hn⟩ := mem_filter.mp hz
    refine mem_sdiff.mpr ⟨hz,fun hm => hn ?_⟩
    exact ball_mono M S (by linarith) (ball_add hm hx)
  have hp : (B.card:ℝ) ≤ (1+ε)*C.card :=
    le_trans (by exact_mod_cast card_le_card hb) hr
  have hl : (C.card:ℝ) ≤ B.card := by exact_mod_cast card_le_card hc
  refine le_trans (by exact_mod_cast card_le_card h : _ ≤ ((B \ C).card:ℝ)) ?_
  rw [card_sdiff_of_subset hc,Nat.cast_sub (card_le_card hc)]
  change _ ≤ ε*B.card
  nlinarith

end
end RothNumberEstimate

end

section

open Finset Real
namespace RothNumberEstimate
noncomputable section
variable {M : ℕ} [NeZero M] {S : Finset ℕ} {u v ε : ℝ} {x y : ZMod M}

lemma packing (D : Finset (ZMod M)) (S : Finset ℕ) {w : ℝ} (hw : 0 < w)
    (t : ℝ) (K : ℕ) (hK : 0 < K)
    (hlift : ∀ x ∈ D, ∀ a ∈ S, ∃ z : ℤ, (z : ZMod M) = a * x ∧ t ≤ (z : ℝ) ∧
      (z : ℝ) < t + K * (w * M)) : D.card ≤ K ^ S.card * (ball M S w).card := by
  classical
  choose! z hz using hlift
  have hm : 0 < (M:ℝ) := by exact_mod_cast NeZero.pos M
  have hp : 0 < w*M := by positivity
  let q (x : ZMod M) (a : ℕ) := ((z x a:ℝ)-t)/(w*M)
  let f (x : ZMod M) (a : ↥S) : Fin K := ⟨⌊q x a⌋₊ % K, Nat.mod_lt _ hK⟩
  have bounds (x : ZMod M) (hx : x ∈ D) (a : ↥S) :
      ((f x a).val:ℝ)*(w*M) ≤ (z x a:ℝ)-t ∧
      (z x a:ℝ)-t < (((f x a).val:ℝ)+1)*(w*M) := by
    obtain ⟨_,hl,hu⟩ := hz x hx a a.property
    have hq : 0 ≤ q x a := div_nonneg (sub_nonneg.mpr hl) hp.le
    have hc : ⌊q x a⌋₊ < K := by
      have hh := (Nat.floor_le hq).trans_lt ((div_lt_iff₀ hp).mpr
        (show (z x a:ℝ)-t < (K:ℝ)*(w*M) by linarith))
      exact_mod_cast hh
    simp only [f,Nat.mod_eq_of_lt hc]
    exact ⟨(le_div_iff₀ hp).mp (Nat.floor_le hq),
      (div_lt_iff₀ hp).mp (Nat.lt_floor_add_one (q x a))⟩
  obtain ⟨b,_,h⟩ := largeFibre D (univ : Finset (↥S → Fin K))
    ⟨fun _ => ⟨0,hK⟩,mem_univ _⟩ f (fun _ _ => mem_univ _)
  simp only [card_univ,Fintype.card_fun,Fintype.card_fin,Fintype.card_coe] at h
  refine h.trans (Nat.mul_le_mul_left _ ?_)
  rcases (D.filter fun x => f x = b).eq_empty_or_nonempty with h0|⟨y,hy⟩
  · rw [h0,card_empty]; exact Nat.zero_le _
  obtain ⟨hy,fy⟩ := mem_filter.mp hy
  refine card_le_card_of_injOn (fun x => x-y) ?_ (fun _ _ _ _ e => sub_left_inj.mp e)
  intro x hx
  obtain ⟨hx,fx⟩ := mem_filter.mp hx
  refine mem_filter.mpr ⟨mem_univ _, fun a ha => (small_iff _ _).mpr ?_⟩
  refine ⟨z x a-z y a,by rw [Int.cast_sub,(hz x hx a ha).1,(hz y hy a ha).1,mul_sub],?_⟩
  have bx := bounds x hx ⟨a,ha⟩
  have by' := bounds y hy ⟨a,ha⟩
  rw [fx] at bx
  rw [fy] at by'
  rw [Int.cast_sub,abs_le]
  constructor <;> linarith

lemma volume (M : ℕ) [NeZero M] (S : Finset ℕ) {w : ℝ} (hw : 0 < w) (h1 : w ≤ 1) :
    (M:ℝ)*(w/2)^S.card ≤ (ball M S w).card := by
  let K := ⌈1/w⌉₊
  have hk : 1/w ≤ (K:ℝ) := Nat.le_ceil _
  have kp : 0 < K := Nat.ceil_pos.mpr (by positivity)
  have hc : (K:ℝ)*w ≤ 2 := by
    have := (lt_div_iff₀ hw).mp (show (K:ℝ) < 2/w by
      apply lt_of_lt_of_le (Nat.ceil_lt_add_one (show 0 ≤ 1/w by positivity))
      field_simp
      linarith)
    exact this.le
  have h : M ≤ K^S.card * (ball M S w).card := by
    conv_lhs => rw [← ZMod.card M,← card_univ]
    apply packing _ _ hw 0 K kp
    intro x _ a _
    refine ⟨((a:ZMod M)*x).val,by simp,by positivity,?_⟩
    rw [zero_add,← mul_assoc]
    have h' : ((((a:ZMod M)*x).val):ℝ) < M := by exact_mod_cast ZMod.val_lt _
    exact h'.trans_le (le_mul_of_one_le_left (Nat.cast_nonneg M) ((div_le_iff₀ hw).mp hk))
  have hc' : (M:ℝ) ≤ (K:ℝ)^S.card * (ball M S w).card := by exact_mod_cast h
  refine (mul_le_mul_of_nonneg_right hc' (by positivity : 0 ≤ (w/2)^S.card)).trans ?_
  rw [mul_right_comm,← mul_pow]
  exact mul_le_of_le_one_left (by positivity) (pow_le_one₀ (by positivity) (by linarith))

lemma doubling (M : ℕ) [NeZero M] (S : Finset ℕ) {w : ℝ} (hw : 0 < w) :
    ((ball M S (2*w)).card:ℝ) ≤ 5^S.card * (ball M S w).card := by
  have hm : 0 < (M:ℝ) := by exact_mod_cast NeZero.pos M
  have hp := mul_pos hw hm
  have hc : (ball M S (2*w)).card ≤ 5^S.card * (ball M S w).card := by
    apply packing _ _ hw (-2*w*M) 5 (by decide)
    intro x hx a ha
    obtain ⟨z,hz,h⟩ := (small_iff _ _).mp ((mem_filter.mp hx).2 a ha)
    rw [abs_le] at h
    refine ⟨z,hz,by linarith,?_⟩
    push_cast
    linarith
  exact_mod_cast hc

end
end RothNumberEstimate

end

section

open Finset
namespace RothNumberEstimate
noncomputable section

open Real

lemma regularGrid (S : Finset ℕ) {ε : ℝ} (he : 0 < ε) (he1 : ε ≤ 1) :
    ∃ K : ℕ, 2*K*thin S ε ≤ 1/2 ∧
      (5:ℝ)^S.card < (1+ε)^K := by
  let K := ⌈8*(S.card+1:ℝ)/ε⌉₊
  have hk : 8*(S.card+1:ℝ) ≤ K*ε := (div_le_iff₀ he).mp (Nat.le_ceil _)
  have hk' : (K:ℝ)*ε < 8*(S.card+1:ℝ)+ε := by
    have hh := Nat.ceil_lt_add_one (show 0 ≤ 8*(S.card+1:ℝ)/ε by positivity)
    have hh' : (K:ℝ)-1 < 8*(S.card+1:ℝ)/ε := by unfold K ; linarith
    linarith only [(lt_div_iff₀ he).mp hh']
  refine ⟨K,?_,?_⟩
  · rw [thin,← mul_div_assoc,div_le_iff₀ (by positivity)]
    linarith [Nat.cast_nonneg (α:=ℝ) S.card]
  · have hh : exp (ε/2) ≤ 1+ε := by
      have hh := mul_le_mul_of_nonneg_right (add_one_le_exp (-(ε/2)))
        (show 0 ≤ 1+ε by positivity)
      rw [exp_neg,inv_mul_eq_div] at hh
      apply (one_le_div (exp_pos _)).mp
      linarith [mul_le_mul_of_nonneg_right he1 he.le]
    calc
      _ ≤ exp 4 ^ S.card :=
        pow_le_pow_left₀ (by positivity) (by linarith [add_one_le_exp 4]) _
      _ < exp (ε/2) ^ K := by
        rw [← exp_nat_mul,← exp_nat_mul,exp_lt_exp]
        linarith
      _ ≤ _ := pow_le_pow_left₀ (exp_pos _).le hh _

/-- A shifted arithmetic progression of radii.  Each tested annulus is inside
one mesh interval, so a single doubling estimate bounds all growth. -/
lemma regularRadius (M : ℕ) [NeZero M] (S : Finset ℕ) {R ε : ℝ}
    (hp : 0 < R) (he : 0 < ε) (he1 : ε ≤ 1) :
    ∃ w : ℝ, R/2 ≤ w ∧ w ≤ R ∧ Reg M S w ε := by
  obtain ⟨K,hK,hg⟩ := regularGrid S he he1
  let g (i : ℕ) := R/2+2*(i:ℝ)*thin S ε*R
  have hh := thin_pos S he
  have hstep := mul_pos hh hp
  have hu (i : ℕ) (hi : i ≤ K) : g i ≤ R := by
    have hi' : (i:ℝ) ≤ K := by exact_mod_cast hi
    have hi'' : 2*(i:ℝ)*thin S ε ≤ 1/2 := by
      linarith only [hK,mul_le_mul_of_nonneg_right hi' hh.le]
    unfold g
    linarith only [mul_le_mul_of_nonneg_right hi'' hp.le]
  by_contra! h
  have hb (i : ℕ) (hi : i ≤ K) :
      (1+ε)^i*(ball M S (R/2)).card ≤ ((ball M S (g i)).card:ℝ) := by
    induction i with
    | zero => simp [g]
    | succ i ih =>
      let w := g i + thin S ε*R
      have hnext : g (i+1) = g i + 2*(thin S ε*R) := by
        unfold g
        push_cast
        ring
      have hlow : R/2 ≤ w := by
        unfold w g
        linarith [show 0 ≤ 2*(i:ℝ)*thin S ε*R by positivity]
      have hhigh : w ≤ R := by
        unfold w
        linarith only [hnext,hstep,hu _ hi]
      have h1 : g i ≤ (1-thin S ε)*w := by
        have hle := mul_le_mul_of_nonneg_left hhigh hh.le
        unfold w at *
        linarith only [hle]
      have h2 : (1+thin S ε)*w ≤ g (i+1) := by
        have hle := mul_le_mul_of_nonneg_left hhigh hh.le
        unfold w at *
        linarith only [hle,hnext]
      have hfail := h w hlow hhigh
      unfold Reg at hfail
      rw [pow_succ',mul_assoc]
      exact le_trans (mul_le_mul_of_nonneg_left
        ((ih (by omega)).trans (by exact_mod_cast card_le_card (ball_mono M S h1)))
        (by positivity)) ((le_of_not_ge hfail).trans
          (by exact_mod_cast card_le_card (ball_mono M S h2)))
  have hp' : 0 < R/2 := by positivity
  have hc : (0:ℝ) < (ball M S (R/2)).card := by
    exact_mod_cast card_pos.mpr (show (ball M S (R/2)).Nonempty from ⟨0,ball_zero S hp'.le⟩)
  have hd := doubling M S hp'
  rw [show 2*(R/2)=R by ring] at hd
  have hb' : ((ball M S (g K)).card:ℝ) ≤ (ball M S R).card := by
    exact_mod_cast card_le_card (ball_mono M S (hu _ le_rfl))
  exact (not_lt_of_ge ((hb K le_rfl).trans (hb'.trans hd))) (mul_lt_mul_of_pos_right hg hc)

end
end RothNumberEstimate

end

section

open Finset
namespace RothNumberEstimate
noncomputable section

open Real
theorem betFactor (v : ℝ) (hv : |v| ≤ 1 / 2) :
    exp (v-2*v^2) ≤ 1+v := by
  obtain ⟨hl,hu⟩ := abs_le.mp hv
  apply le_of_mul_le_mul_right _ (exp_pos (2*v^2-v))
  rw [← exp_add,show v-2*v^2+(2*v^2-v)=0 by ring,exp_zero]
  calc
    (1:ℝ) ≤ (1+v)*(2*v^2-v+1) := by
      nlinarith [mul_nonneg (sq_nonneg v) (show 0 ≤ 1+2*v by linarith)]
    _ ≤ _ := mul_le_mul_of_nonneg_left (add_one_le_exp _) (by linarith)

theorem betMean {α : Type} [Fintype α] (n : ℕ) (v : α → ℝ)
    (h : ∑ x, v x = 0) :
    ∑ w : Fin n → α, ∏ i, (1+v (w i)) = (Fintype.card α : ℝ)^n := by
  classical
  have e : (∏ _i : Fin n, ∑ x : α, (1+v x)) =
      ∑ w : Fin n → α, ∏ i, (1+v (w i)) := by
    exact Fintype.prod_sum (fun (_ : Fin n) (x : α) => 1+v x)
  rw [← e]
  simp [sum_add_distrib,h]

theorem betProduct {α : Type} (n : ℕ) (v : α → ℝ) (hv : ∀ x, |v x| ≤ 1 / 2)
    (w : Fin n → α) :
    Real.exp (∑ i, (v (w i)-2*(v (w i))^2)) ≤ ∏ i, (1+v (w i)) := by
  rw [Real.exp_sum]
  have aux (s : Finset (Fin n)) :
      ∏ i ∈ s, Real.exp (v (w i)-2*(v (w i))^2) ≤ ∏ i ∈ s, (1+v (w i)) := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih =>
      rw [prod_insert hi,prod_insert hi]
      have h := betFactor _ (hv (w i))
      exact mul_le_mul h ih (Finset.prod_nonneg fun _ _ => (exp_pos _).le)
        ((exp_pos _).le.trans h)
  exact aux univ

theorem sampleTail {α : Type} [Fintype α] (n : ℕ) (v : α → ℝ)
    (h : ∑ x, v x = 0) (hv : ∀ x, |v x| ≤ 1 / 2) (t : ℝ)
    (S : Finset (Fin n → α)) (hs : ∀ w ∈ S, t ≤ ∑ i, (v (w i) - 2 * (v (w i)) ^ 2)) :
    (S.card:ℝ) * Real.exp t ≤ (Fintype.card α : ℝ)^n := by
  classical
  calc
    _ = ∑ _w ∈ S, Real.exp t := by simp
    _ ≤ ∑ w ∈ S, ∏ i, (1+v (w i)) :=
      sum_le_sum fun w hw => (Real.exp_le_exp.mpr (hs w hw)).trans (betProduct n v hv w)
    _ ≤ ∑ w : Fin n → α, ∏ i, (1+v (w i)) :=
      sum_le_sum_of_subset_of_nonneg (subset_univ _) fun w _ _ =>
        (Real.exp_pos _).le.trans (betProduct n v hv w)
    _ = _ := betMean n v h
end
end RothNumberEstimate

end

section

open Finset Real
namespace RothNumberEstimate
noncomputable section

lemma csOneTail {α : Type} [Fintype α] (n : ℕ) (g : α → ℝ)
    (hmean : ∑ x, g x = 0) (hg : ∀ x, |g x| ≤ 1) (τ : ℝ)
    (ht : 0 < τ) (hu : τ ≤ 1) (S : Finset (Fin n → α))
    (hs : ∀ w ∈ S, (n : ℝ) * τ ≤ ∑ i, g (w i)) :
    (S.card:ℝ) ≤ exp (-(n*τ^2/8)) * (Fintype.card α:ℝ)^n := by
  let v := fun x => (τ/4)*g x
  have v0 : ∑ x, v x = 0 := by
    unfold v
    rw [← mul_sum,hmean,mul_zero]
  have vb (x : α) : |v x| ≤ 1/2 := by
    unfold v
    rw [abs_mul,abs_of_pos (by positivity : 0 < τ/4)]
    linarith [mul_le_mul_of_nonneg_left (hg x) ht.le]
  have lower (x : α) : (τ/4)*g x-τ^2/8 ≤ v x-2*v x^2 := by
    obtain ⟨hl,hr⟩ := abs_le.mp (hg x)
    have h1 : g x^2 ≤ 1 := by nlinarith
    unfold v
    nlinarith [mul_le_mul_of_nonneg_left h1 (sq_nonneg τ)]
  rw [exp_neg,inv_mul_eq_div,le_div_iff₀ (exp_pos _)]
  apply sampleTail n v v0 vb
  intro w hw
  refine le_trans ?_ (sum_le_sum fun i _ => lower (w i))
  rw [sum_sub_distrib,← mul_sum,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  nlinarith [mul_le_mul_of_nonneg_left (hs w hw) ht.le]

lemma csTwoTail {α : Type} [Fintype α] (n : ℕ) (hn : 0 < n) (f : α → ℝ)
    (u : ℝ) (hmean : ∑ x, f x = (Fintype.card α : ℝ) * u)
    (hg : ∀ x, |f x - u| ≤ 1) (τ : ℝ) (ht : 0 < τ) (hu : τ ≤ 1) :
    ((univ.filter fun w : Fin n → α => τ < |u-(∑ i, f (w i))/n|).card:ℝ) ≤
      2 * exp (-(n*τ^2/8)) * (Fintype.card α:ℝ)^n := by
  classical
  have hn' : 0 < (n:ℝ) := by positivity
  let U := univ.filter fun w : Fin n → α => u+τ < (∑ i, f (w i))/n
  let D := univ.filter fun w : Fin n → α => (∑ i, f (w i))/n < u-τ
  have hU := csOneTail n (fun x => f x-u) (by
    simp [sum_sub_distrib,hmean]) hg τ ht hu U (by
      intro w hw
      have h := (lt_div_iff₀ hn').mp (mem_filter.mp hw).2
      rw [sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
      linarith)
  have hD := csOneTail n (fun x => u-f x) (by
    simp [sum_sub_distrib,hmean]) (by intro x ; rw [abs_sub_comm] ; exact hg x)
    τ ht hu D (by
      intro w hw
      have h := (div_lt_iff₀ hn').mp (mem_filter.mp hw).2
      rw [sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
      linarith)
  have sub : (univ.filter fun w : Fin n → α => τ < |u-(∑ i, f (w i))/n|) ⊆ U ∪ D := by
    intro w hw
    have ha := (mem_filter.mp hw).2
    rw [lt_abs] at ha
    simp only [U,D,mem_union,mem_filter,mem_univ,true_and]
    rcases ha with h|h
    · right ; linarith
    · left ; linarith
  have cc := (card_le_card sub).trans (card_union_le _ _)
  have cc' := (Nat.cast_le (α:=ℝ)).mpr cc
  rw [Nat.cast_add] at cc'
  linarith

lemma csMarkov {α β : Type} (S : Finset α) (Y : Finset β)
    (bad : α → β → Prop) [∀ w y, Decidable (bad w y)] (q r : ℝ) (hr : 0 < r)
    (h : ∀ y ∈ Y, ((S.filter fun w => bad w y).card : ℝ) ≤ q)
    (cost : 2 * Y.card * q ≤ (S.card : ℝ) * r) :
    ∃ W ⊆ S, S.card ≤ 2*W.card ∧
      ∀ w ∈ W, ((Y.filter (bad w)).card:ℝ) ≤ r := by
  let p := fun w => ((Y.filter (bad w)).card:ℝ) ≤ r
  let W := S.filter p
  let D := S.filter (fun w => ¬p w)
  have swap : (∑ w ∈ S, (Y.filter (bad w)).card) =
      ∑ y ∈ Y, (S.filter fun w => bad w y).card := by
    simp only [card_filter]
    rw [sum_comm]
  have tot : (D.card:ℝ)*r ≤ Y.card*q := by
    calc
      _ = ∑ _w ∈ D, r := by simp
      _ ≤ ∑ w ∈ D, ((Y.filter (bad w)).card:ℝ) := sum_le_sum fun w hw =>
        (lt_of_not_ge (mem_filter.mp hw).2).le
      _ ≤ ∑ w ∈ S, ((Y.filter (bad w)).card:ℝ) :=
        sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => by positivity
      _ = ∑ y ∈ Y, ((S.filter fun w => bad w y).card:ℝ) := by exact_mod_cast swap
      _ ≤ ∑ _y ∈ Y, q := sum_le_sum h
      _ = _ := by simp
  have hd : 2*D.card ≤ S.card := by
    have : 2*(D.card:ℝ) ≤ (S.card:ℝ) := by
      apply le_of_mul_le_mul_right _ hr
      linarith
    exact_mod_cast this
  have split : W.card + D.card = S.card := card_filter_add_card_filter_not _
  exact ⟨W,filter_subset _ _,by omega,fun _ hw => (mem_filter.mp hw).2⟩
end
end RothNumberEstimate

end

section

open Finset  Real
namespace RothNumberEstimate
noncomputable section

theorem wordPeriods {G : Type} [AddCommGroup G] (n : ℕ)
    (P Y : Finset G) (W Z : Finset (Fin n → G)) (hz : Z.Nonempty)
    (hcover : ∀ w ∈ W, ∀ t ∈ P, (fun i => w i - t) ∈ Z)
    (u : G → ℝ) (v : (Fin n → G) → G → ℝ) (δ : ℝ)
    (heq : ∀ w y t, v (fun i => w i + t) (y + t) = v w y)
    (h : ∀ w ∈ W, ∀ t ∈ P, ∑ y ∈ Y, |u (y + t) - v w (y + t)| ≤ δ) :
    ∃ T ⊆ P, W.card * P.card ≤ Z.card * T.card ∧
      ∀ a ∈ T, ∀ b ∈ T, ∑ y ∈ Y, |u (y+a)-u (y+b)| ≤ 2*δ := by
  classical
  let f := fun p : (Fin n → G) × G => fun i => p.1 i - p.2
  obtain ⟨z,_,hc⟩ := largeFibre (W ×ˢ P) Z hz f (by
    intro p hp
    obtain ⟨hw,ht⟩ := mem_product.mp hp
    exact hcover _ hw _ ht)
  let A := (W ×ˢ P).filter fun p => f p = z
  let T := A.image Prod.snd
  have rep (p : (Fin n → G) × G) (hp : p ∈ A) : p.1 = fun i => z i + p.2 := by
    have e := (mem_filter.mp hp).2
    funext i
    rw [← e]
    exact (sub_add_cancel _ _).symm
  have inj : Set.InjOn Prod.snd (↑A : Set ((Fin n → G) × G)) := by
    intro p hp q hq e
    exact Prod.ext (by rw [rep p hp,rep q hq,e]) e
  have info (t : G) (ht : t ∈ T) :
      t ∈ P ∧ ∑ y ∈ Y, |u (y+t)-v z y| ≤ δ := by
    obtain ⟨p,hp,rfl⟩ := mem_image.mp ht
    obtain ⟨hw,ht⟩ := mem_product.mp (mem_filter.mp hp).1
    have he := h p.1 hw p.2 ht
    rw [rep p hp] at he
    simp_rw [heq] at he
    exact ⟨ht,he⟩
  refine ⟨T,fun t ht => (info t ht).1,?_,fun a ha b hb =>
    glueProfiles Y _ _ _ δ (info a ha).2 (info b hb).2⟩
  rw [card_product] at hc
  unfold T
  rw [card_image_of_injOn inj]
  exact hc

theorem smoothBudget {α : Type} (C : Finset α) (a t b : α → ℝ) (k : ℕ) (η : ℝ)
    (hη : 0 ≤ η) (ha : ∀ x ∈ C, 0 ≤ a x)
    (ht : ∀ x ∈ C, 0 ≤ t x ∧ t x ≤ 1) (hb : ∀ x ∈ C, |1 - b x| ≤ 2)
    (flat : ∀ x ∈ C, 1 / 2 ≤ t x → |1 - b x| ≤ η) :
    |(∑ x ∈ C, a x*t x^(2*k)) - (∑ x ∈ C, a x*t x^(2*k)*b x)| ≤
      (η+2*(1/2:ℝ)^(2*k)) * ∑ x ∈ C, a x := by
  rw [← sum_sub_distrib,mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum ?_)
  intro x hx
  obtain ⟨hl,hu⟩ := ht x hx
  have hax := ha x hx
  rw [← mul_one_sub,abs_mul,abs_of_nonneg (by positivity : 0 ≤ a x*t x^(2*k)),
    mul_assoc,mul_comm (a x)]
  apply mul_le_mul_of_nonneg_right _ hax
  rcases le_total (1/2:ℝ) (t x) with h|h
  · have := mul_le_mul (pow_le_one₀ hl hu (n:=2*k)) (flat x hx h)
      (abs_nonneg _) zero_le_one
    linarith [show 0 ≤ (1/2:ℝ)^(2*k) by positivity]
  · have := mul_le_mul (pow_le_pow_left₀ hl h (2*k)) (hb x hx) (abs_nonneg _) (by positivity)
    linarith

def regularState (N : ℕ) (A : Finset ℕ) (L : ℝ) (j : ℕ) (t : ℝ) : Prop :=
  0 ≤ t ∧ ∃ (c : ℕ) (S : Finset ℕ) (w : ℝ), c ≤ 2*N+1 ∧
    (S.card:ℝ) ≤ j*10^23*(1+L)^6 ∧ Real.exp (-(j:ℝ)*1000*(1+L)) ≤ w ∧ w ≤ 1 ∧
    (window N c S w).Nonempty ∧
    ((window N c S w).card:ℝ) ≤ Real.exp t * (A ∩ window N c S w).card ∧
    (let ε := Real.exp (-L)/10^6
     let h := ε/(100*(S.card+1:ℝ))
     ((window N c S ((1+h)*w)).card:ℝ) ≤
       (1+ε)*(window N c S ((1-h)*w)).card)

theorem regularCriterion (step :
    ∀ (N : ℕ) (A : Finset ℕ), 2 ≤ N → A ⊆ Icc 1 N → A.Nonempty →
    ThreeAPFree (A : Set ℕ) →
    ∀ L : ℝ, L = Real.log (((2*N+1:ℕ):ℝ)/A.card) →
    ∀ (j : ℕ) (t : ℝ), t + j / (200:ℝ) ≤ L →
      regularState N A L j t →
      Real.log N ≤ 10^40*(1+L)^9 ∨
        ∃ u : ℝ, u + 1/200 ≤ t ∧ regularState N A L (j+1) u) (N : ℕ) (A : Finset ℕ)
    (hn : 2 ≤ N) (ha : A ⊆ Icc 1 N) (hne : A.Nonempty)
    (hf : ThreeAPFree (A : Set ℕ)) :
    Real.log N ≤ 10^40*(1+Real.log (((2*N+1:ℕ):ℝ)/A.card))^9 := by
  let L := Real.log (((2*N+1:ℕ):ℝ)/A.card)
  have init : regularState N A L 0 L := by
    have hp := card_pos.mpr hne
    have hsub : A ⊆ Icc 1 (2*N+1) := ha.trans (Icc_subset_Icc le_rfl (by omega))
    have hw (w : ℝ) : window N 0 ∅ w = Icc 1 (2*N+1) := by simp [window]
    refine ⟨(initialRegion N A ha hne 1).1,0,∅,1,by omega,by simp,by simp,le_rfl,?_,?_,?_⟩
    · rw [hw]
      exact hne.mono hsub
    · unfold L
      rw [hw,inter_eq_left.mpr hsub,Real.exp_log (by positivity),
        div_mul_cancel₀ _ (by positivity)]
      simp [Nat.card_Icc]
    · dsimp only
      rw [hw,hw]
      exact le_mul_of_one_le_left (by positivity) (le_add_of_nonneg_right (by positivity))
  exact heightExit (regularState N A L) L _ init (fun _ _ h => h.1) (step N A hn ha hne hf L rfl)

end
end RothNumberEstimate

end

section

open Real Finset
namespace RothNumberEstimate
noncomputable section

variable {G : Type} [AddCommGroup G]

def csProfile (X : Finset G) (f : G → ℝ) (y : G) : ℝ :=
  (∑ x ∈ X, f (x-y))/X.card

def csEstimate {n : ℕ} (f : G → ℝ) (w : Fin n → G) (y : G) : ℝ :=
  (∑ i, f (w i-y))/n

lemma csRange {α : Type} (S : Finset α) (hS : S.Nonempty) (f : α → ℝ)
    (hf : ∀ x, 0 ≤ f x ∧ f x ≤ 1) :
    0 ≤ (∑ x ∈ S, f x)/S.card ∧ (∑ x ∈ S, f x)/(S.card:ℝ) ≤ 1 := by
  have hp := card_pos.mpr hS
  refine ⟨div_nonneg (sum_nonneg fun x _ => (hf x).1) (by positivity),?_⟩
  apply (div_le_iff₀ (by positivity : 0 < (S.card:ℝ))).mpr
  simpa using sum_le_sum (s:=S) (fun x _ => (hf x).2)

lemma csProfileRange (X : Finset G) (hx : X.Nonempty) (f : G → ℝ)
    (hf : ∀ x, 0 ≤ f x ∧ f x ≤ 1) (y : G) :
    0 ≤ csProfile X f y ∧ csProfile X f y ≤ 1 :=
  csRange X hx (fun x => f (x-y)) fun _ => hf _

lemma csEstimateRange {n : ℕ} (hn : 0 < n) (f : G → ℝ)
    (hf : ∀ x, 0 ≤ f x ∧ f x ≤ 1) (w : Fin n → G) (y : G) :
    0 ≤ csEstimate f w y ∧ csEstimate f w y ≤ 1 := by
  have hu : (univ : Finset (Fin n)).Nonempty :=
    ⟨⟨0,hn⟩,mem_univ _⟩
  simpa only [csEstimate,card_univ,Fintype.card_fin] using
    csRange univ hu (fun i => f (w i-y)) (fun _ => hf _)

lemma csGoodWords (X Y : Finset G) (hx : X.Nonempty) (f : G → ℝ)
    (hf : ∀ x, 0 ≤ f x ∧ f x ≤ 1) (n : ℕ) (hn : 0 < n)
    (τ : ℝ) (ht : 0 < τ) (hu : τ ≤ 1)
    (hcost : 4 * (Y.card : ℝ) * exp (-(n * τ ^ 2 / 8)) ≤ τ * X.card) :
    ∃ W : Finset (Fin n → ↥X), X.card^n ≤ 2*W.card ∧
      ∀ w ∈ W, ((Y.filter fun y => τ < |csProfile X f y -
        csEstimate f (fun i => (w i).val) y|).card:ℝ) ≤ τ*X.card := by
  classical
  have hp := card_pos.mpr hx
  let bad := fun (w : Fin n → ↥X) y => τ < |csProfile X f y -
    csEstimate f (fun i => (w i).val) y|
  let q := 2 * exp (-(n*τ^2/8)) * (X.card:ℝ)^n
  have hc (y : G) (_ : y ∈ Y) :
      ((univ.filter fun w => bad w y).card:ℝ) ≤ q := by
    have hm : (∑ x : ↥X, f (x.val-y)) = (Fintype.card ↥X:ℝ)*csProfile X f y := by
      have hh : (∑ x : ↥X, f (x.val-y)) = ∑ x ∈ X, f (x-y) := by
        simpa using sum_attach X (fun x => f (x-y))
      rw [hh,Fintype.card_coe,csProfile,mul_div_cancel₀ _ (by positivity)]
    have hb (x : ↥X) : |f (x.val-y)-csProfile X f y| ≤ 1 := by
      obtain ⟨a,b⟩ := csProfileRange X hx f hf y
      obtain ⟨c,d⟩ := hf (x.val-y)
      rw [abs_le]
      constructor <;> linarith
    have hh := csTwoTail n hn (fun x : ↥X => f (x.val-y)) (csProfile X f y) hm hb τ ht hu
    rw [Fintype.card_coe] at hh
    exact hh
  have cost : 2*Y.card*q ≤ ((univ : Finset (Fin n → ↥X)).card:ℝ)*(τ*X.card) := by
    simp only [card_univ,Fintype.card_fun,Fintype.card_fin,Fintype.card_coe,Nat.cast_pow]
    unfold q
    linarith [mul_le_mul_of_nonneg_right hcost (by positivity : 0 ≤ (X.card:ℝ)^n)]
  obtain ⟨W,_,size,hw⟩ := csMarkov univ Y bad q (τ*X.card) (by positivity) hc cost
  simp only [card_univ,Fintype.card_fun,Fintype.card_fin,Fintype.card_coe] at size
  exact ⟨W,size,hw⟩

lemma csOnTranslate (X Y : Finset G) (hx : X.Nonempty) (f : G → ℝ)
    (hf : ∀ x, 0 ≤ f x ∧ f x ≤ 1) (n : ℕ) (hn : 0 < n)
    (τ : ℝ) (ht : 0 < τ) (w : Fin n → G) (d : G)
    (hd : ∀ x ∈ X, x + d ∈ Y)
    (hw : ((Y.filter fun y => τ < |csProfile X f y - csEstimate f w y|).card : ℝ) ≤
      τ * X.card) :
    ∑ x ∈ X, |csProfile X f (x+d)-csEstimate f w (x+d)| ≤ 2*τ*X.card := by
  let err := fun y => |csProfile X f y-csEstimate f w y|
  let B := X.filter fun x => τ < err (x+d)
  let C := Y.filter fun y => τ < err y
  have hc : B.card ≤ C.card := by
    have maps : Set.MapsTo (fun x => x+d) (↑B : Set G) (↑C : Set G) := by
      intro x hx'
      obtain ⟨h,h'⟩ := mem_filter.mp hx'
      exact mem_filter.mpr ⟨hd _ h,h'⟩
    exact card_le_card_of_injOn _ maps fun _ _ _ _ h => add_right_cancel h
  have hb : (B.card:ℝ) ≤ τ*X.card :=
    le_trans (by exact_mod_cast hc : (B.card:ℝ) ≤ C.card) hw
  have he (y : G) : err y ≤ 1 := by
    obtain ⟨a,b⟩ := csProfileRange X hx f hf y
    obtain ⟨c,d'⟩ := csEstimateRange hn f hf w y
    unfold err
    rw [abs_le]
    constructor <;> linarith
  calc
    _ ≤ ∑ x ∈ X, (τ + if τ < err (x+d) then (1:ℝ) else 0) := by
      refine sum_le_sum fun x _ => ?_
      change err (x+d) ≤ _
      split
      · linarith [he (x+d)]
      · linarith
    _ = (X.card:ℝ)*τ+B.card := by
      rw [sum_add_distrib,← sum_filter]
      simp [B]
    _ ≤ _ := by linarith

end
end RothNumberEstimate

end

section

open Real Finset
namespace RothNumberEstimate
noncomputable section

variable {G : Type} [AddCommGroup G]

/-- A common word, retaining control simultaneously on every admissible translate. -/
lemma csUniformWords (X P Y : Finset G) (hx : X.Nonempty) (hp : P.Nonempty)
    (f : G → ℝ) (hf : ∀ x, 0 ≤ f x ∧ f x ≤ 1) (n : ℕ) (hn : 0 < n)
    (τ : ℝ) (ht : 0 < τ) (hu : τ ≤ 1)
    (hcost : 4 * (Y.card : ℝ) * exp (-(n * τ ^ 2 / 8)) ≤ τ * X.card)
    (cover : ∀ x ∈ X, ∀ t ∈ P, x - t ∈ Y) :
    ∃ T ⊆ P, X.card^n * P.card ≤ 2*Y.card^n*T.card ∧
      ∃ z : Fin n → G, ∀ t ∈ T, ∀ d : G, (∀ x ∈ X, x+d ∈ Y) →
        ∑ x ∈ X, |csProfile X f (x+d) -
          csEstimate f (fun i => z i+t) (x+d)| ≤ 2*τ*X.card := by
  classical
  obtain ⟨W,hwsize,good⟩ := csGoodWords X Y hx f hf n hn τ ht hu hcost
  let F : ((Fin n → ↥X) × ↥P) → Fin n → ↥Y := fun p i =>
    ⟨(p.1 i).val-p.2.val,cover _ (p.1 i).property _ p.2.property⟩
  have ye : Nonempty ↥Y := by
    obtain ⟨x,hx'⟩ := hx
    obtain ⟨p,hp'⟩ := hp
    exact ⟨⟨x-p,cover _ hx' _ hp'⟩⟩
  obtain ⟨z,_,hc⟩ := largeFibre (W ×ˢ (univ:Finset ↥P)) univ
    ⟨fun _ => Classical.choice ye,mem_univ _⟩ F (fun _ _ => mem_univ _)
  let A := (W ×ˢ univ).filter fun p => F p=z
  let T := A.image (fun p => p.2.val)
  have rep (p : (Fin n → ↥X) × ↥P) (hp' : p ∈ A) :
      (fun i => (p.1 i).val) = fun i => (z i).val + p.2.val := by
    have e := (mem_filter.mp hp').2
    funext i
    rw [← e]
    exact (sub_add_cancel _ _).symm
  have inj : Set.InjOn (fun p : (Fin n → ↥X) × ↥P => p.2.val) (↑A:Set _) := by
    intro p hp' q hq e
    change p.2.val = q.2.val at e
    have ee := rep p hp'
    rw [e,← rep q hq] at ee
    exact Prod.ext (funext fun i => Subtype.ext (congrFun ee i)) (Subtype.ext e)
  refine ⟨T,?_,?_,fun i => (z i).val,?_⟩
  · intro t h
    obtain ⟨p,_,rfl⟩ := mem_image.mp h
    exact p.2.property
  · simp only [card_product,card_univ,Fintype.card_coe,Fintype.card_fun,Fintype.card_fin] at hc
    unfold T
    rw [card_image_of_injOn inj]
    calc
      _ ≤ 2*W.card*P.card := Nat.mul_le_mul_right _ hwsize
      _ ≤ _ := by
        rw [mul_assoc,mul_assoc]
        exact Nat.mul_le_mul_left _ hc
  · intro t h d hd
    obtain ⟨p,hp',rfl⟩ := mem_image.mp h
    rw [← rep p hp']
    exact csOnTranslate X Y hx f hf n hn τ ht _ d hd
      (good p.1 (mem_product.mp (mem_filter.mp hp').1).1)

/-- The prefix walk is padded by zero differences, so the length-k window suffices. -/
lemma csTrack (X T Y : Finset G) (f : G → ℝ) (n k : ℕ) (τ : ℝ) (z : Fin n → G)
    (good : ∀ t ∈ T, ∀ d : G, (∀ x ∈ X, x+d ∈ Y) →
      ∑ x ∈ X, |csProfile X f (x+d) -
        csEstimate f (fun i => z i+t) (x+d)| ≤ 2*τ*X.card)
    (walk : ∀ x ∈ X, ∀ a b : Fin k → G, (∀ i, a i ∈ T) → (∀ i, b i ∈ T) →
      x+(∑ i, (a i-b i)) ∈ Y)
    (a b : Fin k → G) (ha : ∀ i, a i ∈ T) (hb : ∀ i, b i ∈ T) :
    ∑ y ∈ X, |csProfile X f y - csProfile X f (y+∑ i, (a i-b i))| ≤
      k*(2*(2*τ*X.card)) := by
  let d := fun j : ℕ => ∑ i : Fin k, if i.val < j then a i-b i else 0
  have d0 : d 0 = 0 := by simp [d]
  have dk : d k = ∑ i, (a i-b i) := by simp [d]
  have ds (j : ℕ) (hj : j < k) : d (j+1) = d j + (a ⟨j,hj⟩ - b ⟨j,hj⟩) := by
    calc
      _ = ∑ i : Fin k, ((if i.val < j then a i-b i else 0) +
          (if i = ⟨j,hj⟩ then a i-b i else 0)) := by
        refine sum_congr rfl fun i _ => ?_
        by_cases he : i = ⟨j,hj⟩
        · subst i ; simp
        · have hne : i.val ≠ j := fun h => he (Fin.ext h)
          have iff' : i.val < j+1 ↔ i.val < j := by omega
          simp [he,iff']
      _ = _ := by rw [sum_add_distrib] ; simp [d]
  have cover (j : ℕ) (x : G) (hx : x ∈ X) : x+d j ∈ Y := by
    let a' := fun i : Fin k => if i.val < j then a i else b i
    have ha' (i) : a' i ∈ T := by unfold a' ; split <;> first | exact ha i | exact hb i
    have e : d j = ∑ i, (a' i-b i) := by
      refine sum_congr rfl fun i _ => ?_
      unfold a'
      split <;> simp
    rw [e]
    exact walk x hx a' b ha' hb
  let u := fun j y => csProfile X f (y+d j)
  let g := fun (j : ℕ) y => if hj : j < k then
      csEstimate f (fun i => z i+b ⟨j,hj⟩) (y+d j) else 0
  have h : ∀ j < k, (∑ x ∈ X, |u j x-g j x|) ≤ 2*τ*X.card ∧
      (∑ x ∈ X, |u (j+1) x-g j x|) ≤ 2*τ*X.card := by
    intro j hj
    constructor
    · simp only [u,g,dite_eq_left hj]
      exact good _ (hb ⟨j,hj⟩) _ (cover j)
    · have eqg (x : G) : g j x = csEstimate f
          (fun i => z i+a ⟨j,hj⟩) (x+d (j+1)) := by
        simp only [g,dite_eq_left hj,csEstimate,ds j hj]
        congr 1
        refine sum_congr rfl fun i _ => ?_
        congr 1
        abel
      simp only [eqg,u]
      exact good _ (ha ⟨j,hj⟩) _ (cover (j+1))
  simpa only [u,d0,dk,add_zero] using chainProfiles X u g _ k h

end
end RothNumberEstimate

end

section

open Real Finset
namespace RothNumberEstimate
noncomputable section

def csLength (L : ℝ) : ℕ := ⌈(10:ℝ)^15 * (1+L)^4⌉₊
def csTolerance (L : ℝ) := 1 / (1000*(steps L:ℝ))

lemma csSizes (L : ℝ) (hl : 0 ≤ L) :
    0 < steps L ∧ 0 < csLength L ∧ 0 < csTolerance L ∧ csTolerance L ≤ 1 ∧
    (steps L:ℝ) ≤ 11*(1+L) ∧ (csLength L:ℝ) ≤ 2*10^15*(1+L)^4 := by
  have hk : 0 < steps L := by unfold steps ; positivity
  have hn : 0 < csLength L := by unfold csLength ; positivity
  have hk' : (1:ℝ) ≤ steps L := by exact_mod_cast hk
  unfold csTolerance
  refine ⟨hk,hn,by positivity,?_,?_,?_⟩
  · rw [div_le_iff₀ (by positivity)]
    linarith
  · unfold steps
    linarith [Nat.ceil_lt_add_one (by positivity : 0 ≤ 10*(1+L))]
  · unfold csLength
    have hu : (1:ℝ) ≤ (1+L)^4 := one_le_pow₀ (by linarith)
    linarith [Nat.ceil_lt_add_one (by positivity : 0 ≤ (10:ℝ)^15*(1+L)^4)]

lemma csTailBudget (L : ℝ) (hl : 0 ≤ L) :
    1000*(1+L)^2 + 8000*(steps L:ℝ) ≤ (csLength L:ℝ)*(csTolerance L)^2/8 := by
  obtain ⟨hk,_,_,_,hk',_⟩ := csSizes L hl
  have h1 : 1000*(1+L)^2 + 8000*(steps L:ℝ) ≤ 89000*(1+L)^2 := by nlinarith
  have h2 : (1000*(steps L:ℝ))^2 ≤ (11000*(1+L))^2 :=
    pow_le_pow_left₀ (by positivity) (by linarith) _
  have hn : (10:ℝ)^15 * (1+L)^4 ≤ csLength L := Nat.le_ceil _
  unfold csTolerance
  rw [div_pow,one_pow,← mul_div_assoc,mul_one]
  field_simp
  nlinarith [mul_le_mul h1 h2 (by positivity) (by positivity)]

lemma csCost {G : Type} (X Y : Finset G) (L : ℝ) (hl : 0 ≤ L)
    (hsize : (Y.card : ℝ) ≤ 2 * exp (1000 * (1 + L) ^ 2) * X.card) :
    4*(Y.card:ℝ)*exp (-((csLength L:ℝ)*(csTolerance L)^2/8)) ≤ csTolerance L*X.card := by
  have hk := (csSizes L hl).1
  have he : 8000*(steps L:ℝ) ≤
      exp ((csLength L:ℝ)*(csTolerance L)^2/8-1000*(1+L)^2) := by
    refine le_trans ?_ (add_one_le_exp _)
    linarith [csTailBudget L hl]
  have h : 8*exp (1000*(1+L)^2)*exp (-((csLength L:ℝ)*(csTolerance L)^2/8)) ≤
      csTolerance L := by
    rw [mul_assoc,exp_neg,← div_eq_mul_inv,← exp_sub,← neg_sub,exp_neg,
      ← div_eq_mul_inv,csTolerance]
    rw [div_le_div_iff₀ (exp_pos _) (by positivity)]
    unfold csTolerance at he
    linarith
  linarith [mul_le_mul_of_nonneg_right h (Nat.cast_nonneg (α:=ℝ) X.card),
    mul_le_mul_of_nonneg_right hsize
      (exp_pos (-((csLength L:ℝ)*(csTolerance L)^2/8))).le]

lemma csDensityCost (L : ℝ) (hl : 0 ≤ L) :
    2*(2*exp (1000*(1+L)^2))^(csLength L) ≤ exp (10^19*(1+L)^6) := by
  have h2 : (2:ℝ) ≤ exp 1 := by linarith [add_one_le_exp 1]
  have hn := (csSizes L hl).2.2.2.2.2
  have h1 : (1:ℝ) ≤ (1+L)^2 := one_le_pow₀ (by linarith)
  have h2' : 1+1000*(1+L)^2 ≤ 1001*(1+L)^2 := by linarith
  have h6 : (1:ℝ) ≤ (1+L)^6 := one_le_pow₀ (by linarith)
  calc
    _ ≤ exp 1 * (exp 1 * exp (1000*(1+L)^2))^(csLength L) :=
      mul_le_mul h2 (pow_le_pow_left₀ (by positivity)
        (mul_le_mul_of_nonneg_right h2 (exp_pos _).le) _) (by positivity) (exp_pos _).le
    _ ≤ _ := by
      rw [← exp_add,← exp_nat_mul,← exp_add,exp_le_exp]
      linarith [mul_le_mul hn h2' (by positivity) (by positivity)]

lemma csDensity {G : Type} (X Y P T : Finset G) (hx : X.Nonempty)
    (L : ℝ) (hl : 0 ≤ L)
    (hsize : (Y.card : ℝ) ≤ 2 * exp (1000 * (1 + L) ^ 2) * X.card)
    (h : X.card ^ (csLength L) * P.card ≤ 2 * Y.card ^ (csLength L) * T.card) :
    exp (-(10:ℝ)^19*(1+L)^6)*(P.card:ℝ) ≤ (T.card:ℝ) := by
  have hx' := card_pos.mpr hx
  rw [neg_mul,exp_neg,inv_mul_eq_div,div_le_iff₀ (exp_pos _)]
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (X.card:ℝ)^(csLength L))
  calc
    _ ≤ 2*(Y.card:ℝ)^(csLength L)*T.card := by exact_mod_cast h
    _ ≤ 2*(2*exp (1000*(1+L)^2)*X.card)^(csLength L)*T.card := by
      gcongr
    _ ≤ _ := by
      rw [mul_pow]
      linarith [mul_le_mul_of_nonneg_right (csDensityCost L hl)
        (by positivity : 0 ≤ (X.card:ℝ)^(csLength L) * T.card)]

end
end RothNumberEstimate

end

section

open Real Finset
namespace RothNumberEstimate
noncomputable section

variable {M : ℕ}

lemma csMassEq (X : Finset (ZMod M)) (hx : X.Nonempty)
    (f : ZMod M → ℝ) (v : ZMod M) :
    (X.card:ℝ)*(∑ y ∈ X, csProfile X f (y-v)) =
    ∑ x ∈ X, ∑ y ∈ X, f (x-y+v) := by
  have hc := card_pos.mpr hx
  have e (x y : ZMod M) : x-(y-v) = x-y+v := by abel
  simp only [csProfile,e,← sum_div]
  rw [mul_div_cancel₀ _ (by positivity),sum_comm]

lemma csMassInitial (A X : Finset (ZMod M)) (hx : X.Nonempty) (m : ℝ)
    (hpop : 100 * (∑ x ∈ X, ∑ y ∈ X, if corr A (x - y) < 1.2 * m then (1 : ℝ) else 0) <
      (X.card : ℝ) ^ 2) :
    0.99*(X.card:ℝ)^2 < (X.card:ℝ) * ∑ y ∈ X,
      csProfile X (fun v => 1 - if corr A v < 1.2*m then (1:ℝ) else 0) y := by
  have e := csMassEq X hx (fun v => 1 - if corr A v < 1.2*m then (1:ℝ) else 0) 0
  simp only [sub_zero,add_zero,sum_sub_distrib,sum_const,nsmul_eq_mul,mul_one] at e
  linarith

lemma csMassShift (A X : Finset (ZMod M)) (hx : X.Nonempty) (m : ℝ) (hm : 0 < m)
    (v : ZMod M) (h : 0.986 * (X.card : ℝ) ^ 2 < (X.card : ℝ) * ∑ y ∈ X,
      csProfile X (fun v => 1 - if corr A v < 1.2 * m then (1 : ℝ) else 0) (y - v)) :
    1.18*m*(X.card:ℝ)^2 < ∑ x ∈ X, ∑ y ∈ X, corr A (x-y+v) := by
  let f := fun z => 1 - if corr A z < 1.2*m then (1:ℝ) else 0
  have hf (z) : 1.2*m*f z ≤ corr A z := by
    unfold f
    split
    · simp only [sub_self,mul_zero]
      exact Nat.cast_nonneg _
    · rw [sub_zero,mul_one]
      linarith
  have hc := card_pos.mpr hx
  change _ < (X.card:ℝ) * ∑ y ∈ X, csProfile X f (y-v) at h
  rw [csMassEq X hx] at h
  calc
    _ < 1.2*m*(0.986*(X.card:ℝ)^2) := by
      linarith [show 0 < m*(X.card:ℝ)^2 by positivity]
    _ < 1.2*m*∑ x ∈ X, ∑ y ∈ X, f (x-y+v) :=
      mul_lt_mul_of_pos_left h (by positivity)
    _ ≤ _ := by
      simp only [mul_sum]
      exact sum_le_sum fun _ _ => sum_le_sum fun _ _ => hf _

/-- Almost-periods for the local correlation. The same fibre works for every walk. -/
theorem csExtraction (A X P Y : Finset (ZMod M)) (m L : ℝ)
    (hx : X.Nonempty) (hp : P.Nonempty) (hm : 0 < m) (hl : 0 ≤ L)
    (hpop : 100 * (∑ x ∈ X, ∑ y ∈ X, if corr A (x - y) < 1.2 * m then (1 : ℝ) else 0) <
      (X.card : ℝ) ^ 2)
    (hsize : (Y.card : ℝ) ≤ 2 * exp (1000 * (1 + L) ^ 2) * X.card)
    (cover : ∀ x ∈ X, ∀ t ∈ P, x - t ∈ Y)
    (walk : ∀ (x : ZMod M), x ∈ X → ∀ (j : ℕ), j ≤ steps L →
       ∀ a b : Fin j → ZMod M, (∀ i, a i ∈ P) → (∀ i, b i ∈ P) →
         x+(∑ i, (a i-b i)) ∈ Y) :
    ∃ T ⊆ P, T.Nonempty ∧ exp (-(10:ℝ)^19*(1+L)^6)*(P.card:ℝ) ≤ (T.card:ℝ) ∧
      AvgHigh A X T (steps L) m := by
  let f := fun z => 1 - if corr A z < 1.2*m then (1:ℝ) else 0
  have hf (z) : 0 ≤ f z ∧ f z ≤ 1 := by unfold f ; split <;> simp
  obtain ⟨hk,hn,ht,hu,_,_⟩ := csSizes L hl
  obtain ⟨T,htp,htsize,z,good⟩ := csUniformWords X P Y hx hp f hf (csLength L)
    hn (csTolerance L) ht hu (csCost X Y L hl hsize) cover
  have hd := csDensity X Y P T hx L hl hsize htsize
  have hp' := card_pos.mpr hp
  have hpos : (0:ℝ) < T.card := lt_of_lt_of_le (by positivity) hd
  refine ⟨T,htp,card_pos.mp (by exact_mod_cast hpos),hd,?_⟩
  intro a b ha hb
  let v := ∑ i, (a i-b i)
  have he : (∑ i, (b i-a i)) = -v := by
    unfold v
    rw [← sum_neg_distrib]
    simp
  have hpath := csTrack X T Y f (csLength L) (steps L) (csTolerance L) z good
    (fun x hx' a b ha hb => walk x hx' (steps L) le_rfl a b
      (fun i => htp (ha i)) (fun i => htp (hb i))) b a hb ha
  have err : (steps L:ℝ)*(2*(2*csTolerance L*X.card)) = 0.004*X.card := by
    unfold csTolerance
    field_simp
    ring
  rw [he,err] at hpath
  have changeMass : (∑ y ∈ X, csProfile X f y) - (∑ y ∈ X, csProfile X f (y-v)) ≤
      0.004*X.card := by
    rw [← sum_sub_distrib]
    simp only [sub_eq_add_neg _ v]
    exact le_trans (le_abs_self _) ((abs_sum_le_sum_abs _ _).trans hpath)
  have hstart : 0.99*(X.card:ℝ)^2 < (X.card:ℝ) * ∑ y ∈ X, csProfile X f y :=
    csMassInitial A X hx m hpop
  apply csMassShift A X hx m hm v
  change _ < (X.card:ℝ) * ∑ y ∈ X, csProfile X f (y-v)
  linarith [mul_le_mul_of_nonneg_left changeMass (Nat.cast_nonneg (α:=ℝ) X.card)]

end
end RothNumberEstimate

end

section

open Real Finset
namespace RothNumberEstimate
noncomputable section

lemma depthBudget {L : ℝ} (hl : 0 ≤ L) :
    0 < depth L ∧ (depth L:ℝ) ≤ 10^23*(1+L)^6 ∧ 0 < steps L := by
  unfold depth steps
  refine ⟨by positivity,?_,by positivity⟩
  have hu : (1:ℝ) ≤ (1+L)^6 := one_le_pow₀ (by linarith)
  linarith [Nat.ceil_lt_add_one (by positivity : 0 ≤ (10:ℝ)^22*(1+L)^6)]

lemma tenExpBudget : (10:ℝ) ≤ exp (5/2) := by
  calc
    _ ≤ (1/10+1:ℝ)^25 := by norm_num
    _ ≤ (exp (1/10))^25 := pow_le_pow_left₀ (by positivity) (add_one_le_exp _) _
    _ = _ := by rw [← exp_nat_mul] ; norm_num

lemma expPowerBudget {L : ℝ} (hl : 0 ≤ L) (a b : ℕ) :
    (10:ℝ)^a * (1+L)^b ≤ exp ((a:ℝ)*(5/2) + (b:ℝ)*L) := by
  rw [exp_add,exp_nat_mul,exp_nat_mul]
  have hu : 1+L ≤ exp L := by linarith [add_one_le_exp L]
  exact mul_le_mul (pow_le_pow_left₀ (by positivity) tenExpBudget _)
    (pow_le_pow_left₀ (by positivity) hu _) (by positivity) (by positivity)

lemma thinBudget {S : Finset ℕ} {L ε : ℝ} (hl : 0 ≤ L) (hep : ε = exp (-L) / 10 ^ 6)
    (hs : (S.card : ℝ) ≤ 10 ^ 26 * (1 + L) ^ 7) :
    exp (-90*(1+L)) ≤ thin S ε := by
  have hu : (1:ℝ) ≤ (1+L)^7 := one_le_pow₀ (by linarith)
  have he : (10:ℝ)^6 * (100*(S.card+1:ℝ)) ≤ exp (-L-(-90*(1+L))) := by
    refine le_trans ?_ ((expPowerBudget hl 35 7).trans ?_)
    · linarith
    · rw [exp_le_exp]
      norm_num
      linarith
  rw [exp_sub,le_div_iff₀ (exp_pos _)] at he
  rw [thin,hep,le_div_iff₀ (by positivity),le_div_iff₀ (by positivity)]
  linarith

lemma thinLogBudget {S : Finset ℕ} {L ε : ℝ} (hl : 0 ≤ L) (hep : ε = exp (-L) / 10 ^ 6)
    (hs : (S.card : ℝ) ≤ 10 ^ 26 * (1 + L) ^ 7) :
    log (1/thin S ε) ≤ 90*(1+L) := by
  have hh := log_le_log (exp_pos _) (thinBudget hl hep hs)
  rw [log_exp] at hh
  rw [one_div,log_inv]
  linarith

lemma shrinkBudget {S : Finset ℕ} {L ε : ℝ} (hl : 0 ≤ L) (hep : ε = exp (-L) / 10 ^ 6)
    (hs : (S.card : ℝ) ≤ 10 ^ 26 * (1 + L) ^ 7) {D : ℕ} (hd : D = 1 ∨ D = steps L ∨ D = depth L) :
    exp (-160*(1+L)) * (200*D) ≤ thin S ε := by
  have hu : (1:ℝ) ≤ (1+L)^6 := one_le_pow₀ (by linarith)
  have hd' : (D:ℝ) ≤ 10^23*(1+L)^6 := by
    rcases hd with rfl|rfl|rfl
    · rw [Nat.cast_one] ; linarith
    · have h : 1+L ≤ (1+L)^6 := by
        simpa using pow_le_pow_right₀ (show 1 ≤ 1+L by linarith) (show 1 ≤ 6 by decide)
      unfold steps
      linarith [Nat.ceil_lt_add_one (by positivity : 0 ≤ 10*(1+L))]
    · exact (depthBudget hl).2.1
  have he : 200*(D:ℝ) ≤ exp (70*(1+L)) := by
    refine le_trans ?_ ((expPowerBudget hl 26 6).trans ?_)
    · linarith
    · rw [exp_le_exp]
      norm_num
      linarith
  refine (mul_le_mul_of_nonneg_left he (exp_pos _).le).trans ?_
  rw [← exp_add]
  refine le_trans ?_ (thinBudget hl hep hs)
  rw [exp_le_exp]
  linarith

lemma volumeFactorBudget {j : ℕ} {L w : ℝ} {S : Finset ℕ}
    (hl : 0 ≤ L) (hj : (j : ℝ) ≤ 200 * L) (hs : (S.card : ℝ) ≤ 10 ^ 26 * (1 + L) ^ 7)
    (hw : exp (-((j : ℝ) + 1) * 1000 * (1 + L)) ≤ w) :
    exp (-(10:ℝ)^32*(1+L)^9) ≤ (w/2)^S.card := by
  have h2 : (2:ℝ) ≤ exp 1 := by linarith [add_one_le_exp 1]
  have hw' : exp (-((j:ℝ)+1)*1000*(1+L)-1) ≤ w/2 := by
    rw [exp_sub]
    rw [div_le_div_iff₀ (exp_pos _) (by norm_num)]
    exact mul_le_mul hw h2 (by norm_num) (lt_of_lt_of_le (exp_pos _) hw).le
  have he : ((j:ℝ)+1)*1000*(1+L)+1 ≤ 10^6*(1+L)^2 := by
    nlinarith [mul_le_mul_of_nonneg_right hj (by positivity : 0 ≤ 1+L)]
  refine le_trans ?_ (pow_le_pow_left₀ (exp_pos _).le hw' S.card)
  rw [← exp_nat_mul,exp_le_exp]
  linarith [mul_le_mul hs he (by positivity) (by positivity)]

lemma volumeLogBudget {j : ℕ} {L w M B : ℝ} {S : Finset ℕ}
    (hl : 0 ≤ L) (hj : (j : ℝ) ≤ 200 * L) (hs : (S.card : ℝ) ≤ 10 ^ 26 * (1 + L) ^ 7)
    (hw : exp (-((j : ℝ) + 1) * 1000 * (1 + L)) ≤ w) (hm : 0 < M)
    (hvol : M * (w / 2) ^ S.card ≤ B) :
    log (M/B) ≤ 10^32*(1+L)^9 := by
  have h := (mul_le_mul_of_nonneg_left (volumeFactorBudget hl hj hs hw) hm.le).trans hvol
  have hb : 0 < B := lt_of_lt_of_le (by positivity) h
  rw [neg_mul,exp_neg,← div_eq_mul_inv,div_le_iff₀ (exp_pos _)] at h
  rw [log_le_iff_le_exp (by positivity),div_le_iff₀ hb,mul_comm (exp _)]
  exact h

lemma massBudget {N j : ℕ} {L w β B : ℝ} {S : Finset ℕ} (hn : 2 ≤ N)
    (hl : 0 ≤ L) (hj : (j : ℝ) ≤ 200 * L) (hs : (S.card : ℝ) ≤ 10 ^ 26 * (1 + L) ^ 7)
    (hw : exp (-((j : ℝ) + 1) * 1000 * (1 + L)) ≤ w) (hb : 0.98 * exp (-L) ≤ β)
    (hvol : (((2 * N + 1 : ℕ) : ℝ)) * (w / 2) ^ S.card ≤ B)
    (hbig : 10 ^ 40 * (1 + L) ^ 9 < log N) : 100 ≤ β * (β * B) := by
  have hn' : 0 < (N:ℝ) := by exact_mod_cast (show 0 < N by omega)
  have h2 : (2:ℝ) ≤ exp 1 := by linarith [add_one_le_exp 1]
  have he : exp (-L-1) ≤ β := by
    refine le_trans ?_ hb
    rw [exp_sub,div_le_iff₀ (exp_pos _)]
    linarith [mul_le_mul_of_nonneg_left h2 (exp_pos (-L)).le,exp_pos (-L)]
  have he' : exp (log N+(-(10:ℝ)^32*(1+L)^9)) ≤ B := by
    rw [exp_add,exp_log hn']
    exact (mul_le_mul (by exact_mod_cast (show N ≤ 2*N+1 by omega))
      (volumeFactorBudget hl hj hs hw) (exp_pos _).le (by positivity)).trans hvol
  have h9 : 1+L ≤ (1+L)^9 := by
    simpa using pow_le_pow_right₀ (show 1 ≤ 1+L by linarith) (show 1 ≤ 9 by decide)
  have hb' : 0 ≤ β := (exp_pos _).le.trans he
  calc
    _ ≤ exp (5/2)*exp (5/2) := by
      convert mul_le_mul tenExpBudget tenExpBudget (by norm_num) (exp_pos _).le using 1
      norm_num
    _ ≤ exp (-L-1)*(exp (-L-1)*exp (log N+(-(10:ℝ)^32*(1+L)^9))) := by
      simp only [← exp_add,exp_le_exp]
      linarith
    _ ≤ _ := mul_le_mul he (mul_le_mul he he' (exp_pos _).le hb') (by positivity) hb'

end
end RothNumberEstimate

end

section

open Real Finset
namespace RothNumberEstimate
noncomputable section

variable {M : ℕ} [NeZero M] {S : Finset ℕ} {r p ε L : ℝ}

lemma handoffSum {j : ℕ} {f : Fin j → ZMod M}
    (hf : ∀ i, f i ∈ ball M S p) : (∑ i, f i) ∈ ball M S (j*p) := by
  have aux (I : Finset (Fin j)) : (∑ i ∈ I, f i) ∈ ball M S (I.card*p) := by
    induction I using Finset.induction_on with
    | empty => simp only [sum_empty,card_empty,Nat.cast_zero,zero_mul] ; exact ball_zero S le_rfl
    | @insert i I hi ih =>
      rw [sum_insert hi,card_insert_of_notMem hi,Nat.cast_add,Nat.cast_one,add_mul,one_mul,
        add_comm ((I.card:ℝ)*p)]
      exact ball_add (hf i) ih
  simpa only [card_univ,Fintype.card_fin] using aux univ

lemma handoffSize (hr : 0 < r) (he : 0 < ε) (he1 : ε ≤ 1) (hrg : Reg M S r ε) :
    (ball M S ((1+thin S ε)*r)).card ≤ 2*(ball M S r).card := by
  have h := reg_large hr he hrg
  have hh := h.trans (mul_le_mul_of_nonneg_right
    (by linarith : 1+ε ≤ 2) (Nat.cast_nonneg _))
  exact_mod_cast hh

omit [NeZero M] in
lemma handoffRatio {D : ℕ} (hd0 : 0 < D) (hd : D = 1 ∨ D = steps L ∨ D = depth L)
    (hl : 0 ≤ L) (hs : (S.card : ℝ) ≤ 10 ^ 26 * (1 + L) ^ 7)
    (hep : ε = exp (-L) / 10 ^ 6) (he1 : ε ≤ 1) (hr : 0 < r)
    (hlo : thin S ε * r / (200 * D) ≤ p) (hhi : p ≤ thin S ε * r / (100 * D)) :
    exp (-160*(1+L))*r ≤ p ∧ p ≤ r ∧ 100*D*p ≤ thin S ε*r := by
  have hh := (le_div_iff₀ (by positivity : 0 < 100*(D:ℝ))).mp hhi
  have hp : exp (-160*(1+L))*r ≤ p := by
    apply le_trans _ hlo
    rw [le_div_iff₀ (by positivity)]
    linarith [mul_le_mul_of_nonneg_right (shrinkBudget hl hep hs hd) hr.le]
  have hp' : 0 < p := lt_of_lt_of_le (by positivity) hp
  have hd' : (1:ℝ) ≤ D := by exact_mod_cast hd0
  refine ⟨hp,?_,by linarith⟩
  nlinarith [mul_le_mul_of_nonneg_right (thin_le S he1) hr.le]

lemma handoffSelect (M : ℕ) [NeZero M]
    (reg : ∀ (M : ℕ) [NeZero M] (S : Finset ℕ) {R ε : ℝ}, 0 < R → 0 < ε → ε ≤ 1 →
      ∃ w : ℝ, R / 2 ≤ w ∧ w ≤ R ∧ Reg M S w ε)
    {D : ℕ} (hd0 : 0 < D) (hd : D = 1 ∨ D = steps L ∨ D = depth L)
    (hl : 0 ≤ L) (hs : (S.card : ℝ) ≤ 10 ^ 26 * (1 + L) ^ 7)
    (hep : ε = exp (-L) / 10 ^ 6) (he : 0 < ε) (he1 : ε ≤ 1) (hr : 0 < r) :
    ∃ p : ℝ, 0 < p ∧ exp (-160*(1+L))*r ≤ p ∧ p ≤ r ∧
      100*D*p ≤ thin S ε*r ∧ Reg M S p ε := by
  have h := thin_pos S he
  let R := thin S ε*r/(100*D)
  obtain ⟨p,hlo,hhi,hg⟩ := reg M S (by unfold R ; positivity : 0 < R) he he1
  have hh : thin S ε*r/(200*D) ≤ p := by
    refine le_trans (le_of_eq ?_) hlo
    unfold R
    ring
  obtain ⟨a,b,c⟩ := handoffRatio hd0 hd hl hs hep he1 hr hh hhi
  exact ⟨p,lt_of_lt_of_le (by positivity) a,a,b,c,hg⟩

lemma handoffFront (A X : Finset (ZMod M)) (m : ℝ)
    (hl : 0 ≤ L) (hx : X.Nonempty) (hm : 0 < m)
    (he : 0 < ε) (he1 : ε ≤ 1) (hr : 0 < r) (hrg : Reg M S r ε)
    (hp : 0 < p) (hpr : 100 * steps L * p ≤ thin S ε * r)
    (hX : ∀ x ∈ X, x ∈ ball M S ((1 + thin S ε / 2) * r))
    (hden : exp (-1000 * (1 + L) ^ 2) * (ball M S r).card ≤ (X.card : ℝ))
    (hpop : 100 * (∑ x ∈ X, ∑ y ∈ X, if corr A (x - y) <
        1.2 * m then (1 : ℝ) else 0) < (X.card : ℝ) ^ 2) :
    ∃ T ⊆ ball M S p, T.Nonempty ∧
      exp (-(10:ℝ)^19*(1+L)^6)*((ball M S p).card:ℝ) ≤ (T.card:ℝ) ∧
      AvgHigh A X T (steps L) m := by
  let Y := ball M S ((1+thin S ε)*r)
  have hy : (Y.card:ℝ) ≤ 2*((ball M S r).card:ℝ) := by
    unfold Y
    exact_mod_cast handoffSize hr he he1 hrg
  have hs : (Y.card:ℝ) ≤ 2*exp (1000*(1+L)^2)*X.card := by
    rw [neg_mul,exp_neg,inv_mul_eq_div,div_le_iff₀ (exp_pos _)] at hden
    linarith
  refine csExtraction A X (ball M S p) Y m L hx ⟨0,ball_zero S hp.le⟩ hm hl hpop hs ?_ ?_
  · intro x hx' t ht
    have hk : (1:ℝ) ≤ steps L := by exact_mod_cast (depthBudget hl).2.2
    refine ball_mono M S ?_ (ball_sub (hX x hx') ht)
    linarith [mul_le_mul_of_nonneg_right hk hp.le]
  · intro x hx' j hj a b ha hb
    have hj' : (j:ℝ) ≤ steps L := by exact_mod_cast hj
    have hsum : (∑ i, (a i-b i)) ∈ ball M S (j*(p+p)) :=
      handoffSum (fun i => ball_sub (ha i) (hb i))
    refine ball_mono M S ?_ (ball_add (hX x hx') hsum)
    linarith [mul_le_mul_of_nonneg_right hj' hp.le,Nat.cast_nonneg (α:=ℝ) j,
      mul_nonneg (Nat.cast_nonneg (α:=ℝ) j) hp.le]

end
end RothNumberEstimate

end

section

open Finset
open scoped ComplexConjugate
namespace RothNumberEstimate.CF
noncomputable section

variable {M : ℕ} [NeZero M]

def phase (a x : ZMod M) : ℂ :=
  Complex.exp ((↑(a*x).val / (M:ℂ)) * (2 * Real.pi * Complex.I))

omit [NeZero M] in
lemma phase_symm (a x : ZMod M) : phase a x = phase x a := by
  simp only [phase,mul_comm a]

omit [NeZero M] in
@[simp] lemma phase_zero (a : ZMod M) : phase a 0 = 1 := by simp [phase]

omit [NeZero M] in
@[simp] lemma zero_phase (a : ZMod M) : phase 0 a = 1 := by simp [phase]

@[simp] lemma phase_norm (a x : ZMod M) : ‖phase a x‖ = 1 := by
  have h : (↑(a*x).val / (M:ℂ)) * (2 * Real.pi * Complex.I) =
      (((((a*x).val : ℝ) / M)*(2*Real.pi) : ℝ):ℂ)*Complex.I := by push_cast ; ring
  rw [phase,h,Complex.norm_exp]
  simp

lemma phase_add (a x y : ZMod M) : phase a (x+y) = phase a x * phase a y := by
  have hM : (M : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne M
  have h : (a*(x+y)).val = ((a*x).val+(a*y).val)%M := by
    have e : (((a*x).val+(a*y).val:ℕ) : ZMod M) = a*(x+y) := by
      simp [mul_add]
    rw [← e,ZMod.val_natCast]
  let q := ((a*x).val+(a*y).val)/M
  have hq : (a*(x+y)).val + M*q = (a*x).val+(a*y).val := by
    rw [h]
    exact Nat.mod_add_div _ _
  have hq' : ((a*(x+y)).val:ℂ) + (M:ℂ)*q = (↑(a*x).val:ℂ)+(↑(a*y).val:ℂ) := by
    exact_mod_cast hq
  let c : ℂ := 2 * Real.pi * Complex.I
  have hh : (↑(a*x).val / (M:ℂ))*c+(↑(a*y).val/(M:ℂ))*c =
      (↑(a*(x+y)).val/(M:ℂ))*c + q*c := by
    rw [← add_mul,← add_div,← hq']
    field_simp
  have hper : Complex.exp (q*c) = 1 := by
    rw [Complex.exp_nat_mul]
    simp [c,Complex.exp_two_pi_mul_I]
  unfold phase
  rw [← Complex.exp_add,hh,Complex.exp_add,hper,mul_one]

lemma phase_add_left (a b x : ZMod M) : phase (a+b) x = phase a x * phase b x := by
  rw [phase_symm,phase_add,phase_symm x a,phase_symm x b]

lemma phase_neg (a x : ZMod M) : phase a (-x) = conj (phase a x) := by
  have hn : phase a x ≠ 0 := Complex.exp_ne_zero _
  apply mul_left_cancel₀ hn
  rw [← phase_add,add_neg_cancel,phase_zero,Complex.mul_conj]
  simp [Complex.normSq_eq_norm_sq]

lemma phase_sub (a x y : ZMod M) :
    phase a (x-y) = phase a x * conj (phase a y) := by
  rw [sub_eq_add_neg,phase_add,phase_neg]

lemma phase_sub_left (a b x : ZMod M) :
    phase (a-b) x = phase a x * conj (phase b x) := by
  rw [phase_symm,phase_sub,phase_symm x a,phase_symm x b]

lemma phase_sum {ι : Type} (a : ZMod M) (s : Finset ι) (f : ι → ZMod M) :
    phase a (∑ i ∈ s, f i) = ∏ i ∈ s, phase a (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih => rw [sum_insert hi,prod_insert hi,phase_add,ih]

lemma phase_one_ne {a : ZMod M} (ha : a ≠ 0) : phase a 1 ≠ 1 := by
  intro h
  rw [phase,mul_one] at h
  obtain ⟨k,hk⟩ := Complex.exp_eq_one_iff.mp h
  have hp : (2 * (Real.pi:ℂ) * Complex.I) ≠ 0 := by
    have : (Real.pi:ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    exact mul_ne_zero (mul_ne_zero (by norm_num) this) Complex.I_ne_zero
  have e : (a.val:ℂ)/(M:ℂ) = (k:ℂ) := mul_right_cancel₀ hp (by linear_combination hk)
  have he : (a.val:ℝ)/(M:ℝ) = k := by
    apply Complex.ofReal_injective
    push_cast
    exact e
  have hm : 0 < (M:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne M)
  have hlt : (a.val:ℝ) < M := by exact_mod_cast a.val_lt
  have hv : a.val ≠ 0 := by
    intro hz
    apply ha
    rw [← ZMod.natCast_zmod_val a,hz,Nat.cast_zero]
  have h1 : (0:ℝ) < k := by rw [← he] ; positivity
  have h2 : (k:ℝ) < 1 := by rw [← he,div_lt_iff₀ hm,one_mul] ; exact hlt
  have : (0:ℤ) < k := by exact_mod_cast h1
  have : k < (1:ℤ) := by exact_mod_cast h2
  omega

lemma orth (a : ZMod M) :
    ∑ x : ZMod M, phase a x = if a = 0 then (M:ℂ) else 0 := by
  by_cases ha : a = 0
  · simp [ha,ZMod.card]
  rw [ite_eq_right ha]
  have h : (∑ x : ZMod M, phase a x) * phase a 1 = ∑ x : ZMod M, phase a x := by
    rw [sum_mul]
    simp_rw [← phase_add]
    exact Equiv.sum_comp (Equiv.addRight 1) (phase a)
  exact (mul_eq_zero.mp (show (∑ x : ZMod M, phase a x)*(phase a 1-1) = 0 by
    rw [mul_sub,h,mul_one,sub_self])).resolve_right (sub_ne_zero.mpr (phase_one_ne ha))

def coeff (S : Finset (ZMod M)) (a : ZMod M) := ∑ x ∈ S, phase a x

lemma coeff_bound (S : Finset (ZMod M)) (a : ZMod M) : ‖coeff S a‖ ≤ S.card := by
  unfold coeff
  simpa using norm_sum_le S (phase a)

def large (S : Finset (ZMod M)) (a : ZMod M) := (S.card:ℝ)/2 ≤ ‖coeff S a‖

lemma words (S : Finset (ZMod M)) (n : ℕ) (a : ZMod M) :
    (∑ w : Fin n → ↥S, phase a (∑ i, (w i : ZMod M))) = coeff S a ^ n := by
  have h : (∏ _i : Fin n, ∑ x : ↥S, phase a (x : ZMod M)) =
      ∑ w : Fin n → ↥S, ∏ i, phase a (w i : ZMod M) := by
    exact Fintype.prod_sum (fun (_ : Fin n) (x : ↥S) => phase a (x : ZMod M))
  simp_rw [phase_sum]
  rw [← h]
  simp [coeff,sum_attach]
end
end RothNumberEstimate.CF

end

section

open Finset
namespace RothNumberEstimate
noncomputable section

def overlap {α β : Type} (Z : Finset β) (B : β → α → Bool) (x y : α) : ℝ :=
  ∑ z ∈ Z, if B z x && B z y then (1:ℝ) else 0

def potential {α β : Type} (Z : Finset β) (B : β → α → Bool)
    (R : α → α → ℝ) (C : Finset α) (p : ℕ) :=
  ∑ x ∈ C, ∑ y ∈ C, R x y * overlap Z B x y ^ p

theorem signedSift {α β : Type} (Z : Finset β) (hz : Z.Nonempty) (B : β → α → Bool)
    (R : α → α → ℝ) (p : ℕ) (C : Finset α) :
    ∃ U ⊆ C, potential Z B R C p ≤ (Z.card : ℝ)^p * (∑ x ∈ U, ∑ y ∈ U, R x y) := by
  induction p generalizing C with
  | zero => exact ⟨C,Subset.refl _,by simp [potential]⟩
  | succ p ih =>
    let F := fun z => C.filter fun x => B z x
    have split : potential Z B R C (p+1) = ∑ z ∈ Z, potential Z B R (F z) p := by
      unfold potential
      simp only [F,sum_filter]
      have move (z : β) (x : α) :
          (if B z x then ∑ y ∈ C, (if B z y then R x y * overlap Z B x y ^ p else 0) else 0) =
            ∑ y ∈ C, if B z x then (if B z y then R x y * overlap Z B x y ^ p else 0) else 0 := by
        cases B z x <;> simp
      simp_rw [move]
      conv_rhs => rw [sum_comm]
      refine sum_congr rfl fun x _ => ?_
      conv_rhs => rw [sum_comm]
      refine sum_congr rfl fun y _ => ?_
      rw [pow_succ,← mul_assoc]
      conv_lhs => rhs; unfold overlap
      rw [mul_sum]
      refine sum_congr rfl fun z _ => ?_
      cases B z x <;> cases B z y <;> simp
    obtain ⟨z,hz',hm⟩ := exists_max_image Z (fun z => potential Z B R (F z) p) hz
    obtain ⟨U,hu,h⟩ := ih (F z)
    refine ⟨U,hu.trans (filter_subset _ _),?_⟩
    rw [split,pow_succ',mul_assoc]
    calc
      _ ≤ ∑ _w ∈ Z, potential Z B R (F z) p := sum_le_sum hm
      _ = (Z.card:ℝ) * potential Z B R (F z) p := by simp
      _ ≤ _ := mul_le_mul_of_nonneg_left h (by positivity)
end
end RothNumberEstimate

end

section

open Finset
namespace RothNumberEstimate
noncomputable section

theorem popularFibre {α β : Type} (Z : Finset β) (hz : Z.Nonempty) (B : β → α → Bool)
    (p : ℕ) (C : Finset α) (bad : α → α → ℝ)
    (hn : ∀ x ∈ C, ∀ y ∈ C, 0 ≤ bad x y) (q L : ℝ) (hq : 0 ≤ q) (hl : 0 < L)
    (h : (Z.card : ℝ) ^ p * L ≤ potential Z B (fun x y => 1 - q * bad x y) C p) :
    ∃ U ⊆ C, L ≤ (U.card:ℝ)^2 ∧ q * (∑ x ∈ U, ∑ y ∈ U, bad x y) < (U.card:ℝ)^2 := by
  obtain ⟨U,hu,he⟩ := signedSift Z hz B (fun x y => 1-q*bad x y) p C
  have hp : 0 < (Z.card:ℝ)^p := by
    have := card_pos.mpr hz
    positivity
  have hh := le_of_mul_le_mul_left (h.trans he) hp
  have e : (∑ x ∈ U, ∑ y ∈ U, (1-q*bad x y)) =
      (U.card:ℝ)^2-q*(∑ x ∈ U, ∑ y ∈ U, bad x y) := by
    simp only [sum_sub_distrib,← mul_sum]
    simp [pow_two]
  rw [e] at hh
  have b : 0 ≤ ∑ x ∈ U, ∑ y ∈ U, bad x y :=
    sum_nonneg fun x hx => sum_nonneg fun y hy => hn x (hu hx) y (hu hy)
  exact ⟨U,hu,by linarith [mul_nonneg hq b],by linarith⟩
end
end RothNumberEstimate

end

section

open Finset
namespace RothNumberEstimate
noncomputable section

def gram {α β γ : Type} (C : Finset α) (D : Finset β) (Z : Finset γ)
    (F : α → γ → ℝ) (G : β → γ → ℝ) (a : α → ℝ) (b : β → ℝ) (p : ℕ) :=
  ∑ x ∈ C, ∑ y ∈ D, a x * b y * (∑ z ∈ Z, F x z * G y z)^p

theorem gramSucc {α β γ : Type} (C : Finset α) (D : Finset β) (Z : Finset γ)
    (F : α → γ → ℝ) (G : β → γ → ℝ) (a : α → ℝ) (b : β → ℝ) (p : ℕ) :
    gram C D Z F G a b (p+1) = ∑ z ∈ Z,
      gram C D Z F G (fun x => a x*F x z) (fun y => b y*G y z) p := by
  unfold gram
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun y _ => ?_
  rw [pow_succ,← mul_assoc,mul_sum]
  refine sum_congr rfl fun z _ => ?_
  ring
end
end RothNumberEstimate

end

section

open Finset
namespace RothNumberEstimate
noncomputable section

theorem gramPositive {α γ : Type} (C : Finset α) (Z : Finset γ)
    (F : α → γ → ℝ) (p : ℕ) (a : α → ℝ) :
    0 ≤ gram C C Z F F a a p := by
  induction p generalizing a with
  | zero =>
    have e : gram C C Z F F a a 0 = (∑ x ∈ C, a x)^2 := by
      simp only [gram,pow_zero,mul_one,pow_two,← mul_sum,← sum_mul]
    rw [e]
    exact sq_nonneg _
  | succ p ih =>
    rw [gramSucc]
    exact sum_nonneg fun _ _ => ih _

theorem tensorCompare {α β γ : Type} (C : Finset α) (D : Finset β) (Z : Finset γ)
    (F : α → γ → ℝ) (G : β → γ → ℝ) (p : ℕ) (a : α → ℝ) (b : β → ℝ) :
    2 * gram C D Z F G a b p ≤ gram C C Z F F a a p + gram D D Z G G b b p := by
  induction p generalizing a b with
  | zero =>
    simp only [gram,pow_zero,mul_one,← mul_sum,← sum_mul]
    nlinarith [sq_nonneg ((∑ x ∈ C, a x) - ∑ y ∈ D, b y)]
  | succ p ih =>
    rw [gramSucc,gramSucc,gramSucc,mul_sum,← sum_add_distrib]
    exact sum_le_sum fun z _ => ih (fun x => a x*F x z) (fun y => b y*G y z)
end
end RothNumberEstimate

end

section

open Finset
namespace RothNumberEstimate
noncomputable section

theorem shiftMoment {α γ : Type} (C : Finset α) (Z : Finset γ)
    (F : α → γ → ℝ) (p j : ℕ) (hj : j ≤ p) :
    (Nat.choose p j:ℝ) * gram C C Z F F (fun _ => 1) (fun _ => 1) j ≤
      ∑ x ∈ C, ∑ y ∈ C, ((∑ z ∈ Z, F x z * F y z)+1)^p := by
  let T := fun i => (Nat.choose p i:ℝ) * gram C C Z F F (fun _ => 1) (fun _ => 1) i
  have hp (i : ℕ) (_ : i ∈ range (p+1)) : 0 ≤ T i :=
    mul_nonneg (by positivity) (gramPositive _ _ _ _ _)
  apply (single_le_sum hp (show j ∈ range (p+1) from mem_range.mpr (by omega))).trans
  apply le_of_eq
  simp only [T,gram,mul_sum,one_mul]
  rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun y _ => ?_
  rw [add_pow]
  exact sum_congr rfl fun i _ => by rw [one_pow,mul_one,mul_comm]
end
end RothNumberEstimate

end

section

open Finset
namespace RothNumberEstimate
noncomputable section

theorem manyPairs {α β : Type} (C : Finset α) (Z : Finset β) (hz : Z.Nonempty)
    (B : β → α → Bool) (p : ℕ) (q t L : ℝ) (hq : 0 ≤ q) (ht0 : 0 ≤ t) (hl : 0 < L)
    (mass : (Z.card : ℝ) ^ p * L + (C.card : ℝ) ^ 2 * (q * t ^ p) ≤
      ∑ x ∈ C, ∑ y ∈ C, overlap Z B x y ^ p) :
    ∃ U ⊆ C, L ≤ (U.card:ℝ)^2 ∧
      q*(∑ x ∈ U, ∑ y ∈ U, if overlap Z B x y < t then (1:ℝ) else 0) < (U.card:ℝ)^2 := by
  let bad := fun x y => if overlap Z B x y < t then (1:ℝ) else 0
  have hn (x : α) (_ : x ∈ C) (y : α) (_ : y ∈ C) : 0 ≤ bad x y := by
    unfold bad
    split <;> norm_num
  apply popularFibre Z hz B p C bad hn q L hq hl
  have point (x y : α) : overlap Z B x y ^ p - q*t^p ≤
      (1-q*bad x y)*overlap Z B x y ^ p := by
    have h : 0 ≤ overlap Z B x y := by
      unfold overlap
      exact sum_nonneg fun _ _ => by split <;> norm_num
    unfold bad
    split
    next ht =>
      have := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h ht.le p) hq
      linarith
    next _ =>
      have := mul_nonneg hq (pow_nonneg ht0 p)
      linarith
  unfold potential
  refine le_trans ?_ (sum_le_sum fun x _ => sum_le_sum fun y _ => point x y)
  simp only [sum_sub_distrib,sum_const,nsmul_eq_mul]
  linarith

theorem rieszMean {α β : Type} (T : Finset α) (C : Finset β) (g : α → β → ℝ)
    (hg : ∀ x ∈ T, ∀ i ∈ C, |g x i| ≤ 1)
    (h : ∀ i ∈ C, (T.card : ℝ) / 2 ≤ ∑ x ∈ T, g x i) :
    (T.card:ℝ)*Real.exp (C.card/32) ≤
      ∑ x ∈ T, ∏ i ∈ C, (1+g x i/8) := by
  let L : ℝ := C.card/32
  let s := fun x => ∑ i ∈ C, (g x i/8-1/32)
  have hl : (T.card:ℝ)*L ≤ ∑ x ∈ T, s x := by
    unfold s
    rw [sum_comm]
    calc
      _ = ∑ _i ∈ C, (T.card:ℝ)/32 := by simp [L] ; ring
      _ ≤ _ := by
        refine sum_le_sum fun i hi => ?_
        rw [sum_sub_distrib,← sum_div,sum_const,nsmul_eq_mul]
        linarith [h i hi]
  have point (x : α) (hx : x ∈ T) :
      Real.exp L*(s x-L+1) ≤ ∏ i ∈ C, (1+g x i/8) := by
    calc
      _ ≤ Real.exp L * Real.exp (s x-L) :=
        mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) (Real.exp_pos _).le
      _ = Real.exp (s x) := by rw [← Real.exp_add,show L+(s x-L)=s x by ring]
      _ ≤ _ := by
        unfold s
        rw [Real.exp_sum]
        have factor (i : β) (hi : i ∈ C) :
            Real.exp (g x i/8-1/32) ≤ 1+g x i/8 := by
          obtain ⟨hl',hu⟩ := abs_le.mp (hg x hx i hi)
          refine le_trans (Real.exp_le_exp.mpr ?_) (betFactor (g x i/8) (by
            rw [abs_le]
            constructor <;> linarith))
          nlinarith
        have aux (D : Finset β) (hD : D ⊆ C) :
            ∏ i ∈ D, Real.exp (g x i/8-1/32) ≤ ∏ i ∈ D, (1+g x i/8) := by
          classical
          induction D using Finset.induction_on with
          | empty => simp
          | @insert i D hi ih =>
            rw [prod_insert hi,prod_insert hi]
            have a := factor i (hD (mem_insert_self _ _))
            exact mul_le_mul a (ih ((subset_insert _ _).trans hD))
              (prod_nonneg fun _ _ => (Real.exp_pos _).le) ((Real.exp_pos _).le.trans a)
        exact aux C (Subset.refl _)
  apply le_trans _ (sum_le_sum point)
  rw [← mul_sum,mul_comm (T.card:ℝ)]
  apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
  rw [sum_add_distrib,sum_sub_distrib,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul]
  linarith

theorem powerSplit (v o m δ : ℝ) (p : ℕ) (ho : 0 ≤ o) (hm : 0 ≤ m) (hd : 0 ≤ δ)
    (h : |v| ≤ o + δ * m) :
    v^p ≤ (1+δ)^p*(o^p+m^p) := by
  apply (le_abs_self (v^p)).trans
  rw [abs_pow]
  rcases le_total m o with hmo|hom
  · have hh : |v| ≤ (1+δ)*o := by nlinarith
    apply (pow_le_pow_left₀ (abs_nonneg _) hh p).trans
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (pow_nonneg hm p)) (by positivity)
  · have hh : |v| ≤ (1+δ)*m := by linarith
    apply (pow_le_pow_left₀ (abs_nonneg _) hh p).trans
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (pow_nonneg ho p)) (by positivity)

theorem gramToFibre {α β γ : Type} (C : Finset α) (Z : Finset β) (hz : Z.Nonempty)
    (B : β → α → Bool) (I : Finset γ) (F : α → γ → ℝ)
    (p j : ℕ) (hj : j ≤ p) (m δ q t L : ℝ)
    (hm : 0 ≤ m) (hd : 0 ≤ δ) (hq : 0 ≤ q) (ht : 0 ≤ t) (hl : 0 < L)
    (edge : ∀ x ∈ C, ∀ y ∈ C, |m * ((∑ i ∈ I, F x i * F y i) + 1)| ≤ overlap Z B x y + δ * m)
    (high : (1 + δ) ^ p * ((Z.card : ℝ) ^ p * L + (C.card : ℝ) ^ 2 * (q * t ^ p) +
      (C.card : ℝ) ^ 2 * m ^ p)
      ≤ m ^ p * ((Nat.choose p j : ℝ) * gram C C I F F (fun _ => 1) (fun _ => 1) j)) :
    ∃ U ⊆ C, L ≤ (U.card:ℝ)^2 ∧
      q*(∑ x ∈ U, ∑ y ∈ U, if overlap Z B x y < t then (1:ℝ) else 0) < (U.card:ℝ)^2 := by
  apply manyPairs C Z hz B p q t L hq ht hl
  have hh := high.trans (mul_le_mul_of_nonneg_left
    (shiftMoment C I F p j hj) (pow_nonneg hm p))
  have top : m^p * (∑ x ∈ C, ∑ y ∈ C, ((∑ i ∈ I, F x i * F y i)+1)^p) ≤
      (1+δ)^p * (∑ x ∈ C, ∑ y ∈ C, (overlap Z B x y ^ p + m^p)) := by
    rw [mul_sum,mul_sum]
    refine sum_le_sum fun x hx => ?_
    rw [mul_sum,mul_sum]
    refine sum_le_sum fun y hy => ?_
    have ho : 0 ≤ overlap Z B x y := by
      unfold overlap
      exact sum_nonneg fun _ _ => by split <;> norm_num
    rw [← mul_pow]
    exact powerSplit _ _ _ _ p ho hm hd (edge x hx y hy)
  have he := le_of_mul_le_mul_left (hh.trans top) (by positivity : 0 < (1+δ)^p)
  simp only [sum_add_distrib,sum_const,nsmul_eq_mul] at he
  linarith
end
end RothNumberEstimate

end

section

open Finset
open scoped ComplexConjugate
namespace RothNumberEstimate.CF
noncomputable section

variable {M : ℕ} [NeZero M]

def orient (z : ℂ) : ℂ := conj z / (‖z‖ : ℂ)

lemma orient_norm (z : ℂ) : ‖orient z‖ ≤ 1 := by
  simp only [orient,norm_div,RCLike.norm_conj,Complex.norm_real,norm_norm]
  by_cases h : z = 0
  · simp [h]
  · rw [div_self (norm_ne_zero_iff.mpr h)]

lemma orient_re (z : ℂ) : (orient z * z).re = ‖z‖ := by
  by_cases h : z = 0
  · simp [h]
  have hn : (‖z‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr h
  have he : orient z * z = (‖z‖ : ℂ) := by
    rw [orient,div_mul_eq_mul_div,mul_comm (conj z),Complex.mul_conj,
      Complex.normSq_eq_norm_sq,div_eq_iff hn]
    push_cast
    ring
  rw [he,Complex.ofReal_re]

def aligned (T : Finset (ZMod M)) (x a : ZMod M) : ℝ :=
  (orient (coeff T a) * phase a x).re

lemma aligned_bound (T : Finset (ZMod M)) (x a : ZMod M) : |aligned T x a| ≤ 1 := by
  refine (Complex.abs_re_le_norm _).trans ?_
  rw [norm_mul,phase_norm,mul_one]
  exact orient_norm _

def rf (T Λ : Finset (ZMod M)) (x : ZMod M) :=
  ∏ a ∈ Λ, (1+aligned T x a/8)

lemma rf_nonneg (T Λ : Finset (ZMod M)) (x : ZMod M) : 0 ≤ rf T Λ x := by
  exact prod_nonneg fun a _ => by linarith [(abs_le.mp (aligned_bound T x a)).1]

lemma rf_lower (T Λ : Finset (ZMod M)) (h : ∀ a ∈ Λ, large T a) :
    (T.card:ℝ)*Real.exp (Λ.card/32) ≤ ∑ x ∈ T, rf T Λ x := by
  refine rieszMean T Λ (aligned T) (fun x _ a _ => aligned_bound T x a) ?_
  intro a ha
  unfold aligned
  rw [← Complex.re_sum,← mul_sum]
  change _ ≤ (orient (coeff T a) * coeff T a).re
  rw [orient_re]
  exact h a ha

variable {Ω : Type} [Fintype Ω]

def spec (p : Ω → ZMod M) (T Λ : Finset (ZMod M)) (b : ZMod M) :=
  ∑ i, (rf T Λ (p i) : ℂ) * phase b (p i)

lemma spec_insert (p : Ω → ZMod M) (T Λ : Finset (ZMod M)) (a b : ZMod M)
    (ha : a ∉ Λ) :
    spec p T (insert a Λ) b - spec p T Λ b =
      (orient (coeff T a) * spec p T Λ (b+a) +
        conj (orient (coeff T a)) * spec p T Λ (b-a)) / 16 := by
  unfold spec
  rw [← sum_sub_distrib,mul_sum,mul_sum,← sum_add_distrib,sum_div]
  refine sum_congr rfl fun i _ => ?_
  let z := orient (coeff T a) * phase a (p i)
  have hc : (↑(aligned T (p i) a) : ℂ) = (z+conj z)/2 := by
    change (↑z.re : ℂ) = _
    rw [Complex.add_conj]
    push_cast
    ring
  unfold rf
  rw [prod_insert ha,phase_add_left,phase_sub_left]
  push_cast
  rw [hc]
  unfold z
  rw [map_mul]
  ring

lemma spec_change (p : Ω → ZMod M) (T Λ : Finset (ZMod M)) (a b : ZMod M)
    (ha : a ∉ Λ) {E : ℝ}
    (h : ‖spec p T Λ (b + a)‖ ≤ E) (h' : ‖spec p T Λ (b - a)‖ ≤ E) :
    ‖spec p T (insert a Λ) b‖ ≤ ‖spec p T Λ b‖ + E := by
  have hi : ∀ u v : ℂ, ‖u‖ ≤ ‖v‖ + ‖u-v‖ := by
    intro u v
    simpa [add_comm v (u-v)] using norm_add_le v (u-v)
  refine (hi _ (spec p T Λ b)).trans (add_le_add le_rfl ?_)
  rw [spec_insert p T Λ a b ha,norm_div]
  have h1 := mul_le_mul_of_nonneg_right (orient_norm (coeff T a)) (norm_nonneg (spec p T Λ (b+a)))
  have h2 := mul_le_mul_of_nonneg_right (orient_norm (coeff T a)) (norm_nonneg (spec p T Λ (b-a)))
  refine (div_le_div_of_nonneg_right (norm_add_le _ _) (norm_nonneg _)).trans ?_
  rw [norm_mul,norm_mul,RCLike.norm_conj]
  norm_num
  linarith [norm_nonneg (spec p T Λ (b+a))]

def gap (b x : ZMod M) := ‖1-phase b x‖

lemma gap_neg (b x : ZMod M) : gap (-b) x = gap b x := by
  unfold gap
  rw [phase_symm (-b),phase_neg,phase_symm x b]
  simpa only [map_sub,map_one] using RCLike.norm_conj ((1:ℂ)-phase b x)

lemma gap_le (a b x : ZMod M) : gap (b+a) x ≤ gap b x + gap a x := by
  unfold gap
  rw [phase_add_left]
  have h := norm_add_le ((1:ℂ)-phase b x) (phase b x*(1-phase a x))
  rw [norm_mul,phase_norm,one_mul] at h
  convert h using 2
  ring_nf

def Bad (Q Λ : Finset (ZMod M)) (ζ η : ℝ) (b : ZMod M) :=
  ∃ x, (∀ a, large Q a → gap a x ≤ ζ) ∧ (∀ a ∈ Λ, gap a x ≤ η) ∧
    ζ + Λ.card * η < gap b x

lemma bad_more (Q Λ : Finset (ZMod M)) (ζ η : ℝ) (a b : ZMod M)
    (he : 0 ≤ η) (ha : a ∉ Λ) (h : Bad Q (insert a Λ) ζ η b) :
    Bad Q Λ ζ η b ∧ Bad Q Λ ζ η (b+a) ∧ Bad Q Λ ζ η (b-a) := by
  obtain ⟨x,hq,hl,hb⟩ := h
  have hax := hl a (mem_insert_self _ _)
  have hl' : ∀ c ∈ Λ, gap c x ≤ η := fun c hc => hl c (mem_insert_of_mem hc)
  rw [card_insert_of_notMem ha,Nat.cast_add,Nat.cast_one] at hb
  have hp := gap_le (-a) (b+a) x
  have hm := gap_le a (b-a) x
  rw [add_neg_cancel_right,gap_neg] at hp
  rw [sub_add_cancel] at hm
  exact ⟨⟨x,hq,hl',by linarith⟩,⟨x,hq,hl',by linarith⟩,⟨x,hq,hl',by linarith⟩⟩

def Flat (Q T Λ : Finset (ZMod M)) (ζ η : ℝ) :=
  ∀ b, large T b → ¬ Bad Q Λ ζ η b

/-- Greedy selection measured by failure to almost annihilate a spectrum.
The extra frequency forces only its two neighbours in the Fourier recurrence. -/
theorem greedy (p : Ω → ZMod M) (Q T : Finset (ZMod M)) (ζ η δ : ℝ)
    (he : 0 ≤ η) (hez : η ≤ ζ) (_hd : 0 ≤ δ)
    (h0 : ∀ b, ¬ large Q b → ‖∑ i, phase b (p i)‖ ≤ δ) (j : ℕ) :
    (∃ Λ : Finset (ZMod M), Λ.card ≤ j ∧ Flat Q T Λ ζ η) ∨
    (∃ Λ : Finset (ZMod M), Λ.card = j ∧ (∀ a ∈ Λ, large T a) ∧
      ‖spec p T Λ 0‖ ≤ Fintype.card Ω + (2^j-1)*δ ∧
      ∀ b, Bad Q Λ ζ η b → ‖spec p T Λ b‖ ≤ 2^j * δ) := by
  induction j with
  | zero =>
    right
    refine ⟨∅,rfl,by simp,by simp [spec,rf],?_⟩
    intro b hb
    obtain ⟨x,hq,_,hg⟩ := hb
    simpa [spec,rf] using h0 b (fun h => (not_lt.mpr (hq b h)) (by simpa using hg))
  | succ j ih =>
    rcases ih with ⟨Λ,hl,hf⟩|⟨Λ,hl,ht,hz,hs⟩
    · exact Or.inl ⟨Λ,by omega,hf⟩
    by_cases hf : Flat Q T Λ ζ η
    · exact Or.inl ⟨Λ,by omega,hf⟩
    unfold Flat at hf
    push Not at hf
    obtain ⟨a,hta,ha⟩ := hf
    have han : a ∉ Λ := by
      intro h
      obtain ⟨x,_,hx,hg⟩ := ha
      linarith [hx a h,show 0 ≤ (Λ.card:ℝ)*η by positivity]
    right
    refine ⟨insert a Λ,by rw [card_insert_of_notMem han,hl],?_,?_,?_⟩
    · intro b hb
      rcases mem_insert.mp hb with rfl|hb
      · exact hta
      · exact ht b hb
    · have hna : Bad Q Λ ζ η (-a) := by
        obtain ⟨x,hq,hx,hg⟩ := ha
        exact ⟨x,hq,hx,by rwa [gap_neg]⟩
      have hp := spec_change p T Λ a 0 han (by simpa using hs a ha : ‖spec p T Λ (0+a)‖ ≤ 2^j*δ)
        (by simpa using hs _ hna)
      rw [pow_succ]
      linarith
    · intro b hb
      obtain ⟨h,hp,hm⟩ := bad_more Q Λ ζ η a b he han hb
      have h' := spec_change p T Λ a b han (hs _ hp) (hs _ hm)
      rw [pow_succ]
      linarith [hs b h]
end
end RothNumberEstimate.CF

end

section

open Finset
open scoped ComplexConjugate
namespace RothNumberEstimate.CF
noncomputable section

variable {M : ℕ} [NeZero M]

abbrev Cloud (H Q : Finset (ZMod M)) (d : ℕ) := ↥H × (Fin d → ↥Q)

def loc {H Q : Finset (ZMod M)} {d : ℕ} (u : Cloud H Q d) : ZMod M :=
  u.1 + ∑ i, (u.2 i : ZMod M)

omit [NeZero M] in
lemma cloudCard (H Q : Finset (ZMod M)) (d : ℕ) :
    Fintype.card (Cloud H Q d) = H.card * Q.card ^ d := by
  simp [Cloud]

lemma cloudSum (H Q : Finset (ZMod M)) (d : ℕ) (b : ZMod M) :
    ∑ i : Cloud H Q d, phase b (loc i) = coeff H b * coeff Q b ^ d := by
  rw [Fintype.sum_prod_type]
  simp only [loc,phase_add,← mul_sum,words,← sum_mul]
  congr 1
  simpa [coeff] using sum_attach H (phase b)

lemma cloudSmall (H Q : Finset (ZMod M)) (d : ℕ) (b : ZMod M) (h : ¬ large Q b) :
    ‖∑ i : Cloud H Q d, phase b (loc i)‖ ≤ (Fintype.card (Cloud H Q d) : ℝ) / 2^d := by
  rw [cloudSum,norm_mul,norm_pow,cloudCard]
  push_cast
  rw [mul_div_assoc,← div_pow]
  exact mul_le_mul (coeff_bound H b)
    (pow_le_pow_left₀ (norm_nonneg _) (le_of_not_ge h) d) (by positivity) (by positivity)

lemma cloudMass (H Q T Λ : Finset (ZMod M)) (d : ℕ)
    (hc : ∀ x ∈ T, ∀ a : Fin d → ZMod M, (∀ i, a i ∈ Q) → x-(∑ i, a i) ∈ H) :
    (Q.card:ℝ)^d * (∑ x ∈ T, rf T Λ x) ≤ ∑ i : Cloud H Q d, rf T Λ (loc i) := by
  rw [Fintype.sum_prod_type,sum_comm]
  have hw : (Q.card:ℝ)^d * (∑ x ∈ T, rf T Λ x) =
      ∑ _w : Fin d → ↥Q, ∑ x ∈ T, rf T Λ x := by simp
  rw [hw]
  refine sum_le_sum fun w _ => ?_
  let y := ∑ i, (w i : ZMod M)
  let f := fun z => rf T Λ (z+y)
  have he : ∑ x ∈ T, rf T Λ x = ∑ z ∈ T.image (fun z => z-y), f z := by
    rw [sum_image (by intro x _ x' _ hh ; exact sub_left_inj.mp hh)]
    simp [f]
  have hi : T.image (fun z => z-y) ⊆ H := by
    intro z hz
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
    exact hc x hx (fun i => (w i : ZMod M)) (fun i => (w i).2)
  rw [he]
  refine (sum_le_sum_of_subset_of_nonneg hi (fun _ _ _ => rf_nonneg _ _ _)).trans_eq ?_
  exact (show (∑ z : ↥H, f z) = ∑ z ∈ H, f z by simpa using sum_attach H f).symm

lemma depth_growth {L : ℝ} (hl : 0 ≤ L) :
    4 < Real.exp (-(10:ℝ)^19*(1+L)^6)*Real.exp ((depth L:ℝ)/32) := by
  rw [← Real.exp_add]
  have h : (10:ℝ)^22*(1+L)^6 ≤ depth L := Nat.le_ceil _
  have hu : (1:ℝ) ≤ (1+L)^6 := one_le_pow₀ (by linarith)
  refine lt_of_lt_of_le ?_ (Real.add_one_le_exp _)
  linarith

theorem relative (Q H T P : Finset (ZMod M)) (ζ η L : ℝ)
    (he : 0 ≤ η) (hez : η ≤ ζ) (hl : 0 ≤ L) (hq : Q.Nonempty)
    (ht : T.Nonempty) (htp : T ⊆ P)
    (hdens : Real.exp (-(10 : ℝ) ^ 19 * (1 + L) ^ 6) * (P.card : ℝ) ≤ (T.card : ℝ))
    (hh : H.card ≤ 2 * P.card)
    (hc : ∀ x ∈ P, ∀ a : Fin (depth L) → ZMod M, (∀ i, a i ∈ Q) → x-(∑ i, a i) ∈ H) :
    ∃ Λ : Finset (ZMod M), Λ.card ≤ depth L ∧ Flat Q T Λ ζ η := by
  let d := depth L
  let N := (Fintype.card (Cloud H Q d):ℝ)
  let δ := N/2^d
  have hd : 0 ≤ δ := by unfold δ N ; positivity
  rcases greedy (loc : Cloud H Q d → ZMod M) Q T ζ η δ he hez hd (cloudSmall H Q d) d with
    ok|⟨Λ,hΛ,hs,hz,_⟩
  · exact ok
  exfalso
  have hu : ∑ i : Cloud H Q d, rf T Λ (loc i) ≤ 2*N := by
    have heq : spec (loc : Cloud H Q d → ZMod M) T Λ 0 =
        ((∑ i : Cloud H Q d, rf T Λ (loc i) : ℝ) : ℂ) := by simp [spec]
    rw [heq,Complex.norm_real,Real.norm_eq_abs] at hz
    have hδ : 2^d*δ = N := by unfold δ ; field_simp
    change |∑ i : Cloud H Q d, rf T Λ (loc i)| ≤ N + (2^d-1)*δ at hz
    linarith [le_abs_self (∑ i : Cloud H Q d, rf T Λ (loc i))]
  have hlower := cloudMass H Q T Λ d (fun x hx => hc x (htp hx))
  have h1 := rf_lower T Λ hs
  rw [hΛ] at h1
  have hN : N = H.card * (Q.card:ℝ)^d := by unfold N ; rw [cloudCard] ; push_cast ; rfl
  rw [hN] at hu
  have hQ : 0 < (Q.card:ℝ) := by exact_mod_cast card_pos.mpr hq
  have hP : 0 < (P.card:ℝ) := by exact_mod_cast card_pos.mpr (ht.mono htp)
  have h2 : (T.card:ℝ)*Real.exp (d/32) ≤ 2*H.card := by
    apply le_of_mul_le_mul_left _ (pow_pos hQ d)
    linarith [mul_le_mul_of_nonneg_left h1 (pow_pos hQ d).le]
  have hh' : (H.card:ℝ) ≤ 2*P.card := by exact_mod_cast hh
  have h3 := mul_lt_mul_of_pos_right (depth_growth hl) hP
  change 4*(P.card:ℝ) < _*Real.exp (d/32)*(P.card:ℝ) at h3
  linarith [mul_le_mul_of_nonneg_right hdens (Real.exp_pos (d/32)).le]
end
end RothNumberEstimate.CF

end

section

open Finset
open scoped ComplexConjugate
namespace RothNumberEstimate.CF
noncomputable section

variable {M : ℕ} [NeZero M]

lemma double_phase {ι : Type} (s : Finset ι) (f : ι → ZMod M) (a v : ZMod M) :
    (∑ x ∈ s, ∑ y ∈ s, phase a (f x-f y+v)) =
      (↑(‖∑ x ∈ s, phase a (f x)‖^2 : ℝ):ℂ)*phase a v := by
  rw [← Complex.normSq_eq_norm_sq,← Complex.mul_conj,map_sum]
  simp only [phase_add,phase_sub,sum_mul,mul_sum]
  rw [sum_comm]

lemma fourier (A : Finset (ZMod M)) (v : ZMod M) :
    (M:ℂ) * (corr A v : ℂ) =
      ∑ a : ZMod M, (↑(‖coeff A a‖^2 : ℝ):ℂ)*phase a v := by
  have hh (a : ZMod M) :
      (↑(‖coeff A a‖^2 : ℝ):ℂ)*phase a v =
      (∑ x ∈ A, ∑ y ∈ A, phase (x-y+v) a) := by
    unfold coeff
    rw [← double_phase A (fun x => x)]
    exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => phase_symm a (x-y+v)
  simp_rw [hh]
  rw [sum_comm]
  have hk (x : ZMod M) : (∑ a : ZMod M, ∑ y ∈ A, phase (x-y+v) a) =
      if x+v ∈ A then (M:ℂ) else 0 := by
    rw [sum_comm]
    have hi (y : ZMod M) : x-y+v = 0 ↔ x+v = y := by
      rw [show x-y+v = x+v-y by abel,sub_eq_zero]
    simp_rw [orth,hi]
    rw [sum_ite_eq]
  simp_rw [hk]
  rw [← sum_filter,sum_const,nsmul_eq_mul,mul_comm]
  unfold corr cut
  push_cast
  rfl

lemma parseval (A : Finset (ZMod M)) :
    ∑ a : ZMod M, ‖coeff A a‖^2 = (M:ℝ)*A.card := by
  apply Complex.ofReal_injective
  have h : cut A A 0 = A := by unfold cut ; exact filter_eq_self.mpr fun x hx => by simpa using hx
  simpa [corr,h] using (fourier A 0).symm

def energy (A X T : Finset (ZMod M)) (k : ℕ) (b : ZMod M) :=
  ∑ u : Cloud X T k, ∑ v : Cloud X T k, corr A (loc u-loc v+b)

def spectral (A X T : Finset (ZMod M)) (k : ℕ) (a : ZMod M) :=
  ‖coeff A a‖^2*‖coeff X a‖^2*‖coeff T a‖^(2*k)

lemma energy_eq (A X T : Finset (ZMod M)) (k : ℕ) (b : ZMod M) :
    (M:ℝ)*energy A X T k b =
      ∑ a : ZMod M, spectral A X T k a * (phase a b).re := by
  have h (u : Cloud X T k) :
      (∑ v : Cloud X T k, ∑ a : ZMod M,
        (↑(‖coeff A a‖^2 : ℝ):ℂ)*phase a (loc u-loc v+b)) =
      ∑ a : ZMod M, ∑ v : Cloud X T k,
        (↑(‖coeff A a‖^2 : ℝ):ℂ)*phase a (loc u-loc v+b) := sum_comm
  have hc : ((↑((M:ℝ)*energy A X T k b) : ℂ)) =
      ∑ a : ZMod M, (↑(spectral A X T k a) : ℂ) * phase a b := by
    unfold energy
    rw [Complex.ofReal_mul,Complex.ofReal_natCast,Complex.ofReal_sum,mul_sum]
    simp_rw [Complex.ofReal_sum,mul_sum,fourier,h]
    rw [sum_comm]
    refine sum_congr rfl fun a _ => ?_
    simp only [← mul_sum]
    rw [double_phase,cloudSum,norm_mul,norm_pow,mul_pow,← pow_mul,
      mul_comm k 2]
    unfold spectral
    push_cast
    ring
  simpa only [Complex.ofReal_re, Complex.re_sum, Complex.mul_re, Complex.ofReal_im,
    zero_mul, sub_zero] using congrArg Complex.re hc

omit [NeZero M] in
lemma avg_original (A X T : Finset (ZMod M)) (k : ℕ) (m : ℝ)
    (ht : T.Nonempty) (havg : AvgHigh A X T k m) :
    1.18*m*(X.card:ℝ)^2*(T.card:ℝ)^(2*k) < energy A X T k 0 := by
  classical
  have instLocalAuto1 : Nonempty ↥T := by obtain ⟨t,ht⟩ := ht ; exact ⟨⟨t,ht⟩⟩
  let f (x : ↥X) (w : Fin k → ↥T) (y : ↥X) (v : Fin k → ↥T) :=
    corr A ((x:ZMod M)-y+∑ i, ((w i : ZMod M)-v i))
  have he : energy A X T k 0 =
      ∑ w : Fin k → ↥T, ∑ v : Fin k → ↥T, ∑ x : ↥X, ∑ y : ↥X, f x w y v := by
    have hh : energy A X T k 0 =
        ∑ x : ↥X, ∑ w : Fin k → ↥T, ∑ y : ↥X, ∑ v : Fin k → ↥T, f x w y v := by
      simp only [energy,Fintype.sum_prod_type,loc,add_zero]
      refine sum_congr rfl fun x _ => sum_congr rfl fun w _ =>
        sum_congr rfl fun y _ => sum_congr rfl fun v _ => ?_
      unfold f
      rw [sum_sub_distrib]
      congr 1
      abel
    rw [hh,sum_comm]
    refine sum_congr rfl fun w _ => ?_
    have hi (x : ↥X) : ∑ y : ↥X, ∑ v : Fin k → ↥T, f x w y v =
        ∑ v : Fin k → ↥T, ∑ y : ↥X, f x w y v := sum_comm
    simp_rw [hi]
    rw [sum_comm]
  have e : 1.18*m*(X.card:ℝ)^2*(T.card:ℝ)^(2*k) =
      ∑ _w : Fin k → ↥T, ∑ _v : Fin k → ↥T, 1.18*m*(X.card:ℝ)^2 := by
    simp [pow_mul,mul_comm 2 k]
    ring
  rw [he,e]
  refine sum_lt_sum_of_nonempty univ_nonempty fun w _ =>
    sum_lt_sum_of_nonempty univ_nonempty fun v _ => ?_
  have h := havg (fun i => (w i : ZMod M)) (fun i => (v i : ZMod M))
    (fun i => (w i).2) (fun i => (v i).2)
  have heq (g : ZMod M → ℝ) : ∑ x : ↥X, g x = ∑ x ∈ X, g x := by
    simpa using sum_attach X g
  let g := fun x y : ZMod M => corr A (x-y+∑ i, ((w i : ZMod M)-v i))
  refine h.trans_eq ?_
  change ∑ x ∈ X, ∑ y ∈ X, g x y = ∑ x : ↥X, ∑ y : ↥X, g x y
  rw [← heq (fun x => ∑ y ∈ X, g x y)]
  exact sum_congr rfl fun x _ => (heq (g x)).symm
end
end RothNumberEstimate.CF

end

section

open Finset
open scoped ComplexConjugate
namespace RothNumberEstimate.CF
noncomputable section

variable {M : ℕ} [NeZero M]

open Real

lemma power_small {L β : ℝ} (hl : 0 ≤ L) (hb : 0.98 * exp (-L) ≤ β) :
    2*(1/2:ℝ)^(2*steps L) ≤ β/100 := by
  have he : (1/2:ℝ)^2 ≤ exp (-1) := by
    rw [exp_neg]
    have h := Real.exp_one_lt_d9
    rw [← one_div,le_div_iff₀ (exp_pos _)]
    linarith
  have h2 : (2:ℝ)^10 ≤ exp 10 := by
    have hu : 2 ≤ exp 1 := by linarith [Real.add_one_le_exp 1]
    have hh := pow_le_pow_left₀ (by norm_num) hu 10
    rw [← Real.exp_nat_mul] at hh
    norm_num at hh ⊢
    exact hh
  have h3 : exp (-10) ≤ 1/1024 := by
    rw [exp_neg,← one_div]
    exact one_div_le_one_div_of_le (by norm_num) (by norm_num at h2 ; exact h2)
  have hk : 10*(1+L) ≤ steps L := Nat.le_ceil _
  have ht : (1/2:ℝ)^(2*steps L) ≤ exp (-10)*exp (-L) := by
    rw [pow_mul,← Real.exp_add]
    refine (pow_le_pow_left₀ (by norm_num) he (steps L)).trans ?_
    rw [← Real.exp_nat_mul,Real.exp_le_exp]
    linarith
  linarith [mul_le_mul_of_nonneg_right h3 (exp_pos (-L)).le,exp_pos (-L)]

def scale (M : ℕ) [NeZero M] (X T : Finset (ZMod M)) (k : ℕ) :=
  (M:ℝ)*(X.card:ℝ)^2*(T.card:ℝ)^(2*k)

lemma flat_energy (A X T : Finset (ZMod M)) (b : ZMod M) (k : ℕ) (β : ℝ)
    (ht : T.Nonempty) (hb : 0 ≤ β) (hp : 2 * (1 / 2 : ℝ) ^ (2 * k) ≤ β / 100)
    (hf : ∀ a, large T a → gap a b ≤ β / 100) :
    (M:ℝ)*energy A X T k 0 - (M:ℝ)*energy A X T k b ≤
      (β/50)*scale M X T k*A.card := by
  let W := fun a => ‖coeff A a‖^2*‖coeff X a‖^2*(T.card:ℝ)^(2*k)
  let t := fun a => ‖coeff T a‖/(T.card:ℝ)
  let f := fun a => (phase a b).re
  have ht0 : 0 < (T.card:ℝ) := by exact_mod_cast card_pos.mpr ht
  have hw (a : ZMod M) : 0 ≤ W a := by unfold W ; positivity
  have hwt : (∑ a : ZMod M, W a) ≤ scale M X T k*A.card := by
    calc
      _ ≤ ∑ a : ZMod M, ‖coeff A a‖^2*(X.card:ℝ)^2*(T.card:ℝ)^(2*k) :=
        sum_le_sum fun a _ => mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (norm_nonneg _) (coeff_bound X a) 2) (sq_nonneg _)) (by positivity)
      _ = _ := by
        rw [← sum_mul,← sum_mul,parseval]
        unfold scale
        ring
  have hh (a : ZMod M) : |1-f a| ≤ gap a b := by
    simpa [f,gap] using Complex.abs_re_le_norm (1-phase a b)
  have ht1 (a : ZMod M) : 0 ≤ t a ∧ t a ≤ 1 := by
    unfold t
    exact ⟨by positivity, (div_le_one ht0).mpr (coeff_bound T a)⟩
  have hb2 (a : ZMod M) : |1-f a| ≤ 2 := by
    refine (hh a).trans ((norm_sub_le _ _).trans ?_)
    rw [phase_norm,norm_one]
    norm_num
  have hd (a : ZMod M) (h : 1/2 ≤ t a) : |1-f a| ≤ β/100 := by
    refine (hh a).trans (hf a ?_)
    unfold t at h
    unfold large
    linarith [(le_div_iff₀ ht0).mp h]
  have hs := smoothBudget univ W t f k (β/100) (by positivity)
    (fun a _ => hw a) (fun a _ => ht1 a) (fun a _ => hb2 a) (fun a _ => hd a)
  have he (a : ZMod M) : W a*t a^(2*k) = spectral A X T k a := by
    unfold W t spectral
    rw [div_pow]
    field_simp
  rw [energy_eq,energy_eq]
  simp only [phase_zero,Complex.one_re,mul_one]
  simp_rw [he] at hs
  refine (le_abs_self _).trans (hs.trans ?_)
  rw [mul_assoc (β/50)]
  exact mul_le_mul (by linarith) hwt (sum_nonneg fun a _ => hw a) (by positivity)

omit [NeZero M] in
lemma sum_corr (A B : Finset (ZMod M)) (s : ZMod M) :
    ∑ b ∈ B, corr A (s+b) = ∑ x ∈ A, ((cut A B (x+s)).card:ℝ) := by
  have hc (X : Finset (ZMod M)) (y : ZMod M) :
      ((cut A X y).card:ℝ) = ∑ z ∈ X, if z+y ∈ A then (1:ℝ) else 0 := by
    rw [← sum_filter]
    simp [cut]
  simp_rw [corr,hc]
  rw [sum_comm]
  exact sum_congr rfl fun x _ => sum_congr rfl fun b _ => by rw [show x+(s+b) = b+(x+s) by abel]

lemma no_increment (A X T B : Finset (ZMod M)) (k : ℕ) (γ : ℝ)
    (hB : B.Nonempty) (h : ∀ c, den A B c ≤ γ) :
    ∑ b ∈ B, (M:ℝ)*energy A X T k b ≤
      ∑ _b ∈ B, γ*scale M X T k*A.card := by
  have hB0 : 0 < (B.card:ℝ) := by exact_mod_cast card_pos.mpr hB
  have hi (s : ZMod M) : ∑ b ∈ B, corr A (s+b) ≤ A.card*(γ*B.card) := by
    rw [sum_corr]
    exact (sum_le_sum (s:=A) fun x _ => (div_le_iff₀ hB0).mp (h (x+s))).trans_eq
      (by rw [sum_const,nsmul_eq_mul])
  have hj (u : Cloud X T k) : ∑ b ∈ B, ∑ v : Cloud X T k, corr A (loc u-loc v+b) ≤
      ∑ _v : Cloud X T k, A.card*(γ*B.card) := by
    rw [sum_comm]
    exact sum_le_sum fun v _ => hi (loc u-loc v)
  unfold energy
  rw [← mul_sum,sum_comm]
  refine (mul_le_mul_of_nonneg_left (sum_le_sum fun u _ => hj u) (Nat.cast_nonneg M)).trans_eq ?_
  simp only [sum_const,nsmul_eq_mul,card_univ,cloudCard,scale,Nat.cast_mul,Nat.cast_pow,
    mul_comm 2 k,pow_mul]
  ring

theorem smooth (A X T B : Finset (ZMod M)) (L β : ℝ)
    (ht : T.Nonempty) (hB : B.Nonempty) (hl : 0 ≤ L) (hb : 0.98 * exp (-L) ≤ β)
    (havg : AvgHigh A X T (steps L) (β * A.card))
    (hf : ∀ b ∈ B, ∀ a, large T a → gap a b ≤ β / 100) :
    ∃ c, 1.16*β < den A B c := by
  have hp := power_small hl hb
  have hb0 : 0 ≤ β := le_trans (by positivity) hb
  have hm : 0 < (M:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne M)
  have he := mul_lt_mul_of_pos_left (avg_original A X T _ _ ht havg) hm
  by_contra! h
  apply not_lt.mpr (no_increment A X T B (steps L) (1.16*β) hB h)
  refine sum_lt_sum_of_nonempty hB fun b hbb => ?_
  have hi := flat_energy A X T b _ β ht hb0 hp (hf b hbb)
  unfold scale at hi ⊢
  linarith
end
end RothNumberEstimate.CF

end

section

open Finset
open scoped ComplexConjugate
namespace RothNumberEstimate.CF
noncomputable section

variable {M : ℕ} [NeZero M]

lemma gap_small (a x : ZMod M) {w : ℝ} (hw : w ≤ 1 / 8)
    (hv : ((a * x).val : ℝ) ≤ w * M) : gap a x ≤ 16 * w := by
  have hm : 0 < (M:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne M)
  let z := (↑(a*x).val / (M:ℂ)) * (2 * Real.pi * Complex.I)
  have hz : ‖z‖ ≤ 8*w := by
    have hu : ((a*x).val:ℝ)/M ≤ w := (div_le_iff₀ hm).mpr hv
    have hn : 0 ≤ ((a*x).val:ℝ)/M := by positivity
    unfold z
    rw [norm_mul,norm_mul,norm_mul,norm_div,Complex.norm_I,Complex.norm_real,
        Real.norm_eq_abs,abs_of_pos Real.pi_pos]
    have hn' : ∀ n : ℕ, ‖(n:ℂ)‖ = (n:ℝ) := by intro n ; simp
    rw [hn' (a*x).val]
    rw [hn' M,mul_one,show ‖(2:ℂ)‖ = 2 by norm_num]
    nlinarith [mul_le_mul_of_nonneg_left Real.pi_lt_four.le hn]
  unfold gap phase
  rw [norm_sub_rev]
  exact (Complex.norm_exp_sub_one_le (show ‖z‖ ≤ 1 by linarith)).trans (by linarith)

lemma gap_ball {S : Finset ℕ} (a : ZMod M) {x : ZMod M} {w : ℝ}
    (hw : w ≤ 1 / 8) (hx : x ∈ ball M S w) (ha : a.val ∈ S) : gap a x ≤ 16 * w := by
  have h := (mem_filter.mp hx).2 a.val ha
  rw [ZMod.natCast_zmod_val,Nat.cast_min] at h
  rcases min_le_iff.mp h with h|h
  · exact gap_small a x hw h
  · rw [← gap_neg]
    exact gap_small (-a) x hw (by rwa [neg_mul])

lemma coeff_change (Q : Finset (ZMod M)) (a x : ZMod M) :
    ‖coeff Q a * (1-phase a x)‖ ≤
      ((Q.filter fun z => z+(-x) ∉ Q).card:ℝ) +
      ((Q.filter fun z => z+x ∉ Q).card:ℝ) := by
  have he : (∑ z ∈ Q.filter (fun z => z+x ∈ Q), phase a (z+x)) =
      ∑ y ∈ Q.filter (fun y => y+(-x) ∈ Q), phase a y := by
    refine sum_bij' (fun z _ => z+x) (fun y _ => y+(-x)) ?_ ?_ ?_ ?_ (fun _ _ => rfl)
    · intro z hz
      obtain ⟨hz,hy⟩ := mem_filter.mp hz
      exact mem_filter.mpr ⟨hy,by simpa using hz⟩
    · intro y hy
      obtain ⟨hy,hz⟩ := mem_filter.mp hy
      exact mem_filter.mpr ⟨hz,by simpa using hy⟩
    · simp
    · simp
  let f := fun z => phase a (z+x)
  have h1 := sum_filter_add_sum_filter_not Q (fun y => y+(-x) ∈ Q) (phase a)
  have h2 := sum_filter_add_sum_filter_not Q (fun z => z+x ∈ Q) f
  have h3 : coeff Q a * (1-phase a x) =
      (∑ y ∈ Q.filter (fun y => y+(-x) ∉ Q), phase a y) -
      (∑ z ∈ Q.filter (fun z => z+x ∉ Q), f z) := by
    have h4 : coeff Q a * phase a x = ∑ z ∈ Q, f z := by
      simp only [coeff,sum_mul,f,phase_add]
    rw [mul_one_sub,h4,coeff,← h1,← h2]
    unfold f
    rw [he]
    ring
  rw [h3]
  refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
  · simpa using norm_sum_le (Q.filter fun y => y+(-x) ∉ Q) (phase a)
  · simpa [f] using norm_sum_le (Q.filter fun z => z+x ∉ Q) f

lemma gap_shift (Q : Finset (ZMod M)) (a x : ZMod M) (ε : ℝ)
    (hne : Q.Nonempty) (ha : large Q a)
    (hp : ((Q.filter fun z => z + x ∉ Q).card : ℝ) ≤ ε * Q.card)
    (hm : ((Q.filter fun z => z + (-x) ∉ Q).card : ℝ) ≤ ε * Q.card) :
    gap a x ≤ 4*ε := by
  have hq : 0 < (Q.card:ℝ) := by exact_mod_cast card_pos.mpr hne
  have hi := coeff_change Q a x
  rw [norm_mul] at hi
  apply le_of_mul_le_mul_left _ hq
  unfold gap
  linarith [mul_le_mul_of_nonneg_right (show (Q.card:ℝ)/2 ≤ ‖coeff Q a‖ from ha)
    (norm_nonneg (1-phase a x))]
end
end RothNumberEstimate.CF

end

section

open Finset
open scoped ComplexConjugate
namespace RothNumberEstimate
open CF Real
noncomputable section

variable {M : ℕ} [NeZero M]

theorem changSmooth
    (regularRadius : ∀ (M : ℕ) [NeZero M] (S : Finset ℕ) {R ε : ℝ},
      0 < R → 0 < ε → ε ≤ 1 → ∃ w : ℝ, R / 2 ≤ w ∧ w ≤ R ∧ Reg M S w ε)
    (A X T P : Finset (ZMod M)) (S : Finset ℕ) (r ε β L : ℝ)
    (_ha : A.Nonempty) (_hx : X.Nonempty) (ht : T.Nonempty) (htp : T ⊆ P)
    (hl : 0 ≤ L) (hb : 0.98 * exp (-L) ≤ β) (_hb1 : β ≤ 1)
    (hep : ε = exp (-L) / 10 ^ 6) (hr : 0 < r) (hr1 : r ≤ 1) (hrg : Reg M S r ε)
    (hdens : exp (-(10 : ℝ) ^ 19 * (1 + L) ^ 6) * (P.card : ℝ) ≤ (T.card : ℝ))
    (H : Finset (ZMod M)) (hh : H.card ≤ 2 * P.card)
    (hc : ∀ x ∈ P, ∀ a : Fin (depth L) → ZMod M, (∀ i, a i ∈ ball M S r) →
      x-(∑ i, a i) ∈ H)
    (havg : AvgHigh A X T (steps L) (β*A.card)) :
    ∃ (S' : Finset ℕ) (w : ℝ) (c : ZMod M), S'.card ≤ S.card + depth L ∧
      thin S ε*r/(200*depth L) ≤ w ∧ w ≤ thin S ε*r/(100*depth L) ∧
      Reg M S' w ε ∧ 1.16*β < den A (ball M S' w) c := by
  have he : 0 < ε := by rw [hep] ; positivity
  have he1 : ε ≤ 1 := by linarith [Real.exp_le_one_iff.mpr (neg_nonpos.mpr hl)]
  have hd : (1:ℝ) ≤ depth L := by
    refine le_trans ?_ (Nat.le_ceil ((10:ℝ)^22*(1+L)^6))
    have hu : (1:ℝ) ≤ (1+L)^6 := one_le_pow₀ (by linarith)
    linarith
  have hd0 : 0 < (depth L:ℝ) := by linarith
  have hη : ε/(depth L:ℝ) ≤ ε := div_le_self he.le hd
  have hQ : (ball M S r).Nonempty := ⟨0,ball_zero S hr.le⟩
  obtain ⟨Λ,hΛ,hf⟩ := relative (ball M S r) H T P (4*ε) (ε/depth L) L
    (by positivity) (by linarith) hl hQ ht htp hdens hh hc
  let S' := S ∪ Λ.image ZMod.val
  let R := thin S ε*r/(100*depth L)
  have ht0 := thin_pos S he
  have hp : 0 < R := by unfold R ; positivity
  obtain ⟨w,hw,hw',hg⟩ := regularRadius M S' hp he he1
  have hw0 : 0 < w := by linarith
  have hR : R ≤ thin S ε*r := div_le_self (by positivity) (by linarith)
  have ht1 : thin S ε*r ≤ ε := by
    refine (mul_le_of_le_one_right ht0.le hr1).trans ?_
    unfold thin
    exact div_le_self he.le (by linarith [Nat.cast_nonneg (α:=ℝ) S.card])
  have hw1 : 16*w ≤ ε/depth L := by
    refine (mul_le_mul_of_nonneg_left hw' (by norm_num : (0:ℝ) ≤ 16)).trans ?_
    unfold R
    rw [← mul_div_assoc,div_le_div_iff₀ (by positivity) hd0]
    nlinarith [mul_le_mul_of_nonneg_right ht1 hd0.le]
  have hw8 : w ≤ 1/8 := by linarith
  have hflat (x : ZMod M) (hx : x ∈ ball M S' w) (a : ZMod M) (ha : large T a) :
      gap a x ≤ β/100 := by
    have ho : x ∈ ball M S (thin S ε*r) := by
      refine ball_mono M S (hw'.trans hR) ?_
      exact mem_filter.mpr ⟨mem_univ _, fun j hj => (mem_filter.mp hx).2 j (mem_union_left _ hj)⟩
    have hq (b : ZMod M) (hbq : large (ball M S r) b) : gap b x ≤ 4*ε :=
      gap_shift _ b x ε hQ hbq (reg_shift hr he hrg ho) (reg_shift hr he hrg (ball_neg ho))
    have hn (b : ZMod M) (hbΛ : b ∈ Λ) : gap b x ≤ ε/depth L :=
      (gap_ball b hw8 hx (mem_union_right _ (mem_image_of_mem ZMod.val hbΛ))).trans hw1
    have hi : gap a x ≤ 4*ε + Λ.card*(ε/depth L) :=
      le_of_not_gt fun h => hf a ha ⟨x,hq,hn,h⟩
    have hΛ' : (Λ.card:ℝ) ≤ depth L := by exact_mod_cast hΛ
    have hj : (Λ.card:ℝ)*(ε/depth L) ≤ ε := by
      rw [← mul_div_assoc,div_le_iff₀ hd0,mul_comm]
      exact mul_le_mul_of_nonneg_left hΛ' he.le
    linarith
  obtain ⟨c,hc'⟩ := smooth A X T (ball M S' w) L β ht ⟨0,ball_zero S' hw0.le⟩ hl hb havg hflat
  refine ⟨S',w,c,(card_union_le _ _).trans (add_le_add le_rfl (card_image_le.trans hΛ)),
    ?_,hw',hg,hc'⟩
  refine le_trans (le_of_eq ?_) hw
  unfold R
  ring

end
end RothNumberEstimate

end

section

open Real Finset
namespace RothNumberEstimate
noncomputable section

variable {M : ℕ} [NeZero M]

theorem handoff (A X : Finset (ZMod M)) (S : Finset ℕ) {r ε β L : ℝ}
    (reg : ∀ (M : ℕ) [NeZero M] (S : Finset ℕ) {R ε : ℝ}, 0 < R → 0 < ε → ε ≤ 1 →
      ∃ w : ℝ, R / 2 ≤ w ∧ w ≤ R ∧ Reg M S w ε)
    (hs : (S.card : ℝ) ≤ 10 ^ 26 * (1 + L) ^ 7)
    (ha : A.Nonempty) (hx : X.Nonempty)
    (hl : 0 ≤ L) (hb : 0.98 * exp (-L) ≤ β) (hb1 : β ≤ 1)
    (hep : ε = exp (-L) / 10 ^ 6) (hr : 0 < r) (hr1 : r ≤ 1) (hrg : Reg M S r ε)
    (hX : ∀ x ∈ X, x ∈ ball M S ((1 + thin S ε / 2) * r))
    (hden : exp (-1000 * (1 + L) ^ 2) * (ball M S r).card ≤ (X.card : ℝ))
    (hpop : 100 * (∑ x ∈ X, ∑ y ∈ X, if corr A (x - y) <
        1.2 * (β * A.card) then (1 : ℝ) else 0) < (X.card : ℝ) ^ 2) :
    ∃ (S' : Finset ℕ) (w : ℝ) (c : ZMod M), S'.card ≤ S.card + depth L ∧
      exp (-480*(1+L))*r ≤ w ∧ w ≤ 1 ∧ Reg M S' w ε ∧ 1.16*β < den A (ball M S' w) c := by
  have he : 0 < ε := by rw [hep] ; positivity
  have he1 : ε ≤ 1 := by linarith [Real.exp_le_one_iff.mpr (neg_nonpos.mpr hl)]
  obtain ⟨hd,_,hk⟩ := depthBudget hl
  obtain ⟨p,hp,hpl,hpu,hpr,hpg⟩ := handoffSelect M reg hk (.inr (.inl rfl)) hl hs hep he he1 hr
  have hb' : 0 < β := lt_of_lt_of_le (by positivity) hb
  have ha' := card_pos.mpr ha
  obtain ⟨T,htp,ht,htd,havg⟩ := handoffFront A X (β*A.card) hl hx (by positivity)
    he he1 hr hrg hp hpr hX hden hpop
  obtain ⟨q,hq,hql,hqu,hqp,hqg⟩ := handoffSelect M reg hd (.inr (.inr rfl)) hl hs hep he he1 hp
  let H := ball M S ((1+thin S ε)*p)
  have hc : ∀ x ∈ ball M S p, ∀ a : Fin (depth L) → ZMod M, (∀ i, a i ∈ ball M S q) →
      x-(∑ i, a i) ∈ H := by
    intro x hx' a ha''
    refine ball_mono M S ?_ (ball_sub hx' (handoffSum ha''))
    linarith [show 0 ≤ (depth L:ℝ)*q by positivity]
  have hq1 := hqu.trans (hpu.trans hr1)
  obtain ⟨S',w,c,hS,hlo,hhi,hg,hc'⟩ := changSmooth reg A X T (ball M S p) S q ε β L
    ha hx ht htp hl hb hb1 hep hq hq1 hqg htd H (handoffSize hp he he1 hpg) hc havg
  obtain ⟨hwl,hwu,_⟩ := handoffRatio hd (.inr (.inr rfl)) hl hs hep he1 hq hlo hhi
  refine ⟨S',w,c,hS,?_,hwu.trans hq1,hg,hc'⟩
  let u := exp (-160*(1+L))
  have hu : 0 ≤ u := (exp_pos _).le
  calc
    _ = u*(u*(u*r)) := by
      unfold u
      rw [← mul_assoc,← mul_assoc,← exp_add,← exp_add]
      ring_nf
    _ ≤ u*(u*p) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hpl hu) hu
    _ ≤ u*q := mul_le_mul_of_nonneg_left hql hu
    _ ≤ w := hwl

end
end RothNumberEstimate

end

section

open Finset
namespace RothNumberEstimate
noncomputable section

theorem commonCentre {α : Type} (C : Finset α) (hc : C.Nonempty)
    (a b : α → ℝ) (U V D : ℝ)
    (ha : (C.card : ℝ) * U ≤ ∑ x ∈ C, a x) (hb : (C.card : ℝ) * V ≤ ∑ x ∈ C, b x)
    (cap : ∀ x ∈ C, a x ≤ D ∧ b x ≤ D) :
    ∃ x ∈ C, U+V-D ≤ a x ∧ U+V-D ≤ b x := by
  obtain ⟨x,hx,h⟩ := exists_max_image C (fun y => a y+b y) hc
  have hh : (C.card:ℝ)*(U+V) ≤ (C.card:ℝ)*(a x+b x) := by
    rw [mul_add]
    refine (add_le_add ha hb).trans ?_
    rw [← sum_add_distrib]
    simpa [mul_add] using (sum_le_sum h : ∑ y ∈ C, (a y+b y) ≤ ∑ _y ∈ C, (a x+b x))
  have hp := card_pos.mpr hc
  have h' := le_of_mul_le_mul_left hh (by positivity : 0 < (C.card:ℝ))
  obtain ⟨u,v⟩ := cap x hx
  exact ⟨x,hx,by linarith,by linarith⟩

theorem rawDeficit {α : Type} (C : Finset α) (A B D E : α → ℝ) (a b e : ℝ)
    (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h1 : ∑ x ∈ C, A x * D x ≤ 1) (h2 : a - e ≤ ∑ x ∈ C, A x * E x)
    (h3 : a - e ≤ ∑ x ∈ C, B x * D x) (h4 : ∑ x ∈ C, B x * E x ≤ b) :
    ∑ x ∈ C, (b*A x-a*B x)*(b*D x-a*E x) ≤ b^2-b*a^2+2*a*b*e := by
  have idn (x : α) : (b*A x-a*B x)*(b*D x-a*E x) =
      b^2*(A x*D x)-a*b*(A x*E x)-a*b*(B x*D x)+a^2*(B x*E x) := by ring
  simp only [idn,sum_add_distrib,sum_sub_distrib,← mul_sum]
  linarith [mul_le_mul_of_nonneg_left h1 (sq_nonneg b),
    mul_le_mul_of_nonneg_left h2 (mul_nonneg ha hb),
    mul_le_mul_of_nonneg_left h3 (mul_nonneg ha hb),
    mul_le_mul_of_nonneg_left h4 (sq_nonneg a)]

theorem transferMass {G : Type} [AddCommGroup G] [DecidableEq G] (C D E : Finset G)
    (h : ∀ x ∈ D, ∀ y ∈ E, x + y ∈ C) :
    (∑ y ∈ E, (C.filter fun x => x-y ∈ D).card) = E.card*D.card := by
  have aux (y : G) (hy : y ∈ E) : (C.filter fun x => x-y ∈ D).card = D.card := by
    have e : (C.filter fun x => x-y ∈ D) = D.image (fun x => x+y) := by
      ext x
      simp only [mem_filter,mem_image]
      constructor
      · intro hx
        exact ⟨x-y,hx.2,sub_add_cancel _ _⟩
      · rintro ⟨z,hz,rfl⟩
        exact ⟨h z hz y hy,by simpa using hz⟩
    rw [e,card_image_of_injective _ (fun _ _ he => add_right_cancel he)]
  rw [sum_congr rfl aux]
  simp
end
end RothNumberEstimate

end

section

open Finset
namespace RothNumberEstimate
noncomputable section

variable {G : Type} [Fintype G] [DecidableEq G]

def dbI (A : Finset G) (U : G ≃ G) (z : G) : ℝ := if U z ∈ A then 1 else 0

def dbProd (A B : Finset G) (U V : G ≃ G) : ℝ :=
  ∑ z, dbI A U z*dbI B V z

lemma dbMass (A : Finset G) (U : G ≃ G) : ∑ z, dbI A U z = (A.card:ℝ) := by
  calc
    _ = ∑ z : G, (if z ∈ A then (1:ℝ) else 0) :=
      Equiv.sum_comp U (fun z => if z ∈ A then (1:ℝ) else 0)
    _ = _ := by rw [← sum_filter] ; simp

lemma dbBounds (A B R : Finset G) (U V : G ≃ G) (hs : A ⊆ B)
    (ht : R ⊆ B) (h : ∀ z, U z ∈ R → V z ∈ B) :
    A.card-((B.card:ℝ)-R.card) ≤ dbProd A B U V ∧ dbProd A B U V ≤ A.card := by
  constructor
  · rw [← dbMass A U, ← dbMass B U, ← dbMass R U, ← sum_sub_distrib, ← sum_sub_distrib]
    refine sum_le_sum fun z _ => ?_
    by_cases hr : U z ∈ R
    · simp [dbI,hr,ht hr,h z hr]
    by_cases ha : U z ∈ A
    · simp [dbI,hr,ha,hs ha] ; split <;> norm_num
    simp [dbI,hr,ha]
    split <;> norm_num
  · rw [← dbMass A U]
    refine sum_le_sum fun z _ => ?_
    by_cases ha : U z ∈ A
    · simp [dbI,ha] ; split <;> norm_num
    simp [dbI,ha]

structure DBStats (A B R : Finset G) (m : ℝ) : Prop where
  ab : A ⊆ B
  rb : R ⊆ B
  bp : 0 < (B.card:ℝ)
  mp : 100 ≤ m
  scale : (A.card:ℝ)^2 = B.card*m
  loss : 1000*((B.card:ℝ)-R.card) ≤ A.card

def dbRow (A B : Finset G) (m : ℝ) (U : G ≃ G) (z : G) : ℝ :=
  (B.card*dbI A U z-A.card*dbI B U z)/(B.card*Real.sqrt m)

variable {A B R : Finset G} {m : ℝ}

lemma dbNorm (ht : DBStats A B R m) (U V : G ≃ G) :
    (B.card:ℝ)^2*m*(∑ z, dbRow A B m U z * dbRow A B m V z) =
      ∑ z, (B.card*dbI A U z-A.card*dbI B U z)*(B.card*dbI A V z-A.card*dbI B V z) := by
  have hm : 0 < m := by linarith [ht.mp]
  have hb := ht.bp
  rw [mul_sum]
  refine sum_congr rfl fun z _ => ?_
  unfold dbRow
  rw [div_mul_div_comm, ← sq, mul_pow,Real.sq_sqrt hm.le]
  exact mul_div_cancel₀ _ (by positivity)

lemma dbNegative (ht : DBStats A B R m) (U V : G ≃ G)
    (h : ∀ z, U z ∈ R → V z ∈ B) (h' : ∀ z, V z ∈ R → U z ∈ B)
    (hone : dbProd A A U V ≤ 1) :
    ∑ z, dbRow A B m U z * dbRow A B m V z ≤ -(9/10) := by
  have hm : 0 < m := by linarith [ht.mp]
  have hb := ht.bp
  have hba := (dbBounds A B R V U ht.ab ht.rb h').1
  unfold dbProd at hba
  simp_rw [mul_comm (dbI A V _) (dbI B U _)] at hba
  have hneg := rawDeficit univ (dbI A U) (dbI B U) (dbI A V) (dbI B V)
    A.card B.card (B.card-R.card) (by positivity) hb.le hone
    (dbBounds A B R U V ht.ab ht.rb h).1 hba (dbBounds B B R U V (by rfl) ht.rb h).2
  apply le_of_mul_le_mul_left _ (show 0 < (B.card:ℝ)^2*m by positivity)
  rw [dbNorm ht]
  apply hneg.trans
  have hcost := mul_le_mul_of_nonneg_left ht.loss
    (show 0 ≤ (A.card:ℝ)*B.card by positivity)
  linarith only [hcost,sq_nonneg (B.card:ℝ),congrArg (fun n : ℝ => (B.card:ℝ)*n) ht.scale,
    mul_le_mul_of_nonneg_left ht.mp (sq_nonneg (B.card:ℝ))]

lemma dbEdge (ht : DBStats A B R m) (U V : G ≃ G)
    (h : ∀ z, U z ∈ R → V z ∈ B) (h' : ∀ z, V z ∈ R → U z ∈ B) :
    |m*((∑ z, dbRow A B m U z * dbRow A B m V z)+1)| ≤ dbProd A A U V+(1/100)*m := by
  have hb := ht.bp
  have hab := dbBounds A B R U V ht.ab ht.rb h
  have hba := dbBounds A B R V U ht.ab ht.rb h'
  have hbb := dbBounds B B R U V (by rfl) ht.rb h
  have idn (z : G) :
      (B.card*dbI A U z-A.card*dbI B U z)*(B.card*dbI A V z-A.card*dbI B V z) =
      (B.card:ℝ)^2*(dbI A U z*dbI A V z) -
        A.card*(B.card:ℝ)*(dbI A U z*dbI B V z) -
        A.card*(B.card:ℝ)*(dbI A V z*dbI B U z) +
        (A.card:ℝ)^2*(dbI B U z*dbI B V z) := by ring
  have hn := dbNorm ht U V
  simp only [idn,sum_add_distrib,sum_sub_distrib,← mul_sum] at hn
  have hc : (A.card:ℝ) ≤ B.card := by exact_mod_cast card_le_card ht.ab
  have he : 0 ≤ (B.card:ℝ)-R.card := sub_nonneg.mpr (by exact_mod_cast card_le_card ht.rb)
  have hpo : 0 ≤ dbProd A A U V := by
    refine sum_nonneg fun z _ => ?_
    unfold dbI
    split_ifs <;> norm_num
  have hh : 0 ≤ (A.card:ℝ)*B.card := by positivity
  have hcost := mul_le_mul_of_nonneg_left ht.loss hh
  have hcost' := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hc (Nat.cast_nonneg (α:=ℝ) A.card)) he
  have hsc := congrArg (fun n : ℝ => (B.card:ℝ)*n) ht.scale
  have ab1 := mul_le_mul_of_nonneg_left hab.1 hh
  have ab2 := mul_le_mul_of_nonneg_left hab.2 hh
  have ba1 := mul_le_mul_of_nonneg_left hba.1 hh
  have ba2 := mul_le_mul_of_nonneg_left hba.2 hh
  have bb1 := mul_le_mul_of_nonneg_left hbb.1 (sq_nonneg (A.card:ℝ))
  have bb2 := mul_le_mul_of_nonneg_left hbb.2 (sq_nonneg (A.card:ℝ))
  have haa := mul_nonneg (sq_nonneg (B.card:ℝ)) hpo
  have hn' := mul_nonneg (sq_nonneg (A.card:ℝ)) hb.le
  unfold dbProd at ab1 ab2 ba1 ba2 bb1 bb2 haa ⊢
  rw [abs_le]
  constructor <;> apply le_of_mul_le_mul_left _ (sq_pos_of_pos hb)
  · linarith only [hn,ab2,ba2,bb1,hsc,hcost,hcost',haa,hn']
  · linarith only [hn,ab1,ba1,bb2,hsc,hcost,hn']

variable {M : ℕ} [NeZero M]

lemma dbOne (A B : Finset (ZMod M)) (U V : ZMod M ≃ ZMod M)
    (hf : Free3 A) {x : ZMod M} (hx : x ∈ A) (he : ∀ z, U z + V z = x + x) :
    dbProd (cut A B 0) (cut A B 0) U V ≤ 1 := by
  have ht : (({x} : Finset (ZMod M)).card:ℝ) = 1 := by simp
  rw [← ht, ← dbMass {x} U]
  refine sum_le_sum fun z _ => ?_
  by_cases hu : U z ∈ cut A B 0
  · by_cases hv : V z ∈ cut A B 0
    · have h := hf (U z) (by simpa using (mem_filter.mp hu).2)
        x hx (V z) (by simpa using (mem_filter.mp hv).2) (he z)
      have hx' : x ∈ cut A B 0 := h ▸ hu
      simp [dbI, hv,h,hx']
    simp [dbI,hv] ; split <;> norm_num
  simp [dbI,hu] ; split <;> norm_num

end
end RothNumberEstimate

end

section

open Finset
namespace RothNumberEstimate
noncomputable section

variable {M : ℕ} [NeZero M]

def dbDbl (x : ZMod M) := x+x

omit [NeZero M] in
lemma dbInv (ho : Odd M) : ∃ t : ZMod M, t+t=1 := by
  obtain ⟨k,hk⟩ := ho
  refine ⟨k+1,?_⟩
  have hh : (2:ZMod M)*k+1=0 := by
    calc
      _ = ((2*k+1:ℕ):ZMod M) := by push_cast ; rfl
      _ = 0 := by rw [← hk,ZMod.natCast_self]
  calc
    _ = (2:ZMod M)*k+1+1 := by ring
    _ = 1 := by rw [hh,zero_add]

omit [NeZero M] in
lemma dbInj (ho : Odd M) : Function.Injective (dbDbl (M:=M)) := by
  obtain ⟨t,ht⟩ := dbInv ho
  have h (x : ZMod M) : t*dbDbl x = x := by
    unfold dbDbl
    rw [mul_add, ← add_mul,ht,one_mul]
  intro x y he
  rw [← h x,he,h]

/-- Lift the frequency list without merging different representatives.  Using
only residue representatives could enlarge the regularity tolerance. -/
lemma dbLift (ho : Odd M) (S : Finset ℕ) :
    ∃ S' : Finset ℕ, S'.card = S.card ∧
    ∀ r : ℝ, ball M S' r = (ball M S r).image dbDbl := by
  obtain ⟨t,ht⟩ := dbInv ho
  let f (a : ℕ) := ((a:ZMod M)*t).val+a*M
  have hmono (a b : ℕ) (hab : a < b) : f a < f b := by
    have h := Nat.mul_le_mul_right M hab
    change (a+1)*M ≤ b*M at h
    rw [Nat.add_mul,one_mul] at h
    have hv := ZMod.val_lt ((a:ZMod M)*t)
    unfold f
    omega
  have hinj : Function.Injective f := StrictMono.injective (fun _ _ h => hmono _ _ h)
  refine ⟨S.image f,card_image_of_injective _ hinj,?_⟩
  have he (a : ℕ) (x : ZMod M) : (f a:ZMod M)*dbDbl x = (a:ZMod M)*x := by
    have hm : (f a : ZMod M) = (a:ZMod M)*t := by
      unfold f
      rw [Nat.cast_add,Nat.cast_mul,ZMod.natCast_self,mul_zero,add_zero,ZMod.natCast_zmod_val]
    rw [hm,mul_assoc]
    unfold dbDbl
    rw [mul_add, ← add_mul,ht,one_mul]
  have hball (x : ZMod M) (r : ℝ) : dbDbl x ∈ ball M (S.image f) r ↔ x ∈ ball M S r := by
    simp only [ball,mem_filter,mem_univ,true_and,forall_mem_image,he]
  intro r
  ext x
  constructor
  · intro hx
    have h : dbDbl (t*x) = x := by unfold dbDbl ; rw [← add_mul, ht, one_mul]
    exact mem_image.mpr ⟨t*x,(hball _ _).mp (by rw [h] ; exact hx),h⟩
  · intro hx
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hx
    exact (hball _ _).mpr hz

lemma dbReg (ho : Odd M) {S T : Finset ℕ} (ht : T.card = S.card)
    (ht' : ∀ r : ℝ, ball M T r = (ball M S r).image dbDbl)
    {r ε : ℝ} (hr : Reg M S r ε) : Reg M T r ε := by
  have e : thin T ε = thin S ε := by simp [thin,ht]
  unfold Reg at hr ⊢
  rw [e,ht',ht',card_image_of_injective _ (dbInj ho),card_image_of_injective _ (dbInj ho)]
  exact hr

end
end RothNumberEstimate

end

section

open Finset
namespace RothNumberEstimate
noncomputable section

open Real
variable {M : ℕ} [NeZero M] {S : Finset ℕ} {u v w ε L : ℝ}

lemma dbVol (hu : 0 < u) (he : 0 < ε) (hr : Reg M S u ε) :
    ((ball M S ((1+thin S ε)*u)).card:ℝ) ≤
      (1+ε)*(ball M S u).card ∧
    ((ball M S u).card:ℝ)-(ball M S ((1-thin S ε)*u)).card ≤ ε*(ball M S u).card := by
  have hh := mul_pos (thin_pos S he) hu
  have h1 : (1-thin S ε)*u ≤ u := by linarith
  have h2 : u ≤ (1+thin S ε)*u := by linarith
  have h3 : ((ball M S ((1-thin S ε)*u)).card:ℝ) ≤ (ball M S u).card := by
    exact_mod_cast card_le_card (ball_mono M S h1)
  have h4 : ((ball M S u).card:ℝ) ≤ (ball M S ((1+thin S ε)*u)).card := by
    exact_mod_cast card_le_card (ball_mono M S h2)
  unfold Reg at hr
  exact ⟨hr.trans (mul_le_mul_of_nonneg_left h3 (by positivity)),
    by linarith [mul_le_mul_of_nonneg_left h3 he.le]⟩

lemma dbStats (A : Finset (ZMod M)) (hu : 0 < u) (he : 0 < ε)
    (he1 : ε ≤ 1) (hr : Reg M S u ε)
    (hβ : 0.98 * exp (-L) ≤ den A (ball M S u) 0)
    (hep : ε = exp (-L) / 10 ^ 6)
    (hm : 100 ≤ den A (ball M S u) 0 * (cut A (ball M S u) 0).card) :
    DBStats (cut A (ball M S u) 0) (ball M S u) (ball M S ((1-thin S ε)*u))
      (den A (ball M S u) 0 * (cut A (ball M S u) 0).card) ∧
    (ball M S ((1+thin S ε)*u)).card*(den A (ball M S u) 0^2/2) ≤
      den A (ball M S u) 0 * (cut A (ball M S u) 0).card := by
  have hb : (0:ℝ) < (ball M S u).card := by
    exact_mod_cast card_pos.mpr (show (ball M S u).Nonempty from ⟨0,ball_zero S hu.le⟩)
  have heq : den A (ball M S u) 0 * (ball M S u).card =
      ((cut A (ball M S u) 0).card:ℝ) := div_mul_cancel₀ _ hb.ne'
  obtain ⟨hv,hl⟩ := dbVol hu he hr
  constructor
  · refine ⟨filter_subset _ _,ball_mono M S ?_,hb,hm,?_,?_⟩
    · linarith [mul_pos (thin_pos S he) hu]
    · rw [← heq]
      ring
    · rw [← heq]
      have h : 1000*ε ≤ den A (ball M S u) 0 := by linarith
      linarith only [hl,mul_le_mul_of_nonneg_right h hb.le]
  · have hh : ((ball M S ((1+thin S ε)*u)).card:ℝ) ≤ 2*(ball M S u).card := by
      linarith [mul_le_mul_of_nonneg_right he1 hb.le]
    rw [← heq]
    linarith only [mul_le_mul_of_nonneg_right hh (sq_nonneg (den A (ball M S u) 0))]

lemma dbRatio (A : Finset (ZMod M)) (ho : Odd M)
    (hv : 0 < v) (he : 0 < ε) (he1 : ε ≤ 1) (hr : Reg M S v ε)
    (ha : 0.98 * exp (-L) ≤ den A (ball M S v) 0) (p : ℕ)
    (hscale : (0.8 : ℝ) ^ p ≤ 0.49 * exp (-L) * 0.9 ^ p) :
    (((ball M S ((1+thin S ε/2)*v)).image dbDbl).card:ℝ)*(4/5)^p ≤
      ((cut A (ball M S v) 0).image dbDbl).card*(9/10:ℝ)^p := by
  have hb : (0:ℝ) < (ball M S v).card := by
    exact_mod_cast card_pos.mpr (show (ball M S v).Nonempty from ⟨0,ball_zero S hv.le⟩)
  have hv' := (dbVol hv he hr).1
  have hv'' : ((ball M S ((1+thin S ε/2)*v)).card:ℝ) ≤
      (ball M S ((1+thin S ε)*v)).card := by
    exact_mod_cast card_le_card (ball_mono M S
      (show (1+thin S ε/2)*v ≤ (1+thin S ε)*v by linarith [mul_pos (thin_pos S he) hv]))
  have h : ((ball M S ((1+thin S ε/2)*v)).card:ℝ) ≤ 2*(ball M S v).card := by
    linarith only [hv',hv'',mul_le_mul_of_nonneg_right he1 hb.le]
  have h' := (le_div_iff₀ hb).mp ha
  have h'' : ((ball M S ((1+thin S ε/2)*v)).card:ℝ)*(0.49*exp (-L)) ≤
      (cut A (ball M S v) 0).card := by
    linarith only [h',mul_le_mul_of_nonneg_right h (exp_pos (-L)).le]
  rw [card_image_of_injective _ (dbInj ho),card_image_of_injective _ (dbInj ho),
    show (4/5:ℝ)=0.8 by norm_num, show (9/10:ℝ)=0.9 by norm_num]
  apply (mul_le_mul_of_nonneg_left hscale (Nat.cast_nonneg _)).trans
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right h'' (by positivity)

lemma dbContain (hv : 0 < v) (he : 0 < ε) (he1 : ε ≤ 1) {r : ℝ} (hr : r ≤ v)
    (x : ZMod M) (hx : x ∈ (ball M S ((1 + thin S ε / 2) * r)).image dbDbl) :
    x ∈ ball M S (4*v) := by
  obtain ⟨t,ht,rfl⟩ := mem_image.mp hx
  refine ball_mono M S ?_ (ball_add ht ht)
  have hh := mul_le_mul_of_nonneg_left hr (show 0 ≤ 1+thin S ε/2 by
    have := thin_pos S he
    positivity)
  linarith only [hh,hv,mul_le_mul_of_nonneg_right (thin_le S he1) hv.le]

lemma dbWithin (h12 : 100 * v ≤ thin S ε * u) (hv : 0 < v)
    (x : ZMod M) (hx : x ∈ ball M S (4 * v))
    (y : ZMod M) (hy : y ∈ ball M S (4 * v))
    (z : ZMod M) (hz : z ∈ ball M S ((1 - thin S ε) * u)) :
    x-y+z ∈ ball M S u ∧ x-y-z ∈ ball M S u := by
  have h : 4*v+4*v+(1-thin S ε)*u ≤ u := by linarith
  exact ⟨ball_mono M S h (ball_add (ball_sub hx hy) hz),
    ball_mono M S h (ball_sub (ball_sub hx hy) hz)⟩

lemma dbSupport (h12 : 100 * v ≤ thin S ε * u) (hv : 0 < v)
    (x : ZMod M) (hx : x ∈ ball M S (4 * v))
    (z : ZMod M) (hz : z ∈ ball M S u) :
    z-x ∈ ball M S ((1+thin S ε)*u) ∧ -z-x ∈ ball M S ((1+thin S ε)*u) := by
  have h : u+4*v ≤ (1+thin S ε)*u := by linarith
  exact ⟨ball_mono M S h (ball_sub hz hx),ball_mono M S h (ball_sub (ball_neg hz) hx)⟩

lemma dbMixed (A : Finset (ZMod M)) (h23 : 100 * w ≤ thin S ε * v) (hw : 0 < w)
    (x : ZMod M) (hx : x ∈ (cut A (ball M S v) 0).image dbDbl)
    (y : ZMod M) (hy : y ∈ (ball M S w).image dbDbl) :
    x+y ∈ (ball M S ((1+thin S ε/2)*v)).image dbDbl := by
  obtain ⟨t,ht,rfl⟩ := mem_image.mp hx
  obtain ⟨s,hs,rfl⟩ := mem_image.mp hy
  have h : v+w ≤ (1+thin S ε/2)*v := by linarith
  refine mem_image.mpr ⟨t+s,ball_mono M S h (ball_add (mem_filter.mp ht).1 hs),?_⟩
  unfold dbDbl
  abel

end
end RothNumberEstimate

end

section

open Finset
namespace RothNumberEstimate
noncomputable section

/-- The factor |C||E| comes from counting with the displaced window instead
of comparing the sizes of C and C−C. -/
lemma dbCross {G : Type} [AddCommGroup G] [Fintype G]
    (C E D : Finset G) (F H : G → G → ℝ)
    (p : ℕ) (hp : Even p) (hc : C.Nonempty) (he : E.Nonempty)
    (hsub : ∀ t ∈ D, ∀ y ∈ E, t + y ∈ C)
    (hneg : ∀ x ∈ C, ∀ y ∈ E, x - y ∈ D → ∑ z, F x z * H y z ≤ -(9 / 10))
    (hfrac : (C.card : ℝ) * (4 / 5) ^ p ≤ D.card * (9 / 10 : ℝ) ^ p) :
    (C.card:ℝ)^2*(4/5)^p ≤ gram C C univ F F (fun _ => 1) (fun _ => 1) p ∨
    (E.card:ℝ)^2*(4/5)^p ≤ gram E E univ H H (fun _ => 1) (fun _ => 1) p := by
  classical
  let R := fun x y => (∑ z, F x z*H y z)^p
  have mass : (E.card:ℝ)*C.card*(4/5)^p ≤ ∑ x ∈ C, ∑ y ∈ E, R x y := by
    have eq : (∑ y ∈ E, ((C.filter fun x => x-y ∈ D).card:ℝ)) = E.card*(D.card:ℝ) := by
      exact_mod_cast transferMass C D E hsub
    rw [sum_comm]
    calc
      _ ≤ (E.card:ℝ)*(D.card*(9/10:ℝ)^p) := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left hfrac (by positivity)
      _ = ∑ y ∈ E, ((C.filter fun x => x-y ∈ D).card:ℝ)*(9/10)^p := by
        rw [← sum_mul,eq,mul_assoc]
      _ ≤ _ := by
        refine sum_le_sum fun y hy => ?_
        let U := C.filter fun x => x-y ∈ D
        calc
          _ = ∑ _x ∈ U, (9/10:ℝ)^p := by simp [U]
          _ ≤ ∑ x ∈ U, R x y := by
            refine sum_le_sum fun x hx => ?_
            obtain ⟨hx,hxy⟩ := mem_filter.mp hx
            have hh := hneg x hx y hy hxy
            unfold R
            rw [← hp.neg_pow (∑ z, F x z*H y z)]
            exact pow_le_pow_left₀ (by norm_num) (by linarith) p
          _ ≤ _ := sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
            fun x _ _ => hp.pow_nonneg _
  have factor (U V : Finset G) (A B : G → G → ℝ) (s t : ℝ) :
      gram U V univ A B (fun _ => s) (fun _ => t) p =
        s*t * gram U V univ A B (fun _ => 1) (fun _ => 1) p := by
    simp only [gram,one_mul,mul_sum]
  have mixed : gram C E univ F H (fun _ => 1) (fun _ => 1) p =
      ∑ x ∈ C, ∑ y ∈ E, R x y := by simp only [gram,R,one_mul]
  have t := tensorCompare C E univ F H p (fun _ => (E.card:ℝ)) (fun _ => (C.card:ℝ))
  rw [factor C E F H (E.card:ℝ) (C.card:ℝ),factor C C F F (E.card:ℝ) (E.card:ℝ),
    factor E E H H (C.card:ℝ) (C.card:ℝ),mixed] at t
  have hcp : (0:ℝ) < C.card := by exact_mod_cast card_pos.mpr hc
  have hep : (0:ℝ) < E.card := by exact_mod_cast card_pos.mpr he
  by_contra! h
  have h1 := mul_lt_mul_of_pos_left h.1 (mul_pos hep hep)
  have h2 := mul_lt_mul_of_pos_left h.2 (mul_pos hcp hcp)
  have h3 := mul_le_mul_of_nonneg_left mass (mul_pos hep hcp).le
  linarith only [t,h1,h2,h3]

/-- Selection with the loss due to boundary trimming already budgeted in
the central moment. -/
lemma dbSelect {G : Type} [Fintype G]
    (W Z : Finset G) (F : G → G → ℝ) (B : G → G → Bool)
    (p : ℕ) (m η : ℝ) (hm : 0 < m) (hη : 0 < η) (hw : W.Nonempty) (hz : Z.Nonempty)
    (hzη : Z.card * η ≤ m)
    (edge : ∀ x ∈ W, ∀ y ∈ W, |m * ((∑ i, F x i * F y i) + 1)| ≤ overlap Z B x y + (1 / 100) * m)
    (high : (W.card : ℝ) ^ 2 * (4 / 5) ^ p ≤ gram W W univ F F (fun _ => 1) (fun _ => 1) p)
    (join : (101 / 100 : ℝ) ^ (2 * p) * (2 + 100 * (6 / 5) ^ (2 * p)) ≤
      Nat.choose (2 * p) p * (4 / 5 : ℝ) ^ p) :
    ∃ X ⊆ W, η^p*W.card ≤ (X.card:ℝ) ∧
      100*(∑ x ∈ X, ∑ y ∈ X, if overlap Z B x y < (6/5)*m then (1:ℝ) else 0)
      < (X.card:ℝ)^2 := by
  let L := (η^p*W.card)^2
  have hw' : 0 < (W.card:ℝ) := by exact_mod_cast card_pos.mpr hw
  have hl : 0 < L := by unfold L ; positivity
  have zcost : (Z.card:ℝ)^(2*p)*L ≤ m^(2*p)*(W.card:ℝ)^2 := by
    unfold L
    rw [mul_pow,← pow_mul,Nat.mul_comm p 2,← mul_assoc,← mul_pow]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hzη _) (by positivity)
  have hnum :
      (1+1/100:ℝ)^(2*p) * ((Z.card:ℝ)^(2*p)*L + (W.card:ℝ)^2*(100*((6/5)*m)^(2*p))
        + (W.card:ℝ)^2*m^(2*p)) ≤
        m^(2*p)*(Nat.choose (2*p) p * gram W W univ F F (fun _ => 1) (fun _ => 1) p) := by
    calc
      _ ≤ (1+1/100:ℝ)^(2*p) * (m^(2*p)*(W.card:ℝ)^2 + (W.card:ℝ)^2*(100*((6/5)*m)^(2*p))
            + (W.card:ℝ)^2*m^(2*p)) :=
        mul_le_mul_of_nonneg_left (add_le_add (add_le_add zcost le_rfl) le_rfl) (by positivity)
      _ = (m^(2*p)*(W.card:ℝ)^2)*((101/100:ℝ)^(2*p)*(2+100*(6/5)^(2*p))) := by
        rw [mul_pow (6/5:ℝ)]
        ring
      _ ≤ (m^(2*p)*(W.card:ℝ)^2)*(Nat.choose (2*p) p*(4/5:ℝ)^p) :=
        mul_le_mul_of_nonneg_left join (by positivity)
      _ = m^(2*p)*((Nat.choose (2*p) p:ℝ)*((W.card:ℝ)^2*(4/5)^p)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left high (by positivity)) (by positivity)
  obtain ⟨X,hx,hL,hbad⟩ := gramToFibre W Z hz B univ F (2*p) p (by omega)
    m (1/100) 100 ((6/5)*m) L hm.le (by norm_num) (by norm_num) (by positivity) hl edge hnum
  unfold L at hL
  exact ⟨X,hx,by nlinarith [Nat.cast_nonneg (α:=ℝ) X.card],hbad⟩

end
end RothNumberEstimate

end

section

open Finset
namespace RothNumberEstimate
noncomputable section

variable {M : ℕ} [NeZero M]

abbrev dbPlus (x : ZMod M) : ZMod M ≃ ZMod M := Equiv.addLeft x

abbrev dbMinus (x : ZMod M) : ZMod M ≃ ZMod M :=
  (Equiv.addLeft x).trans (Equiv.neg _)

lemma dbCorr (A : Finset (ZMod M)) (U V : ZMod M ≃ ZMod M) (d : ZMod M)
    (h : ∀ z, U z + d = V z) :
    dbProd A A U V = corr A d := by
  rw [corr,← dbMass _ U]
  refine sum_congr rfl fun z _ => ?_
  by_cases hu : U z ∈ A <;> simp [dbI,cut,hu,h]

lemma dbOverlap (A W Z : Finset (ZMod M)) (U : ZMod M → ZMod M ≃ ZMod M)
    (h : ∀ x ∈ W, ∀ z, U x z ∈ A → z ∈ Z) (x : ZMod M) (hx : x ∈ W) (y : ZMod M) :
    overlap Z (fun z t => decide (U t z ∈ A)) x y = dbProd A A (U x) (U y) := by
  unfold dbProd
  rw [← sum_subset (subset_univ Z) (f := fun z => dbI A (U x) z * dbI A (U y) z)
    (fun z _ hz => by simp [dbI, mt (h x hx z) hz])]
  refine sum_congr rfl fun z _ => ?_
  by_cases hu : U x z ∈ A <;> simp [dbI,hu]

def DBPopular (A W : Finset (ZMod M)) (m q : ℝ) : Prop :=
  ∃ X ⊆ W, X.Nonempty ∧ q*W.card ≤ (X.card:ℝ) ∧
    100*(∑ x ∈ X, ∑ y ∈ X, if corr A (x-y) < 1.2*m then (1:ℝ) else 0)
      < (X.card:ℝ)^2

lemma dbSelf (A B R W Z : Finset (ZMod M)) (U : ZMod M → ZMod M ≃ ZMod M)
    (p : ℕ) (m η : ℝ) (ht : DBStats A B R m) (hη : 0 < η) (hw : W.Nonempty)
    (hz : Z.Nonempty) (hzη : Z.card * η ≤ m)
    (h : ∀ x ∈ W, ∀ y ∈ W, ∀ z, U x z ∈ R → U y z ∈ B)
    (hs : ∀ x ∈ W, ∀ z, U x z ∈ A → z ∈ Z)
    (hc : ∀ x y, dbProd A A (U x) (U y) = corr A (x - y))
    (high : (W.card : ℝ) ^ 2 * (4 / 5) ^ p ≤ gram W W univ
      (fun x => dbRow A B m (U x)) (fun x => dbRow A B m (U x)) (fun _ => 1) (fun _ => 1) p)
    (join : (101 / 100 : ℝ) ^ (2 * p) * (2 + 100 * (6 / 5) ^ (2 * p)) ≤
      Nat.choose (2 * p) p * (4 / 5 : ℝ) ^ p) :
    DBPopular A W m (η^p) := by
  let sel := fun (z t : ZMod M) => decide (U t z ∈ A)
  have he (x : ZMod M) (hx : x ∈ W) (y : ZMod M) (hy : y ∈ W) :
      |m*((∑ z, dbRow A B m (U x) z * dbRow A B m (U y) z)+1)| ≤
        overlap Z sel x y+(1/100)*m := by
    unfold sel
    rw [dbOverlap A W Z U hs x hx y]
    exact dbEdge ht _ _ (h x hx y hy) (h y hy x hx)
  obtain ⟨X,hx,hL,hbad⟩ := dbSelect W Z (fun x => dbRow A B m (U x)) sel p m η
    (by linarith [ht.mp]) hη hw hz hzη he high join
  have hw' : 0 < (W.card:ℝ) := by exact_mod_cast card_pos.mpr hw
  have hx' : 0 < (X.card:ℝ) := lt_of_lt_of_le (by positivity) hL
  refine ⟨X,hx,card_pos.mp (by exact_mod_cast hx'),hL,?_⟩
  apply lt_of_eq_of_lt _ hbad
  congr 1
  refine sum_congr rfl fun x hx' => sum_congr rfl fun y _ => ?_
  unfold sel
  rw [dbOverlap A W Z U hs x (hx hx') y,hc,show (1.2:ℝ)=6/5 by norm_num]

lemma dbTransfer (A B R C E D K Z : Finset (ZMod M)) (p : ℕ) (m η : ℝ)
    (ht : DBStats (cut A B 0) B R m) (hf : Free3 A) (hp : Even p) (hη : 0 < η)
    (hc : C.Nonempty) (he : E.Nonempty) (hz : Z.Nonempty) (hzη : Z.card * η ≤ m)
    (hsub : ∀ t ∈ D, ∀ y ∈ E, t + y ∈ C)
    (hd : ∀ t ∈ D, ∃ d ∈ A, t = d + d)
    (hck : C ⊆ K) (hek : E ⊆ K)
    (ha : ∀ x ∈ K, ∀ y ∈ K, ∀ z ∈ R, (x - y) + z ∈ B ∧ (x - y) - z ∈ B)
    (hs : ∀ x ∈ K, ∀ z ∈ B, z - x ∈ Z ∧ -z - x ∈ Z)
    (hfrac : (C.card : ℝ) * (4 / 5) ^ p ≤ D.card * (9 / 10 : ℝ) ^ p)
    (join : (101 / 100 : ℝ) ^ (2 * p) * (2 + 100 * (6 / 5) ^ (2 * p)) ≤
      Nat.choose (2 * p) p * (4 / 5 : ℝ) ^ p) :
    DBPopular (cut A B 0) C m (η^p) ∨ DBPopular (cut A B 0) E m (η^p) := by
  let A' := cut A B 0
  let F := fun x => dbRow A' B m (dbPlus x)
  let H := fun x => dbRow A' B m (dbMinus x)
  have hneg (x : ZMod M) (hx : x ∈ C) (y : ZMod M) (hy : y ∈ E) (hd' : x-y ∈ D) :
      ∑ z, F x z*H y z ≤ -(9/10) := by
    obtain ⟨t,ht',heq⟩ := hd _ hd'
    apply dbNegative ht (dbPlus x) (dbMinus y)
    · intro z hz
      have hh := (ha x (hck hx) y (hek hy) _ hz).2
      change x-y-(x+z) ∈ B at hh
      change -(y+z) ∈ B
      rwa [show x-y-(x+z) = -(y+z) by abel] at hh
    · intro z hz
      have hh := (ha x (hck hx) y (hek hy) _ hz).2
      change x-y-(-(y+z)) ∈ B at hh
      change x+z ∈ B
      rwa [show x-y-(-(y+z)) = x+z by abel] at hh
    · refine dbOne A B _ _ hf ht' fun z => ?_
      change x+z+(-(y+z))=t+t
      rw [← heq]
      abel
  rcases dbCross C E D F H p hp hc he hsub hneg hfrac with h|h
  · left
    refine dbSelf A' B R C Z dbPlus p m η ht hη hc hz hzη ?_ ?_ ?_ h join
    · intro x hx y hy z hz
      have hh := (ha y (hck hy) x (hck hx) _ hz).1
      change y-x+(x+z) ∈ B at hh
      change y+z ∈ B
      rwa [show y-x+(x+z)=y+z by abel] at hh
    · intro x hx z hz
      have hh := (hs x (hck hx) _ (ht.ab hz)).1
      change x+z-x ∈ Z at hh
      rwa [add_sub_cancel_left] at hh
    · intro x y
      unfold dbProd
      simp_rw [mul_comm (dbI A' (dbPlus x) _) (dbI A' (dbPlus y) _)]
      refine dbCorr A' (dbPlus y) (dbPlus x) _ fun z => ?_
      change y+z+(x-y)=x+z
      abel
  · right
    refine dbSelf A' B R E Z dbMinus p m η ht hη he hz hzη ?_ ?_ ?_ h join
    · intro x hx y hy z hz
      have hh := (ha x (hek hx) y (hek hy) _ hz).1
      change x-y+(-(x+z)) ∈ B at hh
      change -(y+z) ∈ B
      rwa [show x-y+(-(x+z))= -(y+z) by abel] at hh
    · intro x hx z hz
      have hh := (hs x (hek hx) _ (ht.ab hz)).2
      change -(-(x+z))-x ∈ Z at hh
      rwa [neg_neg,add_sub_cancel_left] at hh
    · intro x y
      refine dbCorr A' (dbMinus x) (dbMinus y) _ fun z => ?_
      change -(x+z)+(x-y)= -(y+z)
      abel

end
end RothNumberEstimate

end

section

open Finset
namespace RothNumberEstimate
noncomputable section

open Real
variable {M : ℕ} [NeZero M] {S : Finset ℕ} {u v w ε L : ℝ}

lemma dbChoose (A : Finset (ZMod M)) (hf : Free3 A) (ho : Odd M)
    (hu : 0 < u) (hv : 0 < v) (hw : 0 < w)
    (he : 0 < ε) (he1 : ε ≤ 1)
    (h1 : Reg M S u ε) (h2 : Reg M S v ε)
    (h12 : 100 * v ≤ thin S ε * u) (h23 : 100 * w ≤ thin S ε * v)
    (hβ : 0.98 * exp (-L) ≤ den A (ball M S u) 0)
    (ha : 0.98 * exp (-L) ≤ den A (ball M S v) 0)
    (hep : ε = exp (-L) / 10 ^ 6)
    (hm : 100 ≤ den A (ball M S u) 0 * (cut A (ball M S u) 0).card)
    (p : ℕ) (hp : Even p) (hscale : (0.8 : ℝ) ^ p ≤ 0.49 * exp (-L) * 0.9 ^ p)
    (join : (1.01 : ℝ) ^ (2 * p) * (2 + 100 * 1.2 ^ (2 * p)) ≤
      (Nat.choose (2 * p) p : ℝ) * 0.8 ^ p) :
    let A' := cut A (ball M S u) 0
    let m := den A (ball M S u) 0*A'.card
    let q := (den A (ball M S u) 0^2/2)^p
    DBPopular A' ((ball M S ((1+thin S ε/2)*v)).image dbDbl) m q ∨
    DBPopular A' ((ball M S w).image dbDbl) m q := by
  obtain ⟨ht,hzη⟩ := dbStats A hu he he1 h1 hβ hep hm
  have hh := thin_pos S he
  have hβ' : 0 < den A (ball M S u) 0 := lt_of_lt_of_le (by positivity) hβ
  have hwv : w ≤ v := by
    linarith only [hv,h23,mul_le_mul_of_nonneg_right (thin_le S he1) hv.le]
  have hl (r : ℝ) (hr : 0 < r) : r ≤ (1+thin S ε/2)*r := by linarith [mul_pos hh hr]
  have hc : ((ball M S ((1+thin S ε/2)*v)).image dbDbl).Nonempty :=
    ⟨dbDbl 0,mem_image_of_mem _ (ball_zero S (hv.le.trans (hl v hv)))⟩
  have he' : ((ball M S w).image dbDbl).Nonempty :=
    ⟨dbDbl 0,mem_image_of_mem _ (ball_zero S hw.le)⟩
  have hz : (ball M S ((1+thin S ε)*u)).Nonempty :=
    ⟨0,ball_zero S (by positivity)⟩
  have hd : ∀ t ∈ (cut A (ball M S v) 0).image dbDbl, ∃ d ∈ A, t=d+d := by
    intro t ht
    obtain ⟨d,hd,rfl⟩ := mem_image.mp ht
    exact ⟨d,by simpa using (mem_filter.mp hd).2,rfl⟩
  have hck : (ball M S ((1+thin S ε/2)*v)).image dbDbl ⊆ ball M S (4*v) :=
    fun {x} hx => dbContain hv he he1 le_rfl x hx
  have hek : (ball M S w).image dbDbl ⊆ ball M S (4*v) := by
    intro x hx
    apply dbContain hv he he1 hwv x
    exact image_mono dbDbl (ball_mono M S (hl _ hw)) hx
  have hfrac := dbRatio A ho hv he he1 h2 ha p hscale
  exact dbTransfer A _ _ _ _ _ _ _ p _ _ ht hf hp (by positivity) hc he' hz hzη
    (dbMixed A h23 hw) hd hck hek (dbWithin h12 hv) (dbSupport h12 hv) hfrac (by
      rw [show (101/100:ℝ)=1.01 by norm_num,show (6/5:ℝ)=1.2 by norm_num,
        show (4/5:ℝ)=0.8 by norm_num]
      exact join)

lemma dbPackage (A W : Finset (ZMod M)) (ho : Odd M)
    (m q r : ℝ) (hrg : Reg M S r ε)
    (hwr : w ≤ r) (hrv : r ≤ v)
    (hl : (ball M S r).image dbDbl ⊆ W)
    (hu : W ⊆ (ball M S ((1 + thin S ε / 2) * r)).image dbDbl)
    (hlo : exp (-1000 * (1 + L) ^ 2) ≤ q)
    (h : DBPopular A W m q) :
    ∃ (X : Finset (ZMod M)) (S' : Finset ℕ) (r : ℝ),
      X.Nonempty ∧ S'.card ≤ S.card ∧ w ≤ r ∧ r ≤ v ∧ Reg M S' r ε ∧
      (∀ x ∈ X, x ∈ ball M S' ((1+thin S' ε/2)*r)) ∧
      exp (-1000*(1+L)^2) * (ball M S' r).card ≤ (X.card:ℝ) ∧
      100*(∑ x ∈ X, ∑ y ∈ X, if corr A (x-y) < 1.2*m then (1:ℝ) else 0) < (X.card:ℝ)^2 := by
  obtain ⟨X,hx,hx',hsize,hpop⟩ := h
  obtain ⟨T,ht,ht'⟩ := dbLift ho S
  refine ⟨X,T,r,hx',ht.le,hwr,hrv,dbReg ho ht ht' hrg,?_,?_,hpop⟩
  · have hh : thin T ε = thin S ε := by simp [thin,ht]
    rw [hh]
    intro x h
    rw [ht']
    exact hu (hx h)
  · rw [ht']
    have hh : (((ball M S r).image dbDbl).card:ℝ) ≤ W.card := by
      exact_mod_cast card_le_card hl
    exact (mul_le_mul hlo hh (by positivity) ((exp_pos _).le.trans hlo)).trans hsize

end
end RothNumberEstimate

end

section

open Finset Real
namespace RothNumberEstimate
noncomputable section

lemma junction (p : ℕ) (hp : 200 ≤ p) :
    (1.01:ℝ)^(2*p)*(2+100*1.2^(2*p)) ≤ (Nat.choose (2*p) p:ℝ)*0.8^p := by
  have hc : (4:ℝ)^p ≤ (2*(p:ℝ)+1)*(Nat.choose (2*p) p:ℝ) := by
    have hc : (4:ℕ)^p ≤ (2*p+1)*Nat.choose (2*p) p := by
      calc
        _ = 2^(2*p) := by rw [pow_mul]; norm_num
        _ = ∑ i ∈ range (2*p+1), (2*p).choose i := (Nat.sum_range_choose _).symm
        _ ≤ ∑ _i ∈ range (2*p+1), (2*p).choose p := sum_le_sum fun i _ => by
          simpa using Nat.choose_le_middle i (2*p)
        _ = _ := by simp
    exact_mod_cast hc
  have hs : 102*(2*(p:ℝ)+1) ≤ 2^p := by
    have h : 20 ≤ p := by omega
    clear hp hc
    induction p, h using Nat.le_induction with
    | base => norm_num
    | succ p h ih =>
      rw [pow_succ]
      push_cast
      have hh : (20:ℝ) ≤ p := by exact_mod_cast h
      linarith
  have h1 : (1:ℝ) ≤ 1.2^(2*p) := one_le_pow₀ (by norm_num)
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < 2*p+1 by positivity)
  calc
    _ ≤ (2*(p:ℝ)+1)*(1.01^(2*p)*(102*1.2^(2*p))) := by gcongr; linarith
    _ = 102*(2*(p:ℝ)+1)*(1.01^2*1.2^2)^p := by rw [mul_pow,pow_mul,pow_mul]; ring
    _ ≤ 2^p*(1.01^2*1.2^2)^p := by gcongr
    _ ≤ 4^p*0.8^p := by
      rw [← mul_pow, ← mul_pow (4 : ℝ) (0.8 : ℝ)]
      exact pow_le_pow_left₀ (by norm_num) (by norm_num) _
    _ ≤ _ := by rw [← mul_assoc]; gcongr

lemma momentScale {L : ℝ} (hl : 0 ≤ L) :
    0.8^(2*⌈100*(1+L)⌉₊) ≤ 0.49*exp (-L)*0.9^(2*⌈100*(1+L)⌉₊) := by
  let n := 2*⌈100*(1+L)⌉₊
  have hn : 200*(1+L) ≤ (n:ℝ) := by
    unfold n
    push_cast
    linarith [Nat.le_ceil (100*(1+L))]
  have h : (0.8:ℝ) ≤ exp (-1/10)*0.9 := by linarith [add_one_le_exp (-1/10)]
  have he : exp (-2:ℝ) ≤ 0.49 := by
    rw [exp_neg]
    exact (inv_le_iff_one_le_mul₀ (exp_pos _)).mpr (by linarith [add_one_le_exp 2])
  calc
    _ ≤ (exp (-1/10)*0.9)^n := pow_le_pow_left₀ (by norm_num) h _
    _ = exp ((n:ℝ)*(-1/10))*0.9^n := by rw [mul_pow,exp_nat_mul]
    _ ≤ exp (-2 + -L)*0.9^n := by gcongr; linarith
    _ ≤ 0.49*exp (-L)*0.9^n := by rw [exp_add]; gcongr

lemma fibreScale {L β : ℝ} (hl : 0 ≤ L) (hb : 0.98 * exp (-L) ≤ β) :
    exp (-1000*(1+L)^2) ≤ (β^2/2)^(2*⌈100*(1+L)⌉₊) := by
  let n := 2*⌈100*(1+L)⌉₊
  have hn : (n:ℝ) ≤ 202*(1+L) := by
    unfold n
    push_cast
    linarith [Nat.ceil_lt_add_one (show 0 ≤ 100*(1+L) by positivity)]
  have he : exp (-2:ℝ) ≤ 0.48 := by
    rw [exp_neg]
    exact (inv_le_iff_one_le_mul₀ (exp_pos _)).mpr (by linarith [add_one_le_exp 2])
  have h : exp (-2 + 2*(-L)) ≤ β^2/2 := by
    rw [exp_add,two_mul,exp_add]
    have h' := pow_le_pow_left₀ (by positivity) hb 2
    nlinarith [mul_le_mul_of_nonneg_right he (sq_nonneg (exp (-L)))]
  calc
    _ ≤ exp ((n:ℝ)*(-2 + 2*(-L))) := by
      apply exp_le_exp.mpr
      nlinarith [mul_le_mul_of_nonneg_right hn (show 0 ≤ 1+L by positivity)]
    _ ≤ (β^2/2)^n := by rw [exp_nat_mul]; gcongr

end
end RothNumberEstimate

end

section

open Finset
namespace RothNumberEstimate
noncomputable section

open Real
variable {M : ℕ} [NeZero M]

theorem popularExtraction (A : Finset (ZMod M)) (hf : Free3 A) (ho : Odd M)
    (S : Finset ℕ) (u v w ε L : ℝ)
    (hu : 0 < u) (hv : 0 < v) (hw : 0 < w)
    (he : 0 < ε) (he1 : ε ≤ 1) (hl : 0 ≤ L)
    (h1 : Reg M S u ε) (h2 : Reg M S v ε) (h3 : Reg M S w ε)
    (h12 : 100 * v ≤ thin S ε * u) (h23 : 100 * w ≤ thin S ε * v)
    (hβ : 0.98 * exp (-L) ≤ den A (ball M S u) 0)
    (ha : 0.98 * exp (-L) ≤ den A (ball M S v) 0)
    (hep : ε = exp (-L) / 10 ^ 6)
    (hm : 100 ≤ den A (ball M S u) 0 * (cut A (ball M S u) 0).card) :
    ∃ (X : Finset (ZMod M)) (S' : Finset ℕ) (r : ℝ),
      X.Nonempty ∧ S'.card ≤ S.card ∧ w ≤ r ∧ r ≤ v ∧ Reg M S' r ε ∧
      (∀ x ∈ X, x ∈ ball M S' ((1+thin S' ε/2)*r)) ∧
      exp (-1000*(1+L)^2) * (ball M S' r).card ≤ (X.card:ℝ) ∧
      100*(∑ x ∈ X, ∑ y ∈ X, if corr (cut A (ball M S u) 0) (x-y) <
        1.2*(den A (ball M S u) 0 * (cut A (ball M S u) 0).card) then (1:ℝ) else 0) <
        (X.card:ℝ)^2 := by
  let p := 2*⌈100*(1+L)⌉₊
  have hp : Even p := even_two_mul _
  have hp' : 200 ≤ p := by
    have hh : (100:ℝ) ≤ (⌈100*(1+L)⌉₊:ℝ) :=
      le_trans (by linarith) (Nat.le_ceil _)
    have h : 100 ≤ ⌈100*(1+L)⌉₊ := by exact_mod_cast hh
    unfold p
    omega
  have hwv : w ≤ v := by
    linarith only [hv,h23,mul_le_mul_of_nonneg_right (thin_le S he1) hv.le]
  have hs (r : ℝ) (hr : 0 < r) :
      (ball M S r).image dbDbl ⊆ (ball M S ((1+thin S ε/2)*r)).image dbDbl :=
    image_mono dbDbl (ball_mono M S (by linarith [mul_pos (thin_pos S he) hr]))
  have h := dbChoose A hf ho hu hv hw he he1 h1 h2 h12 h23 hβ ha hep hm p hp
    (momentScale hl) (junction p hp')
  have hfib := fibreScale hl hβ
  rcases h with h | h
  · exact dbPackage _ _ ho _ _ _ h2 hwv le_rfl (hs v hv) (by rfl) hfib h
  · exact dbPackage _ _ ho _ _ _ h3 le_rfl hwv (by rfl) (hs w hw) hfib h

end
end RothNumberEstimate

end

section

open Finset
namespace RothNumberEstimate
noncomputable section

variable {M : ℕ} [NeZero M]

omit [NeZero M] in
lemma den_le_one (A B : Finset (ZMod M)) (c : ZMod M) : den A B c ≤ 1 := by
  by_cases h : B = ∅
  · simp [den,h]
  have hb : (0:ℝ) < B.card := by exact_mod_cast card_pos.mpr (nonempty_iff_ne_empty.mpr h)
  apply (div_le_iff₀ hb).mpr
  rw [one_mul]
  exact_mod_cast card_le_card (show cut A B c ⊆ B from filter_subset _ _)

omit [NeZero M] in
lemma den_mul (A B : Finset (ZMod M)) (c : ZMod M) : den A B c * B.card = (cut A B c).card := by
  by_cases h : B = ∅
  · simp [h,cut]
  have hb : (0:ℝ) < B.card := by exact_mod_cast card_pos.mpr (nonempty_iff_ne_empty.mpr h)
  exact div_mul_cancel₀ _ hb.ne'

lemma den_shift (A B : Finset (ZMod M)) (x : ZMod M) :
    den (cut A univ x) B 0 = den A B x := by
  simp [den,cut]

lemma den_cut (A B C : Finset (ZMod M)) (x y : ZMod M) :
    den (cut (cut A univ x) B 0) C y ≤ den A C (y+x) := by
  have h : cut (cut (cut A univ x) B 0) C y ⊆ cut A C (y+x) := by
    intro z hz
    simp only [cut,mem_filter,mem_univ,add_zero,add_assoc] at hz ⊢
    exact ⟨hz.1,hz.2.2.2⟩
  exact div_le_div_of_nonneg_right (by exact_mod_cast card_le_card h) (by positivity)

lemma free_cut (A : Finset (ZMod M)) (x : ZMod M) (hf : Free3 A) : Free3 (cut A univ x) := by
  intro a ha b hb c hc he
  have h := hf (a+x) (mem_filter.mp ha).2 (b+x) (mem_filter.mp hb).2 (c+x)
    (mem_filter.mp hc).2 (by
      calc
        _ = a+c+(x+x) := by abel
        _ = b+x+(b+x) := by rw [he] ; abel)
  exact add_right_cancel h

omit [NeZero M] in
lemma centreRow (A W : Finset (ZMod M)) (c y : ZMod M) :
    (cut A W c).card ≤ (W.filter fun t => y+(t+c) ∈ A).card +
      (W.filter fun z => z+ -y ∉ W).card := by
  let E := W.filter fun z => z+ -y ∉ W
  let F := cut A W c
  have hs : F ⊆ (F \ E) ∪ E := by
    intro z hz
    by_cases h : z ∈ E
    · exact mem_union_right _ h
    · exact mem_union_left _ (mem_sdiff.mpr ⟨hz,h⟩)
  have ht : (F \ E).image (fun z => z+ -y) ⊆ W.filter (fun t => y+(t+c) ∈ A) := by
    intro t ht
    obtain ⟨z,hz,rfl⟩ := mem_image.mp ht
    obtain ⟨hf,he⟩ := mem_sdiff.mp hz
    obtain ⟨hw,ha⟩ := mem_filter.mp hf
    apply mem_filter.mpr
    refine ⟨Classical.byContradiction fun hn => he (mem_filter.mpr ⟨hw,hn⟩),?_⟩
    rwa [show y+(z+ -y+c) = z+c by abel]
  have hh := card_le_card ht
  rw [card_image_of_injective _ (fun _ _ h => add_right_cancel h)] at hh
  exact (card_le_card hs).trans ((card_union_le _ _).trans (Nat.add_le_add_right hh _))

lemma centreAverage (A : Finset (ZMod M)) (c : ZMod M) (S : Finset ℕ) {w u ε α : ℝ}
    (hw : 0 < w) (hu : 0 < u) (he : 0 < ε)
    (hr : Reg M S w ε) (hu' : u ≤ thin S ε * w)
    (ha : α ≤ den A (ball M S w) c) :
    (ball M S w).card*(α-ε) ≤ ∑ t ∈ ball M S w, den A (ball M S u) (t+c) := by
  let W := ball M S w
  let U := ball M S u
  have hBound (y : ZMod M) (hy : y ∈ U) :
      W.card*(α-ε) ≤ ∑ t ∈ W, if y+(t+c) ∈ A then (1:ℝ) else 0 := by
    have hl := mul_le_mul_of_nonneg_right ha (Nat.cast_nonneg (α:=ℝ) W.card)
    rw [den_mul] at hl
    have herr := reg_shift hw he hr (ball_neg (ball_mono M S hu' hy))
    have hh : ((cut A W c).card:ℝ) ≤ ((W.filter fun t => y+(t+c) ∈ A).card:ℝ) +
        (W.filter fun z => z+ -y ∉ W).card := by exact_mod_cast centreRow A W c y
    rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one]
    unfold W at *
    linarith only [hl,herr,hh]
  have hp : (0:ℝ) < U.card := by
    exact_mod_cast card_pos.mpr (show U.Nonempty from ⟨0,ball_zero S hu.le⟩)
  apply le_of_mul_le_mul_right _ hp
  calc
    _ = ∑ _y ∈ U, W.card*(α-ε) := by rw [sum_const,nsmul_eq_mul,mul_comm]
    _ ≤ ∑ y ∈ U, ∑ t ∈ W, if y+(t+c) ∈ A then (1:ℝ) else 0 := sum_le_sum hBound
    _ = _ := by
      rw [sum_comm,sum_mul]
      refine sum_congr rfl fun t _ => ?_
      rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one,den_mul]
      rfl

lemma centreSelection (A : Finset (ZMod M)) (c : ZMod M) (S : Finset ℕ) {w u v ε α : ℝ}
    (hw : 0 < w) (hu : 0 < u) (hv : 0 < v) (he : 0 < ε) (hea : 1000 * ε ≤ α)
    (hr : Reg M S w ε) (hu' : u ≤ thin S ε * w) (hv' : v ≤ thin S ε * w)
    (ha : α ≤ den A (ball M S w) c)
    (hcap : ∀ x, den A (ball M S u) x ≤ 1.01 * α ∧ den A (ball M S v) x ≤ 1.01 * α) :
    ∃ x, 0.98*α ≤ den A (ball M S u) x ∧ 0.98*α ≤ den A (ball M S v) x := by
  obtain ⟨t,_,h1,h2⟩ := commonCentre (ball M S w) ⟨0,ball_zero S hw.le⟩
    (fun t => den A (ball M S u) (t+c)) (fun t => den A (ball M S v) (t+c))
    (α-ε) (α-ε) (1.01*α)
    (centreAverage A c S hw hu he hr hu' ha) (centreAverage A c S hw hv he hr hv' ha)
    (fun t _ => hcap (t+c))
  exact ⟨t+c,by linarith only [h1,hea,he],by linarith only [h2,hea,he]⟩

end
end RothNumberEstimate

end

section

open Finset Real
namespace RothNumberEstimate
noncomputable section
variable {M : ℕ} [NeZero M] {S : Finset ℕ} {u v ε : ℝ} {x y : ZMod M}

lemma firstRadius {L : ℝ} (hl : 0 ≤ L) (hep : ε = exp (-L) / 10 ^ 6)
    (hs : (S.card : ℝ) ≤ 10 ^ 26 * (1 + L) ^ 7) (hu : 0 < u) :
    ∃ v, 0 < v ∧ exp (-160*(1+L))*u ≤ v ∧ v ≤ u ∧
      100*v ≤ thin S ε*u ∧ Reg M S v ε := by
  have he : 0 < ε := by rw [hep]; positivity
  have he1 : ε ≤ 1 := by rw [hep]; linarith [exp_le_one_iff.mpr (neg_nonpos.mpr hl)]
  have hp := thin_pos S he
  have hg := shrinkBudget hl hep hs (D:=1) (.inl rfl)
  rw [Nat.cast_one] at hg
  obtain ⟨v,hv,hv',hr⟩ := regularRadius M S (R:=thin S ε*u/100) (by positivity) he he1
  exact ⟨v,lt_of_lt_of_le (by positivity) hv,by nlinarith [mul_le_mul_of_nonneg_right hg hu.le],
    by nlinarith [thin_le S he1],by linarith,hr⟩

lemma afterShrink {L w r : ℝ} {j : ℕ} (hl : 0 ≤ L)
    (hw : exp (-(j : ℝ) * 1000 * (1 + L)) ≤ w) (hr : exp (-960 * (1 + L)) * w ≤ r) :
    exp (-((j:ℝ)+1)*1000*(1+L)) ≤ r := by
  refine le_trans ?_ ((mul_le_mul_of_nonneg_left hw (exp_pos _).le).trans hr)
  rw [← exp_add]
  exact exp_le_exp.mpr (by linarith)

theorem localGain {N j : ℕ} (A : Finset (ZMod (2 * N + 1))) (hf : Free3 A)
    (hn : 2 ≤ N) (c : ZMod (2 * N + 1)) (S : Finset ℕ) {w L α : ℝ}
    (hl : 0 ≤ L) (hj : (j : ℝ) ≤ 200 * L) (hs : (S.card : ℝ) ≤ 10 ^ 26 * (1 + L) ^ 7)
    (hw : exp (-(j : ℝ) * 1000 * (1 + L)) ≤ w) (hw1 : w ≤ 1)
    (hep : ε = exp (-L) / 10 ^ 6) (hr : Reg (2 * N + 1) S w ε)
    (ha : exp (-L) ≤ α) (ha' : α ≤ den A (ball (2 * N + 1) S w) c)
    (hbig : 10 ^ 40 * (1 + L) ^ 9 < log N) :
    ∃ (T : Finset ℕ) (z : ℝ) (y : ZMod (2*N+1)), T.card ≤ S.card + depth L ∧
      exp (-((j:ℝ)+1)*1000*(1+L)) ≤ z ∧ z ≤ 1 ∧ Reg (2*N+1) T z ε ∧
      1.01*α ≤ den A (ball (2*N+1) T z) y := by
  let m := 2*N+1
  have : NeZero m := ⟨by unfold m; omega⟩
  have hw0 := (exp_pos _).trans_le hw
  have he : 0 < ε := by rw [hep]; positivity
  have he1 : ε ≤ 1 := by rw [hep]; linarith [exp_le_one_iff.mpr (neg_nonpos.mpr hl)]
  obtain ⟨u,hu,lu,uu,su,ru⟩ := firstRadius (M:=2*N+1) hl hep hs hw0
  obtain ⟨v,hv,lv,uv,sv,rv⟩ := firstRadius (M:=2*N+1) hl hep hs hu
  obtain ⟨q,hq,lq,uq,sq,rq⟩ := firstRadius (M:=2*N+1) hl hep hs hv
  have lo : exp (-480*(1+L))*w ≤ q := by
    calc
      _ = exp (-160*(1+L))*(exp (-160*(1+L))*(exp (-160*(1+L))*w)) := by
        rw [← mul_assoc,← mul_assoc,← exp_add,← exp_add]; ring_nf
      _ ≤ _ := le_trans (mul_le_mul_of_nonneg_left
        ((mul_le_mul_of_nonneg_left lu (exp_pos _).le).trans lv) (exp_pos _).le) lq
  have lo' := afterShrink hl hw (r:=q) (le_trans
    (mul_le_mul_of_nonneg_right (exp_le_exp.mpr (show -960*(1+L) ≤ -480*(1+L) by linarith))
      hw0.le) lo)
  by_contra hnex
  have caps (x : ZMod (2*N+1)) :
      den A (ball m S u) x ≤ 1.01*α ∧ den A (ball m S v) x ≤ 1.01*α := by
    constructor
    · exact le_of_not_gt fun h => hnex ⟨S,u,x,Nat.le_add_right _ _,
        lo'.trans (uq.trans uv),uu.trans hw1,ru,h.le⟩
    · exact le_of_not_gt fun h => hnex ⟨S,v,x,Nat.le_add_right _ _,
        lo'.trans uq,uv.trans (uu.trans hw1),rv,h.le⟩
  obtain ⟨x,hx,hx'⟩ := centreSelection A c S hw0 hu hv he (by
    rw [hep]; linarith [exp_pos (-L)]) hr (by linarith) (by linarith) ha' caps
  let F := cut A univ x
  let B := ball m S u
  let β := den F B 0
  have hb : 0.98*α ≤ β := by unfold β F B; rw [den_shift]; exact hx
  have hb' : 0.98*exp (-L) ≤ β := by linarith
  have hv' : 0.98*exp (-L) ≤ den F (ball m S v) 0 := by
    unfold F; rw [den_shift]; exact le_trans (by linarith) hx'
  have hm : 100 ≤ β*(cut F B 0).card := by
    have hh := massBudget hn hl hj hs (lo'.trans (uq.trans uv)) hb'
      (volume (2*N+1) S hu (uu.trans hw1)) hbig
    change 100 ≤ β*(den F B 0*B.card) at hh
    rwa [den_mul] at hh
  have hne : (cut F B 0).Nonempty := by
    by_contra h
    simp [not_nonempty_iff_eq_empty.mp h] at hm
    norm_num at hm
  obtain ⟨X,T,r,hX,hT,lr,ur,rr,hY,hD,hP⟩ :=
    popularExtraction F (free_cut A x hf) ⟨N,rfl⟩ S u v q ε L hu hv hq he he1 hl
      ru rv rq sv sq hb' hv' hep hm
  have ht : (T.card:ℝ) ≤ 10^26*(1+L)^7 := le_trans (by exact_mod_cast hT) hs
  obtain ⟨U,z,y,hU,lz,uz,rz,hz⟩ := handoff (cut F B 0) X T regularRadius ht hne hX
    hl hb' (den_le_one _ _ _) hep (hq.trans_le lr) (ur.trans (uv.trans (uu.trans hw1)))
    rr hY hD hP
  apply hnex
  refine ⟨U,z,y+x,hU.trans (Nat.add_le_add_right hT _),afterShrink hl hw ?_,uz,rz,?_⟩
  · refine le_trans ?_ ((mul_le_mul_of_nonneg_left (lo.trans lr) (exp_pos _).le).trans lz)
    rw [← mul_assoc,← exp_add]
    ring_nf
    exact le_rfl
  · refine le_trans ?_ (den_cut A B (ball m U z) x y)
    have hp := (exp_pos _).trans_le ha
    exact le_trans (by linarith) hz.le

end
end RothNumberEstimate

end

section

open Finset
namespace RothNumberEstimate
noncomputable section

variable {M : ℕ}

lemma window_val (a x c : ℕ) (hc : c ≤ M) :
    a*(x+M-c)%M = ((a:ZMod M)*((x:ZMod M)-c)).val := by
  rw [← ZMod.val_natCast,Nat.cast_mul,Nat.cast_sub (by omega : c ≤ x+M),
    Nat.cast_add,ZMod.natCast_self,add_zero]

lemma window_mem {N c : ℕ} (hc : c ≤ 2 * N + 1) (S : Finset ℕ) (u : ℝ)
    {x : ℕ} (hx : x ∈ Icc 1 (2 * N + 1)) :
    x ∈ window N c S u ↔ (x:ZMod (2*N+1))-c ∈ ball (2*N+1) S u := by
  simp only [window,ball,mem_filter,hx,mem_univ,true_and]
  have hx' := (mem_Icc.mp hx).2
  simp only [show x+2*N+1=x+(2*N+1) by omega,show c+2*N+1=c+(2*N+1) by omega,
    window_val _ _ c hc,window_val _ _ x hx',← mul_neg,neg_sub]

lemma window_inj (M : ℕ) [NeZero M] (c : ℕ) :
    Set.InjOn (fun i : ℕ => (i : ZMod M)-c) (↑(Icc 1 M) : Set ℕ) := by
  intro i hi j hj h
  exact residue_inj M hi hj (sub_left_inj.mp h)

theorem window_card {N c : ℕ} (hc : c ≤ 2 * N + 1) (S : Finset ℕ) (u : ℝ) :
    (window N c S u).card = (ball (2*N+1) S u).card := by
  let f := fun i : ℕ => (i : ZMod (2*N+1))-c
  have he : (Icc 1 (2*N+1)).image f = univ := by
    apply eq_univ_of_card
    rw [card_image_of_injOn (window_inj _ c),ZMod.card]
    simp [Nat.card_Icc]
  have hw : window N c S u ⊆ Icc 1 (2*N+1) := filter_subset _ _
  rw [← card_image_of_injOn (f:=f) ((window_inj _ c).mono (show
    (window N c S u : Set ℕ) ⊆ ↑(Icc 1 (2*N+1)) from hw))]
  apply congrArg Finset.card
  ext z
  constructor
  · intro hz
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hz
    exact (window_mem hc S u (hw hi)).mp hi
  · intro hz
    have hh : z ∈ (Icc 1 (2*N+1)).image f := he.symm ▸ mem_univ z
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hh
    exact mem_image.mpr ⟨i,(window_mem hc S u hi).mpr hz,rfl⟩

theorem window_cut {N c : ℕ} (hc : c ≤ 2 * N + 1) (S : Finset ℕ) (u : ℝ)
    {A : Finset ℕ} (ha : A ⊆ Icc 1 N) :
    (A ∩ window N c S u).card =
      (cut (A.image (fun i : ℕ => (i : ZMod (2*N+1)))) (ball (2*N+1) S u) c).card := by
  let f := fun i : ℕ => (i : ZMod (2*N+1))-c
  have hi : A ⊆ Icc 1 (2*N+1) := ha.trans (Icc_subset_Icc le_rfl (by omega))
  have hs : A ∩ window N c S u ⊆ Icc 1 (2*N+1) := fun _ hz => hi (mem_inter.mp hz).1
  rw [← card_image_of_injOn (f:=f) ((window_inj _ c).mono (show
    (↑(A ∩ window N c S u : Finset ℕ) : Set ℕ) ⊆ ↑(Icc 1 (2*N+1)) from hs))]
  apply congrArg Finset.card
  ext z
  constructor
  · intro hz
    obtain ⟨i,hi',rfl⟩ := mem_image.mp hz
    obtain ⟨ha',hw⟩ := mem_inter.mp hi'
    exact mem_filter.mpr ⟨(window_mem hc S u (hi ha')).mp hw,
      mem_image.mpr ⟨i,ha',by simp [f]⟩⟩
  · intro hz
    obtain ⟨hb,hz'⟩ := mem_filter.mp hz
    obtain ⟨i,ha',he⟩ := mem_image.mp hz'
    have h : f i = z := sub_eq_iff_eq_add.mpr he
    rw [← h] at hb
    exact mem_image.mpr ⟨i,mem_inter.mpr ⟨ha',(window_mem hc S u (hi ha')).mpr hb⟩,h⟩

end
end RothNumberEstimate

end

section

open Finset Real
namespace RothNumberEstimate
noncomputable section

lemma expStep : exp (1/200:ℝ) ≤ 1.01 := by
  rw [← neg_neg (1/200:ℝ),exp_neg]
  exact (inv_le_iff_one_le_mul₀ (exp_pos _)).mpr (by linarith [add_one_le_exp (-(1/200))])

lemma currentRank {S : Finset ℕ} {j : ℕ} {L : ℝ} (hl : 0 ≤ L)
    (hj : (j : ℝ) ≤ 200 * L) (hs : (S.card : ℝ) ≤ j * 10 ^ 23 * (1 + L) ^ 6) :
    (S.card:ℝ) ≤ 10^26*(1+L)^7 := by
  refine hs.trans ?_
  rw [pow_succ (1+L) 6,mul_comm ((1+L)^6),← mul_assoc]
  exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)

theorem regularGrowth (N : ℕ) (A : Finset ℕ) (hn : 2 ≤ N) (ha : A ⊆ Icc 1 N)
    (_hne : A.Nonempty) (hf : ThreeAPFree (A : Set ℕ))
    (L : ℝ) (_hL : L = log (((2 * N + 1 : ℕ) : ℝ) / A.card))
    (j : ℕ) (t : ℝ) (htj : t + j / (200 : ℝ) ≤ L)
    (state : regularState N A L j t) :
    log N ≤ 10^40*(1+L)^9 ∨
      ∃ u : ℝ, u + 1/200 ≤ t ∧ regularState N A L (j+1) u := by
  rcases le_or_gt (log N) (10^40*(1+L)^9) with h|h
  · exact .inl h
  right
  obtain ⟨ht,c,S,w,hc,hs,hw,hw1,hwne,hd,hreg⟩ := state
  have hj : (j:ℝ) ≤ 200*L := by linarith
  have hl : 0 ≤ L := by linarith [Nat.cast_nonneg (α:=ℝ) j]
  have htl : t ≤ L := by linarith [Nat.cast_nonneg (α:=ℝ) j]
  let F := A.image (fun i : ℕ => (i : ZMod (2*N+1)))
  let ε := exp (-L)/10^6
  have hr : Reg (2*N+1) S w ε := by
    change ((window N c S ((1+thin S ε)*w)).card:ℝ) ≤
      (1+ε)*(window N c S ((1-thin S ε)*w)).card at hreg
    rw [window_card hc,window_card hc] at hreg
    exact hreg
  have hpos := card_pos.mpr hwne
  rw [window_card hc] at hpos
  have hden : exp (-t) ≤ den F (ball (2*N+1) S w) c := by
    rw [window_card hc,window_cut hc S w ha] at hd
    unfold den
    rw [le_div_iff₀ (by positivity),exp_neg,inv_mul_le_iff₀ (exp_pos _)]
    exact hd
  obtain ⟨T,z,y,hy,lo,hi,rz,inc⟩ := localGain F (embed ha hf) hn c S hl hj
    (currentRank hl hj hs) hw hw1 rfl hr (exp_le_exp.mpr (neg_le_neg htl)) hden h
  have hgain : exp (-(t-1/200)) ≤ den F (ball (2*N+1) T z) y := by
    rw [show -(t-1/200) = 1/200 + -t by ring,exp_add]
    exact (mul_le_mul_of_nonneg_right expStep (exp_pos _).le).trans inc
  have hu : 0 ≤ t-1/200 :=
    neg_nonpos.mp (exp_le_one_iff.mp (hgain.trans (den_le_one _ _ _)))
  have hy' := (ZMod.val_lt y).le
  have hpos' := card_pos.mpr (show (ball (2*N+1) T z).Nonempty from
    ⟨0,ball_zero T ((exp_pos _).le.trans lo)⟩)
  refine ⟨t-1/200,by linarith,hu,y.val,T,z,hy',?_,?_,hi,?_,?_,?_⟩
  · have hh : (T.card:ℝ) ≤ (S.card:ℝ) + depth L := by exact_mod_cast hy
    push_cast
    linarith [(depthBudget hl).2.1]
  · push_cast
    exact lo
  · rw [← card_pos,window_card hy']
    exact hpos'
  · rw [window_card hy',window_cut hy' T z ha,ZMod.natCast_zmod_val]
    unfold den at hgain
    rw [le_div_iff₀ (by positivity),exp_neg,inv_mul_le_iff₀ (exp_pos _)] at hgain
    exact hgain
  · change ((window N y.val T ((1+thin T ε)*z)).card:ℝ) ≤
      (1+ε)*(window N y.val T ((1-thin T ε)*z)).card
    rw [window_card hy',window_card hy']
    exact rz

end
end RothNumberEstimate

end

end MathlibExt.Combinatorics

@[expose] public section

namespace MathlibExt.Combinatorics.RothNumberLogPowerErdosProblem140Wanted

/-- **Roth numbers below every power of the logarithm (Erdős Problem 140).** The statement that
for every real $C > 0$ there is a real constant $K$ such that $r_3(N) \le K N / (\log N)^C$ for
every natural number $N \ge 2$, where $r_3(N)$ is the largest size of a subset of
$\{0, 1, \dots, N - 1\}$ containing no non-trivial three-term arithmetic progression. -/
def rothNumberLogPowerDecay : Prop :=
  ∀ C : ℝ, 0 < C → ∃ K : ℝ, ∀ N : ℕ, 2 ≤ N → (rothNumberNat N : ℝ) ≤ K * N / Real.log N ^ C

/--
**Kelley–Meka: Roth numbers are below every power of the logarithm.** For every real $C > 0$
there is a real constant $K$ such that $r_3(N) \le K N / (\log N)^C$ for every natural number
$N \ge 2$, where $r_3(N)$ is the largest size of a subset of $\{0, 1, \dots, N - 1\}$ containing no
non-trivial three-term arithmetic progression.

This follows from the theorem of Kelley and Meka that for some $\beta > 0$ every subset of
$\{1, \dots, N\}$ of size at least $2^{-O((\log N)^\beta)} N$ contains a non-trivial three-term
progression, which gives $r_3(N) \le N \exp(-c (\log N)^\beta)$ for some $c > 0$.

Source: T. F. Bloom, Erdős Problems, Problem #140, https://www.erdosproblems.com/140 (status PROVED
(LEAN)); resolution: Z. Kelley and R. Meka, Strong bounds for 3-progressions, FOCS 2023,
arXiv:2302.05537, abstract: every A ⊆ {1, …, N} with |A| ≥ 2^{-O((log N)^β)} N contains a
non-trivial 3-term progression; erdosproblems.com/140, https://arxiv.org/abs/2302.05537.
-/
public theorem rothNumberLogPowerDecay_holds : rothNumberLogPowerDecay := by
  intro C hC
  let m := ⌈9 * C⌉₊
  refine ⟨(10 ^ 40 : ℝ) ^ C * m.factorial * Real.exp 1 * 3, ?_⟩
  intro N hN
  have hN₁ : (1 : ℝ) < N := by exact_mod_cast (by omega : 1 < N)
  have hlog := Real.log_pos hN₁
  by_cases hr : rothNumberNat N = 0
  · rw [hr, Nat.cast_zero]
    positivity
  obtain ⟨A, hA, hcard, hfree⟩ := addRothNumber_spec (Finset.Icc 1 N)
  rw [addRothNumber_Icc_one] at hcard
  have hAne : A.Nonempty := Finset.card_pos.mp (by omega)
  have hbound := RothNumberEstimate.regularCriterion RothNumberEstimate.regularGrowth
    N A hN hA hAne hfree
  rw [hcard] at hbound
  have hrpos : (0 : ℝ) < rothNumberNat N := by exact_mod_cast (Nat.pos_of_ne_zero hr)
  let M : ℝ := ((2 * N + 1 : ℕ) : ℝ)
  have hM : 0 < M := by dsimp [M]; positivity
  have hM₃ : M ≤ 3 * N := by dsimp [M]; push_cast; linarith
  have hrM : (rothNumberNat N : ℝ) ≤ M := by
    have hb : (rothNumberNat N : ℝ) ≤ N := by exact_mod_cast rothNumberNat_le N
    dsimp [M]
    push_cast
    linarith
  let u := 1 + Real.log (M / rothNumberNat N)
  have hu : 1 ≤ u := le_add_of_nonneg_right (Real.log_nonneg ((one_le_div hrpos).mpr hrM))
  have hu₀ : 0 ≤ u := by linarith
  have hpower : Real.log N ^ C ≤ (10 ^ 40 : ℝ) ^ C * u ^ m := calc
    Real.log N ^ C ≤ ((10 ^ 40 : ℝ) * u ^ (9 : ℕ)) ^ C :=
      Real.rpow_le_rpow hlog.le hbound hC.le
    _ = (10 ^ 40 : ℝ) ^ C * u ^ (9 * C) := by
      rw [Real.mul_rpow (by positivity) (pow_nonneg hu₀ _)]
      simp only [← Real.rpow_natCast_mul hu₀ 9 C, Nat.cast_ofNat]
    _ ≤ (10 ^ 40 : ℝ) ^ C * u ^ m := by
      rw [← Real.rpow_natCast u m]
      exact mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le hu (Nat.le_ceil (9 * C))) (by positivity)
  have hm : u ^ m ≤ m.factorial * Real.exp u := by
    rw [mul_comm]
    exact (div_le_iff₀ (by positivity : (0 : ℝ) < m.factorial)).mp
      (Real.pow_div_factorial_le_exp u hu₀ m)
  have hexp : Real.exp u = Real.exp 1 * (M / rothNumberNat N) := by
    rw [show u = 1 + Real.log (M / rothNumberNat N) from rfl,
      Real.exp_add, Real.exp_log (div_pos hM hrpos)]
  apply (le_div_iff₀ (Real.rpow_pos_of_pos hlog _)).mpr
  calc
    (rothNumberNat N : ℝ) * Real.log N ^ C ≤
        rothNumberNat N * ((10 ^ 40 : ℝ) ^ C * u ^ m) :=
      mul_le_mul_of_nonneg_left hpower hrpos.le
    _ ≤ rothNumberNat N * ((10 ^ 40 : ℝ) ^ C * (m.factorial * Real.exp u)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hm (by positivity)) hrpos.le
    _ = (10 ^ 40 : ℝ) ^ C * m.factorial * Real.exp 1 * M := by
      rw [hexp]
      field_simp
    _ ≤ (10 ^ 40 : ℝ) ^ C * m.factorial * Real.exp 1 * 3 * N := by
      rw [mul_assoc _ 3]
      exact mul_le_mul_of_nonneg_left hM₃ (by positivity)

end MathlibExt.Combinatorics.RothNumberLogPowerErdosProblem140Wanted
