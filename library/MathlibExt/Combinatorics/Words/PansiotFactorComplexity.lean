/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Asymptotics.Theta
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Data.Nat.Log
import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.List.OfFn
public import Mathlib.Logic.Function.Iterate
import Mathlib.Tactic
public import MathlibExt.Combinatorics.InfiniteWord.WordFactorComplexity
public import MathlibExt.Dynamics.EventuallyPeriodicSequence

/-!
# Counting factors of substitution fixed points

At a level where every substituted letter has length at least `n`, two consecutive
letter images suffice to cover any length-`n` factor. A bounded ratio of tile lengths
at each sufficiently high level gives the linear bound in the quasi-uniform case.
For diverging growth, windows spanning gaps of slow letters distinguish both their offset
and their scale. Polynomial and exponential growth ratios give logarithmically and linearly
many usable levels, respectively, in the substitution depth. Bounded letters instead yield
quadratic complexity or a coding by an everywhere growing substitution.
-/

public section

namespace MetaMathlibExt

open Filter Asymptotics

private abbrev tile {A : Type} (σ : A → List A) (k : ℕ) (x : A) : List A :=
  (fun u : List A => u.flatMap σ)^[k] [x]

private lemma tile_succ {A : Type} (σ : A → List A) (k : ℕ) (x : A) :
    tile σ (k + 1) x = (tile σ k x).flatMap σ :=
  Function.iterate_succ_apply' _ _ _

private lemma tile_flatMap {A : Type} (σ : A → List A) (k : ℕ) (u : List A) :
    (fun s : List A => s.flatMap σ)^[k] u = u.flatMap (tile σ k) := by
  induction k with
  | zero =>
    change u = u.flatMap (fun x => [x])
    simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, List.flatMap_assoc]
    exact congrArg (fun f => u.flatMap f) (funext fun x => (tile_succ σ k x).symm)

private lemma tile_add {A : Type} (σ : A → List A) (k m : ℕ) (a : A) :
    tile σ (k + m) a = (tile σ m a).flatMap (tile σ k) := by
  unfold tile
  rw [Function.iterate_add_apply, tile_flatMap]

private lemma tile_locate {A : Type} (a : A) (T : A → List A) {n : ℕ} (hn : 0 < n)
    (hT : ∀ x, n ≤ (T x).length) (u : List A) (i : ℕ) (h : i + n ≤ (u.flatMap T).length) :
    ∃ x y d, d < (T x).length ∧ ∀ j < n, (u.flatMap T)[i + j]? = (T x ++ T y)[d + j]? := by
  induction u generalizing i with
  | nil => simp at h; omega
  | cons x u ih =>
    simp only [List.flatMap_cons, List.length_append] at h ⊢
    by_cases hi : i < (T x).length
    · cases u with
      | nil =>
        refine ⟨x, a, i, hi, fun j hj => ?_⟩
        simp only [List.flatMap_nil, List.append_nil, List.length_nil, Nat.add_zero] at h ⊢
        rw [List.getElem?_append_left (by omega : i + j < (T x).length)]
      | cons y u =>
        refine ⟨x, y, i, hi, fun j hj => ?_⟩
        have hy := hT y
        rw [List.flatMap_cons, ← List.append_assoc, List.getElem?_append_left]
        simp only [List.length_append]
        omega
    · obtain ⟨b, c, d, hd, hh⟩ := ih (i - (T x).length) (by omega)
      refine ⟨b, c, d, hd, fun j hj => ?_⟩
      rw [List.getElem?_append_right (by omega : (T x).length ≤ i + j),
        show i + j - (T x).length = i - (T x).length + j by omega]
      exact hh j hj

private lemma two_tile_bound {A : Type} [Fintype A] (σ : A → List A) (a : A) (w : ℕ → A)
    (hpref : ∀ k, tile σ k a = List.ofFn (fun j : Fin (tile σ k a).length => w j))
    (hlim : Tendsto (fun k => (tile σ k a).length) atTop atTop) {k n H : ℕ} (hn : 0 < n)
    (hlo : ∀ x, n ≤ (tile σ k x).length) (hhi : ∀ x, (tile σ k x).length ≤ H) :
    wordFactorComplexity w n ≤ Fintype.card A * (Fintype.card A * H) := by
  classical
  let decode (p : A × A × Fin H) : Fin n → A := fun j =>
    ((tile σ k p.1 ++ tile σ k p.2.1)[p.2.2.val + j.val]?).getD a
  have cover : InfiniteWord.factorSet w n ⊆ Set.range decode := by
    rintro f ⟨i, rfl⟩
    obtain ⟨M, hM⟩ := eventually_atTop.1 ((tendsto_atTop.1 hlim) (i + n))
    have hlen := hM (k + M) (by omega)
    have hlen' := hlen
    rw [tile_add] at hlen'
    obtain ⟨x, y, d, hd, hj⟩ := tile_locate a (tile σ k) hn hlo (tile σ M a) i hlen'
    refine ⟨⟨x, y, d, hd.trans_le (hhi x)⟩, funext fun j => ?_⟩
    have e := hj j.val j.isLt
    rw [← tile_add] at e
    have hidx : i + j.val < (tile σ (k + M) a).length := by omega
    have ep := congrArg (fun u : List A => u[i + j.val]?) (hpref (k + M))
    have ep' : (tile σ (k + M) a)[i + j.val]? = some (w (i + j.val)) := by
      simpa [List.getElem?_ofFn, hidx] using ep
    change ((tile σ k x ++ tile σ k y)[d + j.val]?).getD a = w (i + j.val)
    rw [← e, ep']
    rfl
  calc
    wordFactorComplexity w n ≤ (Set.range decode).ncard := Set.ncard_le_ncard cover
    _ ≤ (Set.univ : Set (A × A × Fin H)).ncard := by
      rw [← Set.image_univ]
      exact Set.ncard_image_le
    _ = Fintype.card A * (Fintype.card A * H) := by simp [Nat.card_eq_fintype_card]

private lemma length_flatMap_ge {A : Type} {σ : A → List A} (hσ : ∀ x, σ x ≠ []) (u : List A) :
    u.length ≤ (u.flatMap σ).length := by
  induction u with
  | nil => exact le_rfl
  | cons x u ih =>
    have hx := List.length_pos_iff.mpr (hσ x)
    simp only [List.flatMap_cons, List.length_append, List.length_cons]
    omega

private lemma length_flatMap_le {A : Type} {σ : A → List A} {D : ℕ}
    (hσ : ∀ x, (σ x).length ≤ D) (u : List A) : (u.flatMap σ).length ≤ D * u.length := by
  induction u with
  | nil => simp
  | cons x u ih =>
    simpa only [List.flatMap_cons, List.length_append, List.length_cons, Nat.mul_succ, add_comm D]
      using Nat.add_le_add (hσ x) ih

private lemma quasi_linear {A : Type} [Finite A] (σ : A → List A) (a : A) (w : ℕ → A)
    (hσ : ∀ x, σ x ≠ [])
    (hpref : ∀ k, tile σ k a = List.ofFn (fun j : Fin (tile σ k a).length => w j))
    (hlim : Tendsto (fun k => (tile σ k a).length) atTop atTop)
    (hg : ∀ x, ¬ ∃ C, ∀ k, (tile σ k x).length ≤ C) {g : ℕ → ℝ}
    (hq : ∀ x, (fun k => ((tile σ k x).length : ℝ)) =Θ[atTop] g) :
    (fun n => (wordFactorComplexity w n : ℝ)) =O[atTop] (fun n => (n : ℝ)) := by
  classical
  let _ := Fintype.ofFinite A
  let L (k : ℕ) (x : A) := (tile σ k x).length
  have mono (x : A) : Monotone fun k => L k x := by
    apply monotone_nat_of_le_succ
    intro k
    change _ ≤ (tile σ (k + 1) x).length
    rw [tile_succ]
    exact length_flatMap_ge hσ _
  have grows (n : ℕ) : ∃ k, ∀ x, n ≤ L k x := by
    have hx (x : A) : ∃ k, n ≤ L k x := by
      by_contra! h
      exact hg x ⟨n, fun k => (h k).le⟩
    choose k hk using hx
    exact ⟨Finset.univ.sup k, fun x => (hk x).trans (mono x (Finset.le_sup (Finset.mem_univ x)))⟩
  have ratios (x y : A) : ∃ c : ℕ, ∀ᶠ k in atTop, L k x ≤ c * L k y := by
    obtain ⟨r, _, hr⟩ := ((hq x).isBigO.trans (hq y).symm.isBigO).exists_pos
    obtain ⟨c, hc⟩ := exists_nat_ge r
    refine ⟨c, ?_⟩
    filter_upwards [hr.bound] with k hk
    simp only [Real.norm_eq_abs, Nat.abs_cast] at hk
    change ((L k x : ℕ) : ℝ) ≤ r * (L k y : ℝ) at hk
    exact_mod_cast hk.trans (mul_le_mul_of_nonneg_right hc (Nat.cast_nonneg _))
  choose c hc using ratios
  let C := Finset.univ.sup fun p : A × A => c p.1 p.2
  have every : ∀ᶠ k in atTop, ∀ x y : A, L k x ≤ C * L k y := by
    apply Filter.eventually_all.mpr
    intro x
    apply Filter.eventually_all.mpr
    intro y
    filter_upwards [hc x y] with k hk
    have hc' : c x y ≤ C := Finset.le_sup (f := fun p : A × A => c p.1 p.2)
      (Finset.mem_univ (x, y))
    exact hk.trans (Nat.mul_le_mul_right _ hc')
  obtain ⟨N, hN⟩ := eventually_atTop.1 every
  let D := Finset.univ.sup fun x : A => (σ x).length
  have hD (x : A) : (σ x).length ≤ D :=
    Finset.le_sup (f := fun z : A => (σ z).length) (Finset.mem_univ x)
  let q := Fintype.card A
  refine Asymptotics.IsBigO.of_bound ((q * (q * (D * C)) : ℕ) : ℝ) ?_
  filter_upwards [eventually_ge_atTop (L N a + 1)] with n hn
  let k := Nat.find (grows n)
  have hk : ∀ x, n ≤ L k x := Nat.find_spec (grows n)
  have hNk : N < k := by
    by_contra! h
    have hb : n ≤ L N a := (hk a).trans (mono a h)
    omega
  have hprev : ¬ ∀ x, n ≤ L (k - 1) x := Nat.find_min (grows n) (show k - 1 < k by omega)
  push Not at hprev
  obtain ⟨y, hy⟩ := hprev
  have upper (x : A) : L k x ≤ D * (C * n) := by
    have hratio := hN (k - 1) (by omega) x y
    have hs : L k x ≤ D * L (k - 1) x := by
      change (tile σ k x).length ≤ _
      conv_lhs => rw [show k = k - 1 + 1 by omega, tile_succ]
      exact length_flatMap_le hD _
    exact hs.trans (Nat.mul_le_mul_left _ (hratio.trans (Nat.mul_le_mul_left _ hy.le)))
  have hb := two_tile_bound σ a w hpref hlim (by omega : 0 < n) hk upper
  simp only [Real.norm_eq_abs, Nat.abs_cast]
  exact_mod_cast (show wordFactorComplexity w n ≤ q * (q * (D * C)) * n by
    simpa only [q, Nat.mul_assoc] using hb)

private def window {A : Type} (a : A) (n : ℕ) (u : List A) (i : ℕ) : Fin n → A :=
  fun j => u[i + j.val]?.getD a

private def internalWindows {A : Type} (a : A) (n : ℕ) (T : A → List A) : Set (Fin n → A) :=
  {v | ∃ x i, i + n ≤ (T x).length ∧ v = window a n (T x) i}

private lemma split_at_cut {A : Type} (a : A) (T : A → List A) {n : ℕ} (hn : 0 < n)
    (u : List A) (i : ℕ) (hi : i + n ≤ (u.flatMap T).length) :
    window a n (u.flatMap T) i ∈ internalWindows a n T ∨
      ∃ t ≤ u.length, ∃ j < n, i + j = ((u.take t).flatMap T).length := by
  induction u generalizing i with
  | nil => simp at hi; omega
  | cons x u ih =>
    simp only [List.flatMap_cons, List.length_append] at hi ⊢
    by_cases h : i + n ≤ (T x).length
    · left
      refine ⟨x, i, h, funext fun j => ?_⟩
      simp only [window, List.getElem?_append_left (by omega : i + j.val < (T x).length)]
    by_cases h' : i ≤ (T x).length
    · right
      exact ⟨1, by simp, (T x).length - i, by omega, by simp; omega⟩
    rcases ih (i - (T x).length) (by omega) with hh | ⟨t, ht, j, hj, he⟩
    · left
      have eqw : window a n (T x ++ u.flatMap T) i =
          window a n (u.flatMap T) (i - (T x).length) := by
        funext j
        simp only [window, List.getElem?_append_right (by omega : (T x).length ≤ i + j.val),
          show i + j.val - (T x).length = i - (T x).length + j.val by omega]
      rwa [eqw]
    · right
      refine ⟨t + 1, by simpa using ht, j, hj, ?_⟩
      change i + j = (T x ++ (u.take t).flatMap T).length
      rw [List.length_append]
      omega

private lemma range_card_bound {X Y : Type} [Fintype X] [Finite Y] (f : X → Y) :
    (Set.range f).ncard ≤ Fintype.card X := by
  rw [← Set.image_univ]
  simpa [Nat.card_eq_fintype_card] using (Set.ncard_image_le (f := f) (s := Set.univ))

private lemma step_window_count {A : Type} [Fintype A] (a : A) (σ T : A → List A) {D n : ℕ}
    (hn : 0 < n) (hD : ∀ x, (σ x).length ≤ D) :
    (internalWindows a n (fun x => (σ x).flatMap T)).ncard ≤
      (internalWindows a n T).ncard + Fintype.card A * ((D + 1) * n) := by
  classical
  let decode (p : A × Fin (D + 1) × Fin n) := window a n ((σ p.1).flatMap T)
    ((((σ p.1).take p.2.1.val).flatMap T).length - p.2.2.val)
  have cover : internalWindows a n (fun x => (σ x).flatMap T) ⊆
      internalWindows a n T ∪ Set.range decode := by
    rintro _ ⟨x, i, hi, rfl⟩
    rcases split_at_cut a T hn (σ x) i hi with h | ⟨t, ht, j, hj, he⟩
    · exact Or.inl h
    · refine Or.inr ⟨⟨x, ⟨t, by have := hD x; omega⟩, j, hj⟩, ?_⟩
      change window _ _ _ (_ - j) = _
      rw [← he, Nat.add_sub_cancel]
  calc
    _ ≤ _ := Set.ncard_le_ncard cover
    _ ≤ _ := Set.ncard_union_le _ _
    _ ≤ _ := Nat.add_le_add_left (by simpa using range_card_bound decode) _

private lemma iterated_window_count {A : Type} [Fintype A] (a : A) (σ : A → List A) {D n : ℕ}
    (hn : 0 < n) (hD : ∀ x, (σ x).length ≤ D) (k r : ℕ) :
    (internalWindows a n (tile σ (k + r))).ncard ≤ (internalWindows a n (tile σ k)).ncard +
      r * (Fintype.card A * ((D + 1) * n)) := by
  induction r with
  | zero => simp
  | succ r ih =>
    have hs (x : A) : tile σ (k + (r + 1)) x = (σ x).flatMap (tile σ (k + r)) := by
      rw [← Nat.add_assoc, tile_add σ (k + r) 1]
      simp [tile]
    have h := step_window_count a σ (tile σ (k + r)) hn hD
    rw [show tile σ (k + (r + 1)) = _ from funext hs, Nat.succ_mul r]
    exact h.trans (by rw [← Nat.add_assoc]; exact Nat.add_le_add_right ih _)

private lemma internal_window_count {A : Type} [Fintype A] (a : A) (T : A → List A) {n H : ℕ}
    (hn : 0 < n) (hH : ∀ x, (T x).length ≤ H) :
    (internalWindows a n T).ncard ≤ Fintype.card A * H := by
  let decode (p : A × Fin H) := window a n (T p.1) p.2.val
  have h : internalWindows a n T ⊆ Set.range decode := by
    rintro _ ⟨x, i, hi, rfl⟩
    exact ⟨⟨x, i, by have := hH x; omega⟩, rfl⟩
  exact (Set.ncard_le_ncard h).trans (by simpa using range_card_bound decode)

private lemma top_window_count {A : Type} [Fintype A] (σ : A → List A) (a : A) (w : ℕ → A)
    (hpref : ∀ k, tile σ k a = List.ofFn (fun j : Fin (tile σ k a).length => w j))
    (hlim : Tendsto (fun k => (tile σ k a).length) atTop atTop) {k n : ℕ} (hn : 0 < n)
    (hlo : ∀ x, n ≤ (tile σ k x).length) :
    wordFactorComplexity w n ≤ (internalWindows a n (tile σ k)).ncard +
      Fintype.card A * (Fintype.card A * n) := by
  let T := tile σ k
  let decode (p : A × A × Fin n) := window a n (T p.1 ++ T p.2.1) ((T p.1).length - p.2.2.val)
  have cover : InfiniteWord.factorSet w n ⊆ internalWindows a n T ∪ Set.range decode := by
    rintro _ ⟨i, rfl⟩
    obtain ⟨M, hM⟩ := eventually_atTop.1 ((tendsto_atTop.1 hlim) (i + n))
    have hlen := hM (k + M) (by omega)
    have hlen' := hlen
    rw [tile_add] at hlen'
    obtain ⟨x, y, d, hd, hj⟩ := tile_locate a T hn hlo (tile σ M a) i hlen'
    have eqw : InfiniteWord.factor w n i = window a n (T x ++ T y) d := by
      funext j
      have e := hj j.val j.isLt
      change ((tile σ M a).flatMap (tile σ k))[i + j.val]? = _ at e
      rw [← tile_add] at e
      have ep := congrArg (fun u : List A => u[i + j.val]?) (hpref (k + M))
      have ep' : (tile σ (k + M) a)[i + j.val]? = some (w (i + j.val)) := by
        simpa [List.getElem?_ofFn, show i + j.val < (tile σ (k + M) a).length by omega] using ep
      simp only [window, InfiniteWord.factor_apply, ← e, ep', Option.getD_some]
    rw [eqw]
    by_cases hi : d + n ≤ (T x).length
    · left
      exact ⟨x, d, hi, funext fun j => by
        simp only [window, List.getElem?_append_left (by omega : d + j.val < (T x).length)]⟩
    · right
      refine ⟨⟨x, y, (T x).length - d, by omega⟩, ?_⟩
      change window _ _ _ ((T x).length - ((T x).length - d)) = _
      rw [show (T x).length - ((T x).length - d) = d by omega]
  calc
    wordFactorComplexity w n ≤ _ := Set.ncard_le_ncard cover
    _ ≤ _ := Set.ncard_union_le _ _
    _ ≤ _ := Nat.add_le_add_left (by simpa using range_card_bound decode) _

private lemma count_between_levels {A : Type} [Fintype A] (σ : A → List A) (a : A) (w : ℕ → A)
    (hpref : ∀ k, tile σ k a = List.ofFn (fun j : Fin (tile σ k a).length => w j))
    (hlim : Tendsto (fun k => (tile σ k a).length) atTop atTop) {k r n H D : ℕ} (hn : 0 < n)
    (hD : ∀ x, (σ x).length ≤ D) (hH : ∀ x, (tile σ k x).length ≤ H)
    (hlo : ∀ x, n ≤ (tile σ (k + r) x).length) :
    wordFactorComplexity w n ≤ Fintype.card A * H + r * (Fintype.card A * ((D + 1) * n)) +
      Fintype.card A * (Fintype.card A * n) := by
  have h₁ := top_window_count σ a w hpref hlim hn hlo
  have h₂ := iterated_window_count a σ hn hD k r
  have h₃ := internal_window_count a (tile σ k) hn hH
  omega

private lemma doubling_power {A : Type} [Finite A] (σ : A → List A)
    (hσ : ∀ x, σ x ≠ []) (hg : ∀ x, ¬ ∃ C, ∀ k, (tile σ k x).length ≤ C) :
    ∃ q : ℕ, ∀ x, 2 ≤ (tile σ q x).length := by
  classical
  let _ := Fintype.ofFinite A
  have hx (x : A) : ∃ k, 2 ≤ (tile σ k x).length := by
    by_contra! h
    exact hg x ⟨2, fun k => (h k).le⟩
  choose m hm using hx
  refine ⟨Finset.univ.sup m, fun x => (hm x).trans ?_⟩
  have hmono : Monotone fun k => (tile σ k x).length := by
    apply monotone_nat_of_le_succ
    intro k
    rw [tile_succ]
    exact length_flatMap_ge hσ _
  exact hmono (Finset.le_sup (Finset.mem_univ x))

private lemma length_flatMap_lower {A : Type} (T : A → List A) {d : ℕ}
    (hd : ∀ x, d ≤ (T x).length) (u : List A) : d * u.length ≤ (u.flatMap T).length := by
  induction u with
  | nil => simp
  | cons x u ih =>
    simpa only [List.flatMap_cons, List.length_append, List.length_cons, Nat.mul_succ, add_comm d]
      using Nat.add_le_add (hd x) ih

private lemma expand_power {A : Type} (σ : A → List A) {q : ℕ} (hq : ∀ x, 2 ≤ (tile σ q x).length)
    (r k : ℕ) (x : A) : 2 ^ r * (tile σ k x).length ≤ (tile σ (q * r + k) x).length := by
  induction r with
  | zero => simp
  | succ r ih =>
    have hh := length_flatMap_lower _ hq (tile σ (q * r + k) x)
    rw [show q * (r + 1) + k = q + (q * r + k) by ring, tile_add σ q]
    rw [pow_succ', Nat.mul_assoc]
    exact (Nat.mul_le_mul_left 2 ih).trans hh

private lemma dyadic_upper {A : Type} [Finite A] (σ : A → List A) (a : A) (w : ℕ → A)
    (hσ : ∀ x, σ x ≠ [])
    (hpref : ∀ k, tile σ k a = List.ofFn (fun j : Fin (tile σ k a).length => w j))
    (hlim : Tendsto (fun k => (tile σ k a).length) atTop atTop)
    (hg : ∀ x, ¬ ∃ C, ∀ k, (tile σ k x).length ≤ C) :
    ∃ C : ℕ, ∀ n, 0 < n → wordFactorComplexity w n ≤ C * (n * (Nat.log 2 n + 1)) := by
  classical
  let _ := Fintype.ofFinite A
  obtain ⟨q, hq⟩ := doubling_power σ hσ hg
  let D := Finset.univ.sup fun x : A => (σ x).length
  have hD (x : A) : (σ x).length ≤ D :=
    Finset.le_sup (f := fun x : A => (σ x).length) (Finset.mem_univ x)
  let t := Fintype.card A
  refine ⟨t + q * t * (D + 1) + t * t, fun n hn => ?_⟩
  let j := Nat.log 2 n + 1
  have hj : n ≤ 2 ^ j := (Nat.lt_pow_succ_log_self (by decide : 1 < 2) n).le
  have hlo (x : A) : n ≤ (tile σ (0 + q * j) x).length := by
    have h := expand_power σ hq j 0 x
    have hz : (tile σ 0 x).length = 1 := rfl
    rw [Nat.zero_add]
    exact hj.trans (by simpa only [hz, Nat.mul_one, Nat.add_zero] using h)
  have h := count_between_levels σ a w hpref hlim hn hD
    (fun x => show (tile σ 0 x).length ≤ 1 from le_rfl) hlo
  change wordFactorComplexity w n ≤ t * 1 + q * j * (t * ((D + 1) * n)) + t * (t * n) at h
  have hj' : 1 ≤ j := Nat.succ_pos _
  have hn' : 1 ≤ n * j := Nat.mul_pos hn hj'
  calc
    _ ≤ _ := h
    _ ≤ t * (n * j) + q * j * (t * ((D + 1) * n)) + t * (t * (n * j)) := by
      exact Nat.add_le_add (Nat.add_le_add_right (Nat.mul_le_mul_left t hn') _)
        (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_right n hj')))
    _ = _ := by change _ = (t + q * t * (D + 1) + t * t) * (n * j); ring

private lemma nlogn_upper {A : Type} [Finite A] (σ : A → List A) (a : A) (w : ℕ → A)
    (hσ : ∀ x, σ x ≠ [])
    (hpref : ∀ k, tile σ k a = List.ofFn (fun j : Fin (tile σ k a).length => w j))
    (hlim : Tendsto (fun k => (tile σ k a).length) atTop atTop)
    (hg : ∀ x, ¬ ∃ C, ∀ k, (tile σ k x).length ≤ C) :
    (fun n => (wordFactorComplexity w n : ℝ)) =O[atTop] (fun n => (n : ℝ) * Real.log n) := by
  obtain ⟨C, hC⟩ := dyadic_upper σ a w hσ hpref hlim hg
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine IsBigO.of_bound (2 * C / Real.log 2) ?_
  filter_upwards [eventually_ge_atTop (2 : ℕ)] with n hn
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hl := Real.log_le_log (by norm_num : (0 : ℝ) < 2) hn'
  have hp : (2 : ℝ) ^ Nat.log 2 n ≤ n := by
    exact_mod_cast Nat.pow_log_le_self 2 (by omega : n ≠ 0)
  have ht := Real.log_le_log (by positivity) hp
  rw [Real.log_pow] at ht
  have hb : (wordFactorComplexity w n : ℝ) ≤ C * ((n : ℝ) * ((Nat.log 2 n : ℝ) + 1)) := by
    exact_mod_cast hC n (by omega)
  have hlog : ((Nat.log 2 n : ℝ) + 1) * Real.log 2 ≤ 2 * Real.log n := by linarith
  have hp' := mul_le_mul_of_nonneg_left hlog (show 0 ≤ (C : ℝ) * n by positivity)
  simp only [Real.norm_eq_abs, Nat.abs_cast, abs_mul, abs_of_nonneg (h2.le.trans hl)]
  calc
    _ ≤ _ := hb
    _ ≤ _ := by
      rw [div_mul_eq_mul_div]
      apply (le_div_iff₀ h2).2
      linarith only [hp']

private lemma polynomial_ratios {A : Type} [Finite A] (σ : A → List A) {β : ℝ}
    (hβ : 1 < β) (α : A → ℕ)
    (hg : ∀ x, (fun k => ((tile σ k x).length : ℝ)) =Θ[atTop]
      (fun k => (k : ℝ) ^ α x * β ^ k)) :
    ∃ C d : ℕ, ∀ᶠ k in atTop, ∀ x y,
      (tile σ k x).length ≤ C * (k + 1) ^ d * (tile σ k y).length := by
  classical
  let _ := Fintype.ofFinite A
  let d := Finset.univ.sup α
  have hd (x : A) : α x ≤ d := Finset.le_sup (Finset.mem_univ x)
  have pair (x y : A) : ∃ c : ℕ, ∀ᶠ k in atTop,
      (tile σ k x).length ≤ c * (k + 1) ^ d * (tile σ k y).length := by
    obtain ⟨u, hu, hu'⟩ := (hg x).isBigO.exists_pos
    obtain ⟨v, hv, hv'⟩ := (hg y).symm.isBigO.exists_pos
    obtain ⟨c, hc⟩ := exists_nat_ge (u * v)
    refine ⟨c, ?_⟩
    filter_upwards [hu'.bound, hv'.bound, eventually_ge_atTop (1 : ℕ)] with k hx hy hk
    have hkr : (1 : ℝ) ≤ k := by exact_mod_cast hk
    have hb := pow_nonneg (zero_lt_one.trans hβ).le k
    have hx' : ((tile σ k x).length : ℝ) ≤ u * ((k : ℝ) ^ α x * β ^ k) := by
      simpa only [Real.norm_eq_abs, Nat.abs_cast, abs_mul, abs_pow, abs_of_nonneg hb,
        abs_of_pos (zero_lt_one.trans hβ)] using hx
    have hy' : (k : ℝ) ^ α y * β ^ k ≤ v * (tile σ k y).length := by
      simpa only [Real.norm_eq_abs, Nat.abs_cast, abs_mul, abs_pow,
        abs_of_pos (zero_lt_one.trans hβ)] using hy
    have hp : β ^ k ≤ v * (tile σ k y).length :=
      (le_mul_of_one_le_left hb (one_le_pow₀ hkr)).trans hy'
    have hd' : (k : ℝ) ^ α x ≤ ((k : ℝ) + 1) ^ d :=
      (pow_le_pow_right₀ hkr (hd x)).trans (pow_le_pow_left₀ (by positivity) (by linarith) _)
    have hh : ((tile σ k x).length : ℝ) ≤ c * ((k : ℝ) + 1) ^ d * (tile σ k y).length := calc
      _ ≤ _ := hx'
      _ ≤ u * (((k : ℝ) + 1) ^ d * (v * (tile σ k y).length)) := by gcongr
      _ = (u * v) * ((k : ℝ) + 1) ^ d * (tile σ k y).length := by ring
      _ ≤ _ := by gcongr
    exact_mod_cast hh
  choose c hc using pair
  let C := Finset.univ.sup fun p : A × A => c p.1 p.2
  refine ⟨C, d, Filter.eventually_all.mpr fun x => Filter.eventually_all.mpr fun y => ?_⟩
  have hxy : c x y ≤ C := Finset.le_sup (f := fun p : A × A => c p.1 p.2)
    (Finset.mem_univ (x, y))
  filter_upwards [hc x y] with k hk
  exact hk.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hxy))

private lemma double_log_levels {A : Type} [Finite A] (σ : A → List A) (a : A) (w : ℕ → A)
    (hσ : ∀ x, σ x ≠ [])
    (hpref : ∀ k, tile σ k a = List.ofFn (fun j : Fin (tile σ k a).length => w j))
    (hlim : Tendsto (fun k => (tile σ k a).length) atTop atTop) {q C d : ℕ}
    (hq : ∀ x, 2 ≤ (tile σ q x).length)
    (hr : ∀ᶠ k in atTop, ∀ x y, (tile σ k x).length ≤ C * (k + 1) ^ d * (tile σ k y).length) :
    ∃ E : ℕ, ∀ᶠ n in atTop, wordFactorComplexity w n ≤
      E * (n * (Nat.log 2 (q * (Nat.log 2 n + 1) + 1) + 1)) := by
  classical
  let _ := Fintype.ofFinite A
  let D := Finset.univ.sup fun x : A => (σ x).length
  have hD (x : A) := Finset.le_sup (f := fun z : A => (σ z).length) (Finset.mem_univ x)
  let t := Fintype.card A
  let c := Nat.log 2 C + 1
  let b := q * (c + d) + 1
  refine ⟨t + b * (t * (D + 1)) + t * t, ?_⟩
  obtain ⟨N, hN⟩ := eventually_atTop.1 hr
  filter_upwards [eventually_ge_atTop ((tile σ N a).length + 1)] with n hn
  let M := q * (Nat.log 2 n + 1)
  let s := Nat.log 2 (M + 1) + 1
  have hs : 1 ≤ s := Nat.succ_pos _
  let B := c + d * s
  have top (x : A) : n ≤ (tile σ M x).length := by
    have h := expand_power σ hq (Nat.log 2 n + 1) 0 x
    have hz : (tile σ 0 x).length = 1 := rfl
    simp only [hz, Nat.mul_one, Nat.add_zero] at h
    exact (Nat.lt_pow_succ_log_self (by decide : 1 < 2) n).le.trans h
  have ex : ∃ j, ∀ x, n ≤ (tile σ j x).length := ⟨M, top⟩
  let k := Nat.find ex
  have hk : ∀ x, n ≤ (tile σ k x).length := Nat.find_spec ex
  have hkM : k ≤ M := Nat.find_min' ex top
  have hNk : N < k := by
    have hm : Monotone fun j => (tile σ j a).length := by
      apply monotone_nat_of_le_succ
      intro j
      rw [tile_succ]
      exact length_flatMap_ge hσ _
    by_contra! h
    exact (Nat.not_lt_of_ge ((hk a).trans (hm h))) hn
  let j := k - 1
  have hj : j + 1 = k := by dsimp [j]; omega
  have hprev : ¬ ∀ x, n ≤ (tile σ j x).length := Nat.find_min ex (show j < k by omega)
  push Not at hprev
  obtain ⟨y, hy⟩ := hprev
  have hc : C ≤ 2 ^ c := (Nat.lt_pow_succ_log_self (by decide : 1 < 2) C).le
  have hpow : j + 1 ≤ 2 ^ s := (show j + 1 ≤ M + 1 by omega).trans
    (Nat.lt_pow_succ_log_self (by decide : 1 < 2) (M + 1)).le
  have hB : C * (j + 1) ^ d ≤ 2 ^ B := by
    dsimp [B]
    rw [pow_add, Nat.mul_comm d, pow_mul]
    exact Nat.mul_le_mul hc (Nat.pow_le_pow_left hpow _)
  let low := j - q * B
  have hlow (x : A) : (tile σ low x).length ≤ n := by
    by_cases he : q * B ≤ j
    · have hh := expand_power σ hq B low x
      rw [show q * B + low = j by dsimp [low]; omega] at hh
      have hh' := (hN j (by omega) x y).trans (Nat.mul_le_mul hB hy.le)
      exact Nat.le_of_mul_le_mul_left (hh.trans hh') (by positivity : 0 < 2 ^ B)
    · have hzero : low = 0 := by dsimp [low]; omega
      rw [hzero]
      change 1 ≤ n
      omega
  have hgap : k - low ≤ b * s := calc
    _ ≤ q * B + 1 := by dsimp [low]; omega
    _ ≤ q * (c * s + d * s) + s := by
      exact Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.add_le_add_right
        (Nat.le_mul_of_pos_right c hs) _)) hs
    _ = _ := by dsimp [b]; ring
  have hup (x : A) : n ≤ (tile σ (low + (k - low)) x).length := by
    rw [show low + (k - low) = k by dsimp [low]; omega]
    exact hk x
  have hn' : 0 < n := by omega
  have hh := count_between_levels σ a w hpref hlim hn' hD hlow hup
  change wordFactorComplexity w n ≤ t * n + (k - low) * (t * ((D + 1) * n)) + t * (t * n) at hh
  have hns := Nat.le_mul_of_pos_right n hs
  calc
    _ ≤ _ := hh
    _ ≤ t * (n * s) + (b * s) * (t * ((D + 1) * n)) + t * (t * (n * s)) := by gcongr
    _ = _ := by change _ = (t + b * (t * (D + 1)) + t * t) * (n * s); ring

private lemma real_log_levels (q : ℕ) : ∃ K : ℝ, ∀ᶠ n : ℕ in atTop,
    (Nat.log 2 (q * (Nat.log 2 n + 1) + 1) : ℝ) + 1 ≤ K * Real.log (Real.log n) := by
  let l := Real.log 2
  have hl : 0 < l := Real.log_pos (by norm_num)
  have ub (v : ℕ) (hv : v ≠ 0) : (Nat.log 2 v : ℝ) ≤ Real.log v / l := by
    have hp : (2 : ℝ) ^ Nat.log 2 v ≤ v := by exact_mod_cast Nat.pow_log_le_self 2 hv
    apply (le_div_iff₀ hl).2
    simpa only [Real.log_pow] using Real.log_le_log (by positivity) hp
  let R : ℝ := q / l + q + 1
  have hR : 1 ≤ R := by
    dsimp [R]
    have hq := (Nat.cast_nonneg q : 0 ≤ (q : ℝ))
    linarith [div_nonneg hq hl.le]
  have hR' : 0 < R := zero_lt_one.trans_le hR
  have hlogR := Real.log_nonneg hR
  refine ⟨(Real.log R + 1) / l + 1, ?_⟩
  have ht : Tendsto (fun n : ℕ => Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop (1 : ℕ), tendsto_atTop.1 ht 1,
    tendsto_atTop.1 (Real.tendsto_log_atTop.comp ht) 1] with n hn hn' hn''
  change 1 ≤ Real.log (n : ℝ) at hn'
  change 1 ≤ Real.log (Real.log (n : ℝ)) at hn''
  let m := q * (Nat.log 2 n + 1) + 1
  have hm : 0 < m := Nat.succ_pos _
  have hnub := ub n (by omega)
  have hmb : (m : ℝ) ≤ R * Real.log n := by
    dsimp [m, R]
    push_cast
    have hq := mul_le_mul_of_nonneg_left hnub (Nat.cast_nonneg q : 0 ≤ (q : ℝ))
    have hv := mul_nonneg (Nat.cast_nonneg q : 0 ≤ (q : ℝ)) (sub_nonneg.mpr hn')
    simp only [div_eq_mul_inv] at hq ⊢
    linarith only [hq, hv, hn']
  have hmub := Real.log_le_log (Nat.cast_pos.mpr hm) hmb
  rw [Real.log_mul hR'.ne' (zero_lt_one.trans_le hn').ne'] at hmub
  calc
    (Nat.log 2 m : ℝ) + 1 ≤ (Real.log R + Real.log (Real.log n)) / l + 1 :=
      add_le_add ((ub m hm.ne').trans (div_le_div_of_nonneg_right hmub hl.le)) le_rfl
    _ ≤ _ := by
      have h1 := mul_nonneg hlogR (sub_nonneg.mpr hn'')
      have h2 := mul_nonneg hl.le (sub_nonneg.mpr hn'')
      field_simp [hl.ne']
      linarith only [h1, h2]

private lemma nloglog_upper {A : Type} [Finite A] (σ : A → List A) (a : A) (w : ℕ → A)
    (hσ : ∀ x, σ x ≠ [])
    (hpref : ∀ k, tile σ k a = List.ofFn (fun j : Fin (tile σ k a).length => w j))
    (hlim : Tendsto (fun k => (tile σ k a).length) atTop atTop)
    (hg : ∀ x, ¬ ∃ C, ∀ k, (tile σ k x).length ≤ C) {β : ℝ} (hβ : 1 < β) (α : A → ℕ)
    (hα : ∀ x, (fun k => ((tile σ k x).length : ℝ)) =Θ[atTop]
      (fun k => (k : ℝ) ^ α x * β ^ k)) :
    (fun n => (wordFactorComplexity w n : ℝ)) =O[atTop]
      (fun n => (n : ℝ) * Real.log (Real.log n)) := by
  classical
  let _ := Fintype.ofFinite A
  obtain ⟨q, hq⟩ := doubling_power σ hσ hg
  obtain ⟨C, d, hr⟩ := polynomial_ratios σ hβ α hα
  obtain ⟨E, hE⟩ := double_log_levels σ a w hσ hpref hlim hq hr
  obtain ⟨K, hK⟩ := real_log_levels q
  refine IsBigO.of_bound ((E : ℝ) * K) ?_
  have ht : Tendsto (fun k : ℕ => Real.log (Real.log k)) atTop atTop :=
    Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  filter_upwards [hE, hK, tendsto_atTop.1 ht 0] with n he hk hp
  have he' : (wordFactorComplexity w n : ℝ) ≤ E * ((n : ℝ) *
      ((Nat.log 2 (q * (Nat.log 2 n + 1) + 1) : ℝ) + 1)) := by exact_mod_cast he
  have h := he'.trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hk (Nat.cast_nonneg n)) (Nat.cast_nonneg E))
  rw [Real.norm_eq_abs, Nat.abs_cast, Real.norm_eq_abs]
  rw [abs_of_nonneg (mul_nonneg (Nat.cast_nonneg _) hp)]
  linarith only [h]

private lemma finite_words_of_length_bound {A : Type} [Finite A] (S : Set (List A)) :
    S.Finite ↔ ∃ M : ℕ, ∀ v ∈ S, v.length ≤ M := by
  classical
  constructor
  · intro h
    exact ⟨h.toFinset.sup List.length, fun _ hv => Finset.le_sup (h.mem_toFinset.mpr hv)⟩
  · rintro ⟨M, hM⟩
    let t (p : Σ k : Fin (M + 1), Fin k.val → A) := List.ofFn p.2
    apply (Set.finite_range t).subset
    intro v hv
    refine ⟨⟨⟨v.length, Nat.lt_succ_of_le (hM v hv)⟩, fun j => v[j.val]⟩, ?_⟩
    exact List.ofFn_getElem

private lemma component_le_flatMap {A : Type} (T : A → List A) (u : List A) {x : A} (h : x ∈ u) :
    (T x).length ≤ (u.flatMap T).length := by
  induction u with
  | nil => simp at h
  | cons y u ih =>
    rcases List.mem_cons.mp h with rfl | h
    · simp only [List.flatMap_cons, List.length_append]; omega
    · have hh := ih h
      simp only [List.flatMap_cons, List.length_append]
      omega

private lemma bounded_closed {A : Type} {σ : A → List A} {x y : A}
    (hx : ∃ C, ∀ n, (tile σ n x).length ≤ C) (hy : y ∈ σ x) :
    ∃ C, ∀ n, (tile σ n y).length ≤ C := by
  obtain ⟨C, hC⟩ := hx
  refine ⟨C, fun n => ?_⟩
  have he : tile σ (n + 1) x = (σ x).flatMap (tile σ n) := by
    rw [tile_add σ n 1]
    simp [tile]
  exact (component_le_flatMap (tile σ n) (σ x) hy).trans (he ▸ hC (n + 1))

private lemma bounded_eventually_periodic {A : Type} [Finite A] {σ : A → List A} {x : A}
    (hx : ∃ C, ∀ n, (tile σ n x).length ≤ C) :
    ∃ p N : ℕ, 0 < p ∧ ∀ n ≥ N, tile σ (n + p) x = tile σ n x := by
  classical
  obtain ⟨M, hM⟩ := hx
  let S := {v : List A | v.length ≤ M}
  have hS : S.Finite := (finite_words_of_length_bound S).2 ⟨M, fun _ hv => hv⟩
  let _ := hS.fintype
  let s (n : ℕ) : S := ⟨tile σ n x, hM n⟩
  obtain ⟨r, t, hne, he⟩ := Finite.exists_ne_map_eq_of_infinite s
  obtain ⟨r, t, hrt, ht⟩ : ∃ r t : ℕ, r < t ∧ tile σ r x = tile σ t x := by
    rcases lt_or_gt_of_ne hne with h | h
    · exact ⟨r, t, h, congrArg Subtype.val he⟩
    · exact ⟨t, r, h, congrArg Subtype.val he.symm⟩
  refine ⟨t - r, r, by omega, fun n hn => ?_⟩
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [show r + d + (t - r) = d + t by omega, show r + d = d + r by omega,
    tile_add σ d t, tile_add σ d r, ht]

private lemma many_tile_window {A : Type} (a : A) (T : A → List A) {C m : ℕ}
    (hC : 0 < C) (hm : 0 < m) (hT : ∀ x, 2 * C ≤ (T x).length) (u : List A) (i : ℕ)
    (hi : i + (m + 1) ≤ u.length) : ∃ b d, b + (m + 1) ≤ u.length ∧
      (∃ x, d < (T x).length) ∧ window a (C * (m + 1)) (u.flatMap T) i =
        window a (C * (m + 1)) (((u.drop b).take (m + 1)).flatMap T) d := by
  induction u generalizing i with
  | nil => simp at hi
  | cons x u ih =>
    by_cases hx : i < (T x).length
    · refine ⟨0, i, by omega, ⟨x, hx⟩, ?_⟩
      have hm' : m ≤ u.length := by simpa using (show m + 1 ≤ (x :: u).length by omega)
      have hsize := length_flatMap_lower T hT (u.take m)
      rw [List.length_take, min_eq_left hm'] at hsize
      have hcm : C * (m + 1) ≤ 2 * C * m := by
        nlinarith [Nat.le_mul_of_pos_right C hm]
      have he : (x :: u).flatMap T = ((x :: u).take (m + 1)).flatMap T ++
          ((x :: u).drop (m + 1)).flatMap T := by
        rw [← List.flatMap_append, List.take_append_drop]
      funext j
      simp only [List.drop_zero, window]
      rw [he, List.getElem?_append_left]
      change i + j.val < (T x ++ (u.take m).flatMap T).length
      rw [List.length_append]
      omega
    · have hlen := hT x
      have hi' : i - (T x).length + (m + 1) ≤ u.length := by
        simp only [List.length_cons] at hi
        omega
      obtain ⟨b, d, hb, hd, he⟩ := ih (i - (T x).length) hi'
      refine ⟨b + 1, d, by simp only [List.length_cons]; omega, hd, ?_⟩
      change window _ _ (T x ++ u.flatMap T) i = window _ _ (((u.drop b).take _).flatMap T) d
      rw [← he]
      funext j
      simp only [window, List.getElem?_append_right (show (T x).length ≤ i + j.val by omega),
        show i + j.val - (T x).length = i - (T x).length + j.val by omega]

private lemma factor_dilation {A : Type} [Finite A] (σ : A → List A) (a : A) (w : ℕ → A)
    (hσ : ∀ x, σ x ≠ [])
    (hpref : ∀ k, tile σ k a = List.ofFn (fun j : Fin (tile σ k a).length => w j))
    (hlim : Tendsto (fun k => (tile σ k a).length) atTop atTop)
    (hg : ∀ x, ¬ ∃ C, ∀ k, (tile σ k x).length ≤ C) (C : ℕ) (hC : 0 < C) :
    ∃ H : ℕ, ∀ n ≥ 2, wordFactorComplexity w (C * n) ≤ H * wordFactorComplexity w n := by
  classical
  let _ := Fintype.ofFinite A
  obtain ⟨q, hq⟩ := doubling_power σ hσ hg
  let k := q * (Nat.log 2 (2 * C) + 1)
  let T := tile σ k
  have hT (x : A) : 2 * C ≤ (T x).length := by
    have h := expand_power σ hq (Nat.log 2 (2 * C) + 1) 0 x
    have h0 : (tile σ 0 x).length = 1 := rfl
    simp only [h0, Nat.mul_one, Nat.add_zero] at h
    exact (Nat.lt_pow_succ_log_self (by decide : 1 < 2) (2 * C)).le.trans h
  let H := Finset.univ.sup fun x : A => (T x).length
  have hH (x : A) : (T x).length ≤ H :=
    Finset.le_sup (f := fun y : A => (T y).length) (Finset.mem_univ x)
  refine ⟨H, fun n hn => ?_⟩
  cases n with
  | zero => omega
  | succ m =>
    let S := InfiniteWord.factorSet w (m + 1)
    let _ := (InfiniteWord.finite_factorSet w (m + 1)).fintype
    let decode (p : Fin H × S) := window a (C * (m + 1)) ((List.ofFn p.2.val).flatMap T) p.1.val
    have cover : InfiniteWord.factorSet w (C * (m + 1)) ⊆ Set.range decode := by
      rintro _ ⟨i, rfl⟩
      obtain ⟨L, hL⟩ := eventually_atTop.1 (tendsto_atTop.1 hlim (i + (C + 1) * (m + 1)))
      have hi : i + (C + 1) * (m + 1) ≤ (tile σ L a).length := hL L le_rfl
      have hi' : i + (C + 1) * (m + 1) ≤ (tile σ (k + L) a).length := hL (k + L) (by omega)
      have hmi : i + (m + 1) ≤ (tile σ L a).length := by nlinarith
      obtain ⟨b, d, hb, ⟨x, hd⟩, he⟩ := many_tile_window a T hC (by omega : 0 < m) hT
        (tile σ L a) i hmi
      let v := InfiniteWord.factor w (m + 1) b
      refine ⟨⟨⟨d, hd.trans_le (hH x)⟩, ⟨v, ⟨b, rfl⟩⟩⟩, ?_⟩
      have ev : ((tile σ L a).drop b).take (m + 1) = List.ofFn v := by
        apply List.ext_getElem
        · simp only [List.length_take, List.length_drop, List.length_ofFn]
          omega
        · intro j hj hj'
          simp only [List.getElem_take, List.getElem_drop, List.getElem_ofFn, v,
            InfiniteWord.factor_apply]
          have heq := congrArg (fun u : List A => u[b + j]?) (hpref L)
          have hidx : b + j < (tile σ L a).length := by
            simp only [List.length_ofFn] at hj'
            omega
          simpa [List.getElem?_ofFn, hidx] using heq
      change window a _ ((List.ofFn v).flatMap T) d = InfiniteWord.factor w _ i
      rw [← ev, ← he]
      change window a _ ((tile σ L a).flatMap (tile σ k)) i = _
      rw [← tile_add]
      funext j
      have hidx : i + j.val < (tile σ (k + L) a).length := by nlinarith [j.isLt]
      have heq := congrArg (fun u : List A => u[i + j.val]?) (hpref (k + L))
      have h' : (tile σ (k + L) a)[i + j.val]? = some (w (i + j.val)) := by
        simpa [List.getElem?_ofFn, hidx] using heq
      simp only [window, InfiniteWord.factor_apply, h', Option.getD_some]
    calc
      wordFactorComplexity w (C * (m + 1)) ≤ (Set.range decode).ncard := Set.ncard_le_ncard cover
      _ ≤ Fintype.card (Fin H × S) := range_card_bound decode
      _ = H * wordFactorComplexity w (m + 1) := by
        rw [Fintype.card_prod, Fintype.card_fin]
        congr 1
        change Fintype.card S = S.ncard
        rw [← Nat.card_eq_fintype_card]
        rfl

private def segment {A : Type} (w : ℕ → A) (i n : ℕ) : List A :=
  List.ofFn fun j : Fin n => w (i + j.val)

private lemma segment_length {A : Type} (w : ℕ → A) (i n : ℕ) :
    (segment w i n).length = n := List.length_ofFn

private lemma segment_of_eq {A : Type} (w : ℕ → A) (i n : ℕ) {u : List A}
    (h : u = segment w i n) : u = List.ofFn (fun j : Fin u.length => w (i + j)) := by
  subst u
  apply List.ext_getElem
  · rw [List.length_ofFn]
  · intro j hj hj'; simp only [segment, List.getElem_ofFn]

private lemma segment_add {A : Type} (w : ℕ → A) (i n m : ℕ) :
    segment w i (n + m) = segment w i n ++ segment w (i + n) m := by
  apply List.ext_getElem
  · simp [segment_length]
  · intro j hj hj'
    by_cases h : j < n
    · rw [List.getElem_append_left (by simpa [segment_length] using h)]
      simp [segment]
    · rw [List.getElem_append_right (by simpa [segment_length] using Nat.le_of_not_gt h)]
      simp only [segment, List.getElem_ofFn, List.length_ofFn]
      congr 1
      omega

private lemma segment_congr {A : Type} {w : ℕ → A} {i j n : ℕ} :
    segment w i n = segment w j n ↔ ∀ r < n, w (i + r) = w (j + r) := by
  constructor
  · intro h r hr
    have e := congrArg (fun u : List A => u[r]?) h
    simpa [segment, List.getElem?_ofFn, hr] using e
  · intro h
    exact congrArg List.ofFn (funext fun r => h r.val r.isLt)

private lemma segment_succ {A : Type} (w : ℕ → A) (i n : ℕ) :
    segment w i (n + 1) = segment w i n ++ [w (i + n)] := by
  rw [segment_add]
  simp [segment, List.ofFn_succ]

private def imageCut {A B : Type} (T : A → List B) (w : ℕ → A) (i : ℕ) : ℕ :=
  ((segment w 0 i).flatMap T).length

private lemma imageCut_add {A B : Type} (T : A → List B) (w : ℕ → A) (i n : ℕ) :
    imageCut T w (i + n) = imageCut T w i + ((segment w i n).flatMap T).length := by
  unfold imageCut
  rw [segment_add, Nat.zero_add, List.flatMap_append, List.length_append]

private lemma image_prefix {A : Type} (σ : A → List A) (a : A) (w : ℕ → A)
    (hp : ∀ k, tile σ k a = List.ofFn (fun j : Fin (tile σ k a).length => w j))
    (hl : Tendsto (fun k => (tile σ k a).length) atTop atTop) (q n : ℕ) :
    (segment w 0 n).flatMap (tile σ q) = segment w 0 (imageCut (tile σ q) w n) := by
  obtain ⟨k, hk⟩ := eventually_atTop.1 (tendsto_atTop.1 hl n)
  let m := (tile σ k a).length - n
  have ek : tile σ k a = segment w 0 (n + m) := by
    rw [show n + m = (tile σ k a).length by dsimp [m]; have := hk k le_rfl; omega]
    simpa [segment] using hp k
  have e := tile_add σ q k a
  rw [ek, segment_add, List.flatMap_append] at e
  have p : tile σ (q + k) a = segment w 0 (tile σ (q + k) a).length := by
    simpa [segment] using hp (q + k)
  rw [e, List.length_append, segment_add] at p
  exact List.append_inj_left p (segment_length _ _ _).symm

private lemma image_segment {A : Type} (σ : A → List A) (a : A) (w : ℕ → A)
    (hp : ∀ k, tile σ k a = List.ofFn (fun j : Fin (tile σ k a).length => w j))
    (hl : Tendsto (fun k => (tile σ k a).length) atTop atTop) (q i n : ℕ) :
    (segment w i n).flatMap (tile σ q) =
      segment w (imageCut (tile σ q) w i) ((segment w i n).flatMap (tile σ q)).length := by
  have h := image_prefix σ a w hp hl q (i + n)
  rw [segment_add, List.flatMap_append, imageCut_add, segment_add,
    Nat.zero_add, Nat.zero_add, image_prefix σ a w hp hl q i] at h
  exact List.append_cancel_left h

private structure MarkedCuts {A : Type} (w : ℕ → A) (P : A → Prop) (K : ℕ) where
  pos : ℕ → ℕ
  zero : pos 0 = 0
  inc : ∀ i, pos i < pos (i + 1)
  gap : ∀ i, pos (i + 1) ≤ pos i + K
  mark : ∀ i, P (w (pos i))
  interior : ∀ i j, pos i < j → j < pos (i + 1) → ¬ P (w j)

private lemma markedCuts_exist {A : Type} (w : ℕ → A) (P : A → Prop) (K : ℕ)
    (h0 : P (w 0)) (h : ∀ i, ∃ j < K, P (w (i + j))) : Nonempty (MarkedCuts w P K) := by
  classical
  have ex (i : ℕ) : ∃ j, P (w (i + j)) := by obtain ⟨j, _, hj⟩ := h i; exact ⟨j, hj⟩
  let d i := Nat.find (ex i)
  have hd (i) : d i < K := by
    obtain ⟨j, hj, he⟩ := h i
    exact (Nat.find_min' (ex i) he).trans_lt hj
  let s : ℕ → ℕ := Nat.rec 0 fun _ p => p + 1 + d (p + 1)
  have hs (i : ℕ) : s (i + 1) = s i + 1 + d (s i + 1) := rfl
  refine ⟨⟨s, rfl, fun i => by rw [hs]; omega, fun i => by rw [hs]; have := hd (s i + 1); omega,
    ?_, ?_⟩⟩
  · intro i
    cases i with
    | zero => exact h0
    | succ i => exact Nat.find_spec (ex (s i + 1))
  · intro i j h₁ h₂
    rw [hs] at h₂
    have hj : j - (s i + 1) < d (s i + 1) := by omega
    simpa only [Nat.add_sub_of_le (show s i + 1 ≤ j by omega)] using
      Nat.find_min (ex (s i + 1)) hj

private lemma MarkedCuts.mono {A : Type} {w : ℕ → A} {P : A → Prop} {K : ℕ}
    (s : MarkedCuts w P K) : StrictMono s.pos := strictMono_nat_of_lt_succ s.inc

private lemma MarkedCuts.locate {A : Type} {w : ℕ → A} {P : A → Prop} {K : ℕ}
    (s : MarkedCuts w P K) (j : ℕ) : ∃ i, s.pos i ≤ j ∧ j < s.pos (i + 1) := by
  classical
  have ex : ∃ i, j < s.pos i := ⟨j + 1, Nat.lt_of_succ_le (s.mono.id_le (j + 1))⟩
  let i := Nat.find ex
  have hi : j < s.pos i := Nat.find_spec ex
  have h0 : i ≠ 0 := by intro he; rw [he, s.zero] at hi; omega
  refine ⟨i - 1, Nat.le_of_not_gt (Nat.find_min ex (show i - 1 < i by omega)), ?_⟩
  rwa [show i - 1 + 1 = i by omega]

private lemma MarkedCuts.index_of_mark {A : Type} {w : ℕ → A} {P : A → Prop} {K : ℕ}
    (s : MarkedCuts w P K) {j : ℕ} (hj : P (w j)) : ∃ i, s.pos i = j := by
  obtain ⟨i, hi, hi'⟩ := s.locate j
  exact ⟨i, hi.eq_or_lt.resolve_right (fun h => s.interior i j h hi' hj)⟩

private def MarkedCuts.width {A : Type} {w : ℕ → A} {P : A → Prop} {K : ℕ}
    (s : MarkedCuts w P K) (i : ℕ) := s.pos (i + 1) - s.pos i

private lemma MarkedCuts.next_eq {A : Type} {w : ℕ → A} {P : A → Prop} {K : ℕ}
    (s : MarkedCuts w P K) (i : ℕ) : s.pos (i + 1) = s.pos i + s.width i := by
  dsimp [width]; have := s.inc i; omega

private def MarkedCuts.edge {A : Type} {w : ℕ → A} {P : A → Prop} {K : ℕ}
    (s : MarkedCuts w P K) (i : ℕ) := segment w (s.pos i) (s.width i + 1)

private lemma MarkedCuts.match_step {A : Type} {w : ℕ → A} {P : A → Prop} {K : ℕ}
    (s : MarkedCuts w P K) {i j : ℕ}
    (h : ∀ t ≤ s.width i, w (s.pos i + t) = w (s.pos j + t)) :
    s.width i = s.width j ∧ s.edge i = s.edge j := by
  have ni := s.next_eq i
  have nj := s.next_eq j
  have pi := s.inc i
  have pj := s.inc j
  have hw : s.width i = s.width j := by
    apply le_antisymm <;> by_contra! hh
    · have bad := s.interior i (s.pos i + s.width j) (by omega) (by omega)
      exact bad (by rw [h _ hh.le, ← nj]; exact s.mark _)
    · have bad := s.interior j (s.pos j + s.width i) (by omega) (by omega)
      exact bad (by rw [← h _ le_rfl, ← ni]; exact s.mark _)
  refine ⟨hw, ?_⟩
  unfold edge
  rw [← hw]
  exact segment_congr.mpr (fun t ht => h t (by omega))

private lemma MarkedCuts.span {A : Type} {w : ℕ → A} {P : A → Prop} {K : ℕ}
    (s : MarkedCuts w P K) (i n : ℕ) :
    s.pos i + n ≤ s.pos (i + n) ∧ s.pos (i + n) ≤ s.pos i + K * n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h₁ := s.inc (i + n)
    have h₂ := s.gap (i + n)
    rw [Nat.mul_succ, ← Nat.add_assoc i n 1]
    omega

private lemma MarkedCuts.match_path {A : Type} {w : ℕ → A} {P : A → Prop} {K : ℕ}
    (s : MarkedCuts w P K) (i j n : ℕ)
    (h : ∀ t, s.pos i + t ≤ s.pos (i + n) → w (s.pos i + t) = w (s.pos j + t)) :
    s.pos (i + n) + s.pos j = s.pos (j + n) + s.pos i ∧
      ∀ r < n, s.edge (i + r) = s.edge (j + r) := by
  induction n with
  | zero => simp [Nat.add_comm]
  | succ n ih =>
    simp only [← Nat.add_assoc] at h ⊢
    have hinc := s.inc (i + n)
    obtain ⟨he, hprev⟩ := ih fun t ht => h t (by omega)
    have hli := (s.span i n).1
    have hni := s.next_eq (i + n)
    have hnj := s.next_eq (j + n)
    obtain ⟨hd, hed⟩ := s.match_step (i := i + n) (j := j + n) (fun t ht => by
      have e := h (s.pos (i + n) - s.pos i + t) (by omega)
      rwa [show s.pos i + (s.pos (i + n) - s.pos i + t) = s.pos (i + n) + t by omega,
        show s.pos j + (s.pos (i + n) - s.pos i + t) = s.pos (j + n) + t by omega] at e)
    refine ⟨by omega, fun r hr => ?_⟩
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hr) with hlt | rfl
    · exact hprev _ hlt
    · exact hed

private abbrev EdgeAlphabet {A : Type} {w : ℕ → A} {P : A → Prop} {K : ℕ}
    (s : MarkedCuts w P K) := Set.range s.edge

private def edgeWord {A : Type} {w : ℕ → A} {P : A → Prop} {K : ℕ}
    (s : MarkedCuts w P K) (i : ℕ) : EdgeAlphabet s := ⟨s.edge i, i, rfl⟩

private lemma edge_finite {A : Type} [Finite A] {w : ℕ → A} {P : A → Prop} {K : ℕ}
    (s : MarkedCuts w P K) : (Set.range s.edge).Finite := by
  apply (finite_words_of_length_bound _).2
  refine ⟨K + 1, ?_⟩
  rintro _ ⟨i, rfl⟩
  have := s.gap i
  simp only [MarkedCuts.edge, segment_length, MarkedCuts.width]
  omega

private def edgeCode {A : Type} {w : ℕ → A} {P : A → Prop} {K : ℕ}
    (s : MarkedCuts w P K) (x : EdgeAlphabet s) := x.val.dropLast

private lemma edgeCode_eq {A : Type} {w : ℕ → A} {P : A → Prop} {K : ℕ}
    (s : MarkedCuts w P K) (i : ℕ) :
    edgeCode s (edgeWord s i) = segment w (s.pos i) (s.width i) := by
  simp [edgeCode, edgeWord, MarkedCuts.edge, segment_succ]

private lemma code_segment {A : Type} {w : ℕ → A} {P : A → Prop} {K : ℕ}
    (s : MarkedCuts w P K) (i n : ℕ) :
    (segment (edgeWord s) i n).flatMap (edgeCode s) =
      segment w (s.pos i) (s.pos (i + n) - s.pos i) := by
  induction n with
  | zero => simp [segment]
  | succ n ih =>
    have h₁ := (s.span i n).1
    have h₂ := s.next_eq (i + n)
    rw [segment_succ, List.flatMap_append, List.flatMap_singleton, ih, edgeCode_eq,
      show s.pos (i + (n + 1)) - s.pos i = (s.pos (i + n) - s.pos i) + s.width (i + n) by
        rw [← Nat.add_assoc i n 1]; omega,
      segment_add, Nat.add_sub_of_le (by omega : s.pos i ≤ s.pos (i + n))]

private lemma factor_keys {A B : Type} [Finite A] [Finite B]
    (w : ℕ → A) (v : ℕ → B) (n m K : ℕ) (off : ℕ → Fin K) (pos : ℕ → ℕ)
    (h : ∀ i j, off i = off j → InfiniteWord.factor v m (pos i) = InfiniteWord.factor v m (pos j) →
      InfiniteWord.factor w n i = InfiniteWord.factor w n j) :
    wordFactorComplexity w n ≤ K * wordFactorComplexity v m := by
  classical
  let S := InfiniteWord.factorSet v m
  let _ := (InfiniteWord.finite_factorSet v m).fintype
  let key (i : ℕ) : Fin K × S := ⟨off i, ⟨_, pos i, rfl⟩⟩
  let rep (k : Fin K × S) := if he : ∃ i, key i = k then he.choose else 0
  let decode (k : Fin K × S) := InfiniteWord.factor w n (rep k)
  have cover : InfiniteWord.factorSet w n ⊆ Set.range decode := by
    rintro _ ⟨i, rfl⟩
    have ex : ∃ j, key j = key i := ⟨i, rfl⟩
    have hk : key (rep (key i)) = key i := by simpa only [rep, dite_eq_left ex] using ex.choose_spec
    exact ⟨key i, h _ _ (congrArg Prod.fst hk) (congrArg (fun k : Fin K × S => k.2.val) hk)⟩
  calc
    _ ≤ _ := Set.ncard_le_ncard cover
    _ ≤ _ := range_card_bound decode
    _ = _ := by rw [Fintype.card_prod, Fintype.card_fin, ← Nat.card_eq_fintype_card]; rfl

private lemma marked_counts {A : Type} [Finite A] {w : ℕ → A} {P : A → Prop} {K : ℕ}
    (s : MarkedCuts w P K) [Finite (EdgeAlphabet s)] (n : ℕ) :
    wordFactorComplexity (edgeWord s) n ≤ wordFactorComplexity w (K * n + 1) ∧
    wordFactorComplexity w n ≤ K * wordFactorComplexity (edgeWord s) (n + K) := by
  classical
  constructor
  · have h := factor_keys (edgeWord s) w n (K * n + 1) 1 (fun _ => 0) s.pos
    rw [Nat.one_mul] at h
    apply h
    intro i j _ he
    have hb := (s.span i n).2
    have hm := s.match_path i j n (fun t ht => congrFun he ⟨t, by omega⟩)
    exact funext fun r => Subtype.ext (hm.2 r.val r.isLt)
  · choose p hp hq using s.locate
    let off (i : ℕ) : Fin K := ⟨i - s.pos (p i), by
      have := hp i; have := hq i; have := s.gap (p i); omega⟩
    apply factor_keys w (edgeWord s) n (n + K) K off p
    intro i j hd he
    have hd' : i - s.pos (p i) = j - s.pos (p j) := congrArg Fin.val hd
    have el := congrArg
      (fun f : Fin (n + K) → EdgeAlphabet s => (List.ofFn f).flatMap (edgeCode s)) he
    change (segment (edgeWord s) (p i) (n + K)).flatMap _ =
      (segment (edgeWord s) (p j) (n + K)).flatMap _ at el
    rw [code_segment, code_segment] at el
    have hi := (s.span (p i) (n + K)).1
    have hj := (s.span (p j) (n + K)).1
    have hpi := hp i
    have hpj := hp j
    have hdK := (off i).isLt
    change i - s.pos (p i) < K at hdK
    funext r
    let d := i - s.pos (p i) + r.val
    have e := congrArg (fun u : List A => u[d]?) el
    have hi' : d < s.pos (p i + (n + K)) - s.pos (p i) := by dsimp [d]; omega
    have hj' : d < s.pos (p j + (n + K)) - s.pos (p j) := by dsimp [d]; omega
    simpa [segment, List.getElem?_ofFn, hi', hj',
      show s.pos (p i) + d = i + r.val by dsimp [d]; omega,
      show s.pos (p j) + d = j + r.val by dsimp [d]; omega] using e

private lemma complexity_mono {A : Type} [Finite A] (w : ℕ → A) :
    Monotone (wordFactorComplexity w) := by
  intro n m hnm
  have h := factor_keys w w n m 1 (fun _ => 0) id
  rw [Nat.one_mul] at h
  exact h fun _ _ _ he => funext fun j => congrFun he ⟨j.val, j.isLt.trans_le hnm⟩

private lemma marked_theta {A : Type} [Finite A] {w : ℕ → A} {P : A → Prop} {K : ℕ}
    (s : MarkedCuts w P K) [Finite (EdgeAlphabet s)]
    (hd : ∀ C : ℕ, 0 < C → ∃ H : ℕ, ∀ n ≥ 2,
      wordFactorComplexity (edgeWord s) (C * n) ≤ H * wordFactorComplexity (edgeWord s) n) :
    (fun n => (wordFactorComplexity w n : ℝ)) =Θ[atTop]
      (fun n => (wordFactorComplexity (edgeWord s) n : ℝ)) := by
  let C := K + 1
  obtain ⟨H, hH⟩ := hd (2 * C) (by dsimp [C]; omega)
  have hm := complexity_mono (edgeWord s)
  constructor
  · apply IsBigO.of_bound ((K * H : ℕ) : ℝ)
    filter_upwards [eventually_ge_atTop (2 : ℕ)] with n hn
    have e := (marked_counts s n).2
    have hh : n + K ≤ 2 * C * n := by dsimp [C]; nlinarith
    simp only [Real.norm_eq_abs, Nat.abs_cast]
    exact_mod_cast e.trans (by
      rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left K ((hm hh).trans (hH n hn)))
  · apply IsBigO.of_bound (H : ℝ)
    filter_upwards [eventually_ge_atTop (2 * C)] with n hn
    let m := n / C
    have hC : 0 < C := Nat.succ_pos _
    have hm₂ : 2 ≤ m := (Nat.le_div_iff_mul_le hC).2 hn
    have hml : m * C ≤ n := Nat.div_mul_le_self n C
    have hmr : n < (m + 1) * C := (Nat.div_lt_iff_lt_mul hC).1 (Nat.lt_succ_self m)
    have e := (marked_counts s m).1
    have h₁ : n ≤ 2 * C * m := by nlinarith [Nat.mul_le_mul_right C (show 1 ≤ m by omega)]
    have h₂ : K * m + 1 ≤ n := by dsimp [C] at hml; nlinarith
    simp only [Real.norm_eq_abs, Nat.abs_cast]
    exact_mod_cast ((hm h₁).trans (hH m hm₂)).trans
      (Nat.mul_le_mul_left H (e.trans (complexity_mono w h₂)))

private lemma induced_cuts {A : Type} {w : ℕ → A} {P : A → Prop} {K : ℕ}
    (s : MarkedCuts w P K) (hits : ∀ i, ∃ t < K, P (w (i + t))) (T : A → List A)
    (large : ∀ i, 3 * K + 1 ≤ (T (w (s.pos i))).length)
    (image : ∀ i n, (segment w i n).flatMap T =
      segment w (imageCut T w i) ((segment w i n).flatMap T).length) :
    ∃ f : ℕ → ℕ, f 0 = 0 ∧ (∀ i, f i + 2 ≤ f (i + 1)) ∧ ∀ i j,
      s.edge i = s.edge j → segment (edgeWord s) (f i) (f (i + 1) - f i) =
        segment (edgeWord s) (f j) (f (j + 1) - f j) := by
  classical
  have ex (i) : ∃ t, P (w (i + t)) := by obtain ⟨t, _, ht⟩ := hits i; exact ⟨t, ht⟩
  let lag i := Nat.find (ex i)
  have lmark i : P (w (i + lag i)) := Nat.find_spec (ex i)
  have lb i : lag i < K := by
    obtain ⟨t, ht, he⟩ := hits i
    exact (Nat.find_min' (ex i) he).trans_lt ht
  have leq {i j : ℕ} (h : ∀ t < K, w (i + t) = w (j + t)) : lag i = lag j := by
    apply le_antisymm
    · exact Nat.find_min' (ex i) ((h _ (lb j)).symm ▸ lmark j)
    · exact Nat.find_min' (ex j) ((h _ (lb i)) ▸ lmark i)
  let c i := imageCut T w (s.pos i)
  let L i := ((segment w (s.pos i) (s.width i)).flatMap T).length
  let R i := (T (w (s.pos (i + 1)))).length
  have c0 : c 0 = 0 := by simp [c, imageCut, s.zero, segment]
  have ls0 : lag 0 = 0 := Nat.eq_zero_of_le_zero (Nat.find_min' (ex 0)
    (by simpa [s.zero] using s.mark 0 : P (w (0 + 0))))
  have cs i : c (i + 1) = c i + L i := by
    change imageCut T w (s.pos (i + 1)) = _
    rw [s.next_eq i, imageCut_add]
  have Lb i : 3 * K + 1 ≤ L i := by
    apply (large i).trans (component_le_flatMap T _ ?_)
    have hw : 0 < s.width i := by dsimp [MarkedCuts.width]; have := s.inc i; omega
    exact List.mem_ofFn.mpr ⟨⟨0, hw⟩, by simp⟩
  have ctx i : (s.edge i).flatMap T = segment w (c i) (L i + R i) := by
    have e := image (s.pos i) (s.width i + 1)
    have hs : ((s.edge i).flatMap T).length = L i + R i := by
      simp [MarkedCuts.edge, segment_succ, L, R, ← s.next_eq]
    change (s.edge i).flatMap T = segment w (c i) ((s.edge i).flatMap T).length at e
    rwa [hs] at e
  choose f hf using fun i => s.index_of_mark (lmark (c i))
  have inc i : f i + 2 ≤ f (i + 1) := by
    by_contra! h
    have hm := s.mono.monotone (show f (i + 1) ≤ f i + 1 by omega)
    have hh := s.gap (f i)
    rw [hf (i + 1)] at hm
    rw [hf i] at hh
    have hc := cs i
    have h₁ := Lb i
    have h₂ := lb (c i)
    omega
  refine ⟨f, s.mono.injective (by rw [hf, c0, ls0, s.zero]), inc, ?_⟩
  intro i j he
  have hL : L i = L j := by
    have h := congrArg (fun u : List A => (u.dropLast.flatMap T).length) he
    change ((edgeCode s (edgeWord s i)).flatMap T).length =
      ((edgeCode s (edgeWord s j)).flatMap T).length at h
    simpa only [edgeCode_eq] using h
  have hw := congrArg (List.flatMap T) he
  rw [ctx, ctx] at hw
  have hlen := congrArg List.length hw
  simp only [segment_length] at hlen
  rw [← hlen] at hw
  have agree := segment_congr.mp hw
  have rb := large (i + 1)
  change 3 * K + 1 ≤ R i at rb
  have lbi := Lb i
  have h₁ := leq (i := c i) (j := c j) (fun t ht => agree t (by omega))
  have h₂ := leq (i := c (i + 1)) (j := c (j + 1)) (fun t ht => by
    simpa only [cs, Nat.add_assoc, ← hL] using agree (L i + t) (by omega))
  have fi := inc i
  have fj := inc j
  let n := f (i + 1) - f i
  have hn : f i + n = f (i + 1) := Nat.add_sub_of_le (by omega)
  have epath := s.match_path (f i) (f j) n (fun t ht => by
    rw [hn, hf, hf] at ht
    have hc := cs i
    have hb := lb (c (i + 1))
    have h := agree (lag (c i) + t) (by omega)
    simpa only [hf, Nat.add_assoc, ← h₁] using h)
  have hend := epath.1
  rw [hn, hf (i + 1), hf i, hf j] at hend
  have hpos : s.pos (f j + n) = s.pos (f (j + 1)) := by rw [hf]; have := cs i; have := cs j; omega
  have hnum := s.mono.injective hpos
  rw [show f (j + 1) - f j = n by omega]
  exact segment_congr.mpr (fun t ht => Subtype.ext (epath.2 t ht))

private lemma morphism_from_cuts {B : Type} (v : ℕ → B) (onto : Function.Surjective v)
    (f : ℕ → ℕ) (hf : f 0 = 0) (inc : ∀ i, f i + 2 ≤ f (i + 1))
    (locality : ∀ i j, v i = v j → segment v (f i) (f (i + 1) - f i) =
      segment v (f j) (f (j + 1) - f j)) : ∃ τ : B → List B,
      (∀ x, τ x ≠ []) ∧ (∀ x, ¬ ∃ C, ∀ k, (tile τ k x).length ≤ C) ∧
      (∀ k, tile τ k (v 0) = List.ofFn (fun j : Fin (tile τ k (v 0)).length => v j)) ∧
      Tendsto (fun k => (tile τ k (v 0)).length) atTop atTop := by
  classical
  let τ (b : B) := segment v (f ((onto b).choose)) (f ((onto b).choose + 1) - f ((onto b).choose))
  have eqv i : τ (v i) = segment v (f i) (f (i + 1) - f i) :=
    locality _ i (onto (v i)).choose_spec
  have lower (x : B) : 2 ≤ (τ x).length := by
    obtain ⟨i, rfl⟩ := onto x
    rw [eqv, segment_length]; have := inc i; omega
  have step (n : ℕ) : (segment v 0 n).flatMap τ = segment v 0 (f n) := by
    induction n with
    | zero => simp [hf, segment]
    | succ n ih =>
      rw [segment_succ, Nat.zero_add, List.flatMap_append, List.flatMap_singleton, eqv, ih]
      have h := segment_add v 0 (f n) (f (n + 1) - f n)
      simpa only [Nat.zero_add, Nat.add_sub_of_le (show f n ≤ f (n + 1) by have := inc n; omega)]
        using h.symm
  have gt (k : ℕ) (x : B) : k + 1 ≤ (tile τ k x).length := by
    induction k with
    | zero => exact le_rfl
    | succ k ih => rw [tile_succ]; have := length_flatMap_lower _ lower (tile τ k x); omega
  have pref (k : ℕ) : tile τ k (v 0) = segment v 0 (tile τ k (v 0)).length := by
    induction k with
    | zero => simp [tile, segment, List.ofFn_succ]
    | succ k ih =>
      have h : tile τ (k + 1) (v 0) = segment v 0 (f (tile τ k (v 0)).length) := by
        conv_lhs => rw [tile_succ, ih, step]
      rw [h, segment_length]
  exact ⟨τ, fun x he => by have := lower x; rw [he] at this; simp at this,
    fun x ⟨C, hC⟩ => by have := hC C; have := gt C x; omega,
    fun k => by simpa [segment] using pref k,
    tendsto_atTop.2 (fun b => (eventually_ge_atTop b).mono fun k hk =>
      hk.trans ((Nat.le_succ k).trans (gt k _)))⟩

private lemma finite_coding {A : Type} [Finite A] (σ : A → List A) (a : A) (w : ℕ → A)
    (hne : ∀ x, σ x ≠ [])
    (hp : ∀ k, tile σ k a = List.ofFn (fun j : Fin (tile σ k a).length => w j))
    (hl : Tendsto (fun k => (tile σ k a).length) atTop atTop)
    (hfin : Set.Finite {v : List A | (∃ i, v = List.ofFn fun j : Fin v.length => w (i + j)) ∧
      ∀ x ∈ v, ∃ C, ∀ k, (tile σ k x).length ≤ C}) :
    ∃ (B : Type) (_ : Fintype B) (b : B) (τ : B → List B) (v : ℕ → B) (coding : B → List A),
      (∀ x, ¬ ∃ C, ∀ k, (tile τ k x).length ≤ C) ∧ (∀ x, coding x ≠ []) ∧
      ((∀ k, tile τ k b = List.ofFn (fun j : Fin (tile τ k b).length => v j)) ∧
        Tendsto (fun k => (tile τ k b).length) atTop atTop) ∧
      (Tendsto (fun n => ((List.ofFn fun j : Fin n => v j).flatMap coding).length) atTop atTop ∧
        ∀ n, (List.ofFn fun j : Fin n => v j).flatMap coding =
          List.ofFn fun j : Fin ((List.ofFn fun j : Fin n => v j).flatMap coding).length => w j) ∧
      (fun n => (wordFactorComplexity w n : ℝ)) =Θ[atTop]
        (fun n => (wordFactorComplexity v n : ℝ)) := by
  classical
  let P (x : A) := ¬ ∃ C, ∀ k, (tile σ k x).length ≤ C
  obtain ⟨M, hM⟩ := (finite_words_of_length_bound _).1 hfin
  let K := M + 1
  have hits (i : ℕ) : ∃ t < K, P (w (i + t)) := by
    by_contra! h
    have hbd := hM (segment w i K) ⟨⟨i, segment_of_eq w i K rfl⟩, by
      intro x hx
      obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hx
      exact not_not.mp (h j.val j.isLt)⟩
    rw [segment_length] at hbd
    omega
  have h0 : P (w 0) := by
    have he : a = w 0 := by
      have h := hp 0
      simpa [tile, List.ofFn_succ] using h
    rw [← he]
    rintro ⟨C, h⟩
    obtain ⟨k, hk⟩ := eventually_atTop.1 (tendsto_atTop.1 hl (C + 1))
    exact Nat.not_succ_le_self C ((hk k le_rfl).trans (h k))
  obtain ⟨s⟩ := markedCuts_exist w P K h0 hits
  let _ := Fintype.ofFinite A
  have ex (x : A) : ∃ k, P x → 3 * K + 1 ≤ (tile σ k x).length := by
    by_cases hx : P x
    · by_contra! h
      exact hx ⟨3 * K + 1, fun k => (h k).2.le⟩
    · exact ⟨0, fun hp' => (hx hp').elim⟩
  choose k hk using ex
  let q := Finset.univ.sup k
  have large i : 3 * K + 1 ≤ (tile σ q (w (s.pos i))).length := by
    apply (hk _ (s.mark i)).trans
    have hm (x : A) : Monotone fun t => (tile σ t x).length := monotone_nat_of_le_succ fun t => by
      rw [tile_succ]; exact length_flatMap_ge hne _
    exact hm _ (Finset.le_sup (Finset.mem_univ _))
  obtain ⟨f, hf, hi, he⟩ := induced_cuts s hits (tile σ q) large (image_segment σ a w hp hl q)
  have onto : Function.Surjective (edgeWord s) := by rintro ⟨_, i, rfl⟩; exact ⟨i, rfl⟩
  obtain ⟨τ, hτ, hg, hp', hl'⟩ := morphism_from_cuts (edgeWord s) onto f hf hi
    (fun i j e => he i j (congrArg Subtype.val e))
  let _ := (edge_finite s).fintype
  have hcode n : (List.ofFn fun j : Fin n => edgeWord s j).flatMap (edgeCode s) =
      segment w 0 (s.pos n) := by simpa [segment, s.zero] using code_segment s 0 n
  refine ⟨_, inferInstance, edgeWord s 0, τ, edgeWord s, edgeCode s, hg, ?_, ⟨hp', hl'⟩, ⟨?_, ?_⟩,
    marked_theta s (factor_dilation τ (edgeWord s 0) (edgeWord s) hτ hp' hl' hg)⟩
  · intro x
    obtain ⟨i, rfl⟩ := onto x
    rw [edgeCode_eq, ← List.length_pos_iff, segment_length]
    dsimp [MarkedCuts.width]; have := s.inc i; omega
  · simpa only [hcode, segment_length] using s.mono.tendsto_atTop
  · intro n
    simpa only [Nat.zero_add] using segment_of_eq w 0 (s.pos n) (hcode n)

private def expand {A : Type} (σ : A → List A) (k : ℕ) (u : List A) := u.flatMap (tile σ k)

private lemma expand_step {A : Type} (σ : A → List A) (k : ℕ) (u : List A) :
    expand σ (k + 1) u = expand σ k (u.flatMap σ) := by
  unfold expand
  rw [List.flatMap_assoc]
  congr 1
  funext x
  rw [tile_add σ k 1]; simp [tile]

private lemma tile_pos {A : Type} (σ : A → List A) (hne : ∀ x, σ x ≠ []) (k : ℕ) (x : A) :
    0 < (tile σ k x).length := by
  induction k with
  | zero => exact Nat.zero_lt_one
  | succ k ih => rw [tile_succ]; exact ih.trans_le (length_flatMap_ge hne _)

private lemma prolong_length {A : Type} (T : A → List A) (hne : ∀ x, T x ≠ [])
    {x : A} {r : List A} (hx : T x = x :: r) (hr : r ≠ []) (k : ℕ) :
    k + 1 ≤ (tile T k x).length := by
  induction k with
  | zero => exact le_rfl
  | succ k ih =>
    have h := length_flatMap_lower (tile T k) (d := 1) (tile_pos T hne k) r
    have p := List.length_pos_iff.mpr hr
    rw [tile_add T k 1, show tile T 1 x = x :: r by simpa [tile] using hx,
      List.flatMap_cons, List.length_append]
    omega

private lemma take_expand_stable {A : Type} (T : A → List A) (hne : ∀ x, T x ≠ [])
    (head : ∀ x, ∃ y r v, T x = y :: r ∧ T y = y :: v) (n : ℕ) :
    ∀ k ≥ n, ∀ u, (expand T (k + 1) u).take n = (expand T k u).take n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rintro k hk u
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show k ≠ 0 by omega)
    cases u with
    | nil => simp [expand]
    | cons x u =>
      obtain ⟨y, r, v, hx, hy⟩ := head x
      rw [expand_step T (m + 1), expand_step T m (x :: u), List.flatMap_cons, hx]
      let tail := r ++ u.flatMap T
      change ((tile T (m + 1) y ++ expand T (m + 1) tail).take (n + 1)) =
        (tile T m y ++ expand T m tail).take (n + 1)
      by_cases hv : v = []
      · subst v
        have fix (j : ℕ) : tile T j y = [y] := by
          induction j with
          | zero => rfl
          | succ j hj => rw [tile_succ, hj]; simpa using hy
        simp only [fix, List.singleton_append, List.take_succ_cons]
        rw [ih m (by omega)]
      · have le := prolong_length T hne hy hv m
        have hn : n + 1 ≤ (tile T m y).length := by omega
        have ht : tile T (m + 1) y = tile T m y ++ expand T m v := by
          rw [tile_add T m 1, show tile T 1 y = y :: v by simpa [tile] using hy]; rfl
        rw [ht, List.append_assoc]
        simp [List.take_append, Nat.sub_eq_zero_of_le hn]

private lemma take_expand_cap {A : Type} (T : A → List A) (hne : ∀ x, T x ≠ [])
    (head : ∀ x, ∃ y r v, T x = y :: r ∧ T y = y :: v) (n k : ℕ) (u : List A) :
    (expand T k u).take n = (expand T (min k n) u).take n := by
  rcases le_total k n with h | h
  · rw [min_eq_left h]
  · rw [min_eq_right h]
    induction k, h using Nat.le_induction with
    | base => rfl
    | succ k hk ih => rw [take_expand_stable T hne head n k hk, ih]

private def reflected {A : Type} (σ : A → List A) (x : A) := (σ x).reverse

private lemma reverse_map {A : Type} (T : A → List A) (u : List A) :
    (u.flatMap T).reverse = u.reverse.flatMap (reflected T) := by
  induction u with
  | nil => rfl
  | cons x u ih => simp [ih, reflected, List.flatMap_append]

private lemma reverse_tile {A : Type} (σ : A → List A) (k : ℕ) (x : A) :
    tile (reflected σ) k x = (tile σ k x).reverse := by
  induction k with
  | zero => rfl
  | succ k ih => rw [tile_succ, tile_succ, ih, reverse_map]

private lemma reverse_expand {A : Type} (σ : A → List A) (k : ℕ) (u : List A) :
    (expand σ k u).reverse = expand (reflected σ) k u.reverse := by
  unfold expand
  rw [reverse_map]
  congr 1
  exact funext fun x => (reverse_tile σ k x).symm

private lemma idem_power {A : Type} [Finite A] (f : A → A) :
    ∃ q : ℕ, 0 < q ∧ f^[q + q] = f^[q] := by
  obtain ⟨r, t, hne, he⟩ := Finite.exists_ne_map_eq_of_infinite (fun n : ℕ => f^[n])
  obtain ⟨r, t, hrt, he⟩ : ∃ r t : ℕ, r < t ∧ f^[r] = f^[t] := by
    rcases lt_or_gt_of_ne hne with h | h
    · exact ⟨r, t, h, he⟩
    · exact ⟨t, r, h, he.symm⟩
  let p := t - r
  have hp : 0 < p := by dsimp [p]; omega
  have step (n : ℕ) (hn : r ≤ n) : f^[n + p] = f^[n] := by
    have h₁ : n + p = (n - r) + t := by dsimp [p]; omega
    rw [h₁, Function.iterate_add, ← he, ← Function.iterate_add, Nat.sub_add_cancel hn]
  have rep (n : ℕ) (hn : r ≤ n) (m : ℕ) : f^[n + m * p] = f^[n] := by
    induction m with
    | zero => simp
    | succ m ih => rw [Nat.succ_mul, ← Nat.add_assoc, step _ (by omega), ih]
  let q := (r + 1) * p
  have hq : r + 1 ≤ q := Nat.le_mul_of_pos_right _ hp
  exact ⟨q, by omega, rep q (by omega) (r + 1)⟩

private lemma tile_front {A : Type} (σ : A → List A) (a : A) (hne : ∀ x, σ x ≠ [])
    (k : ℕ) (x : A) : ∃ r, tile σ k x = (fun z => (σ z).headD a)^[k] x :: r := by
  induction k with
  | zero => exact ⟨[], rfl⟩
  | succ k ih =>
    obtain ⟨r, h⟩ := ih
    rw [tile_succ, h, List.flatMap_cons, Function.iterate_succ_apply']
    generalize hz : (fun z => (σ z).headD a)^[k] x = y
    cases he : σ y with
    | nil => exact (hne y he).elim
    | cons z t => exact ⟨t ++ r.flatMap σ, by simp⟩

private lemma two_stable_heads {A : Type} [Finite A] (σ : A → List A) (a : A)
    (hne : ∀ x, σ x ≠ []) : ∃ q : ℕ, 0 < q ∧
      (∀ x, ∃ y r v, tile σ q x = y :: r ∧ tile σ q y = y :: v) ∧
      (∀ x, ∃ y r v, reflected (tile σ q) x = y :: r ∧ reflected (tile σ q) y = y :: v) := by
  let F (x : A) := (σ x).headD a
  let G (x : A) := ((reflected σ) x).headD a
  let H (z : A × A) := (F z.1, G z.2)
  have pair (k : ℕ) (x : A) : H^[k] (x, x) = (F^[k] x, G^[k] x) := by
    induction k with
    | zero => rfl
    | succ k ih => simp only [Function.iterate_succ_apply', ih, H]
  obtain ⟨q, hq, hh⟩ := idem_power H
  have eqs (x : A) := congrFun hh (x, x)
  simp only [pair, Function.iterate_add_apply] at eqs
  refine ⟨q, hq, fun x => ?_, fun x => ?_⟩
  · obtain ⟨r, hr⟩ := tile_front σ a hne q x
    obtain ⟨v, hv⟩ := tile_front σ a hne q (F^[q] x)
    have hh' : F^[q] (F^[q] x) = F^[q] x := congrArg Prod.fst (eqs x)
    change tile σ q (F^[q] x) = F^[q] (F^[q] x) :: v at hv
    rw [hh'] at hv
    exact ⟨_, r, v, hr, hv⟩
  · have ne (x : A) : reflected σ x ≠ [] := by simpa [reflected] using hne x
    obtain ⟨r, hr⟩ := tile_front (reflected σ) a ne q x
    obtain ⟨v, hv⟩ := tile_front (reflected σ) a ne q (G^[q] x)
    refine ⟨G^[q] x, r, v, ?_, ?_⟩
    · change tile (reflected σ) q x = G^[q] x :: r at hr
      rw [reverse_tile] at hr
      exact hr
    · have h' : G^[q] (G^[q] x) = G^[q] x := congrArg Prod.snd (eqs x)
      change tile (reflected σ) q (G^[q] x) = G^[q] (G^[q] x) :: v at hv
      rw [h'] at hv
      simpa only [reverse_tile, reflected] using hv

private lemma tile_power {A : Type} (σ : A → List A) (q k : ℕ) (x : A) :
    tile (tile σ q) k x = tile σ (q * k) x := by
  induction k with
  | zero => rfl
  | succ k ih => rw [tile_succ, ih, Nat.mul_succ, Nat.add_comm (q * k), tile_add]

private def cutValue {A : Type} (a : A) (n : ℕ) (l r : List A) (d : ℕ) : Fin n → A :=
  fun j => if j.val < d then l[d - 1 - j.val]?.getD a else r[j.val - d]?.getD a

private lemma cut_value_eq {A : Type} (a : A) (n : ℕ) (l r : List A) (i d : ℕ)
    (hd : d < n) (hc : i + d = l.length) : window a n (l ++ r) i =
      cutValue a n (l.reverse.take n) (r.take n) d := by
  funext j
  by_cases hj : j.val < d
  · have h₁ : i + j.val < l.length := by omega
    have h₂ : d - 1 - j.val < (l.reverse.take n).length := by simp; omega
    simp only [window, cutValue, ite_eq_left hj, List.getElem?_append_left h₁,
      List.getElem?_eq_getElem h₁, List.getElem?_eq_getElem h₂, List.getElem_take,
      List.getElem_reverse, Option.getD_some]
    congr 1
    omega
  · have h₁ : l.length ≤ i + j.val := by omega
    have h₂ : j.val - d < n := by omega
    simp [window, cutValue, hj, List.getElem?_append_right h₁, h₂,
      show i + j.val - l.length = j.val - d by omega]

private lemma quadratic_nat {A : Type} [Finite A] (T : A → List A) (a : A) (w : ℕ → A)
    (hne : ∀ x, T x ≠ []) (head : ∀ x, ∃ y r v, T x = y :: r ∧ T y = y :: v)
    (back : ∀ x, ∃ y r v, reflected T x = y :: r ∧ reflected T y = y :: v)
    (hp : ∀ k, tile T k a = List.ofFn (fun j : Fin (tile T k a).length => w j))
    (hl : Tendsto (fun k => (tile T k a).length) atTop atTop) :
    ∃ C : ℕ, ∀ n ≥ 2, wordFactorComplexity w n ≤ C * n ^ 2 := by
  classical
  let _ := Fintype.ofFinite A
  let D := Finset.univ.sup fun x => (T x).length
  have hD (x : A) : (T x).length ≤ D :=
    Finset.le_sup (f := fun z => (T z).length) (Finset.mem_univ x)
  have ne (x : A) : reflected T x ≠ [] := by simpa [reflected] using hne x
  refine ⟨2 * (Fintype.card A * (D + 1)), fun n hn => ?_⟩
  let dec (p : Fin (n + 1) × A × Fin (D + 1) × Fin n) :=
    let u := T p.2.1
    let t := p.2.2.1.val
    cutValue a n (((expand T p.1.val (u.take t)).reverse).take n)
      ((expand T p.1.val (u.drop t)).take n) p.2.2.2.val
  have cover (k : ℕ) : internalWindows a n (tile T k) ⊆ Set.range dec := by
    induction k with
    | zero =>
      rintro _ ⟨x, i, hi, _⟩
      change i + n ≤ 1 at hi
      omega
    | succ k ih =>
      rintro _ ⟨x, i, hi, rfl⟩
      have he : tile T (k + 1) x = (T x).flatMap (tile T k) := by rw [tile_add T k 1]; simp [tile]
      rw [he] at hi ⊢
      rcases split_at_cut a (tile T k) (by omega : 0 < n) (T x) i hi with h | ⟨t, ht, d, hd, hc⟩
      · exact ih h
      let u := (T x).take t
      let v := (T x).drop t
      have hab : (T x).flatMap (tile T k) = expand T k u ++ expand T k v := by
        simp [expand, u, v, ← List.flatMap_append]
      rw [hab, cut_value_eq a n (expand T k u) (expand T k v) i d hd hc]
      refine ⟨⟨⟨min k n, Nat.lt_succ_of_le (min_le_right _ _)⟩, x,
        ⟨t, by have := hD x; omega⟩, d, hd⟩, ?_⟩
      change cutValue a n ((expand T (min k n) u).reverse.take n)
        ((expand T (min k n) v).take n) d = _
      rw [take_expand_cap T hne head n k v]
      simp only [reverse_expand]
      rw [take_expand_cap (reflected T) ne back n k u.reverse]
  have h : InfiniteWord.factorSet w n ⊆ Set.range dec := by
    rintro _ ⟨i, rfl⟩
    obtain ⟨k, hk⟩ := eventually_atTop.1 (tendsto_atTop.1 hl (i + n))
    have hi := hk k le_rfl
    apply cover k
    refine ⟨a, i, hi, funext fun j => ?_⟩
    have ep := congrArg (fun u : List A => u[i + j.val]?) (hp k)
    have hidx : i + j.val < (tile T k a).length := by omega
    have ew : (tile T k a)[i + j.val]? = some (w (i + j.val)) := by
      simpa [List.getElem?_ofFn, hidx] using ep
    simp [window, ew]
  calc
    _ ≤ _ := Set.ncard_le_ncard h
    _ ≤ _ := range_card_bound dec
    _ ≤ _ := by
      simp only [Fintype.card_prod, Fintype.card_fin]
      calc
        _ ≤ (2 * n) * (Fintype.card A * ((D + 1) * n)) := Nat.mul_le_mul_right _ (by omega)
        _ = _ := by ring

private lemma quadratic_upper {A : Type} [Finite A] (σ : A → List A) (a : A) (w : ℕ → A)
    (hne : ∀ x, σ x ≠ [])
    (hp : ∀ k, tile σ k a = List.ofFn (fun j : Fin (tile σ k a).length => w j))
    (hl : Tendsto (fun k => (tile σ k a).length) atTop atTop) :
    (fun n => (wordFactorComplexity w n : ℝ)) =O[atTop] (fun n => (n : ℝ) ^ 2) := by
  classical
  let _ := Fintype.ofFinite A
  obtain ⟨q, hq, h₁, h₂⟩ := two_stable_heads σ a hne
  have ne (x : A) := List.length_pos_iff.mp (tile_pos σ hne q x)
  have htop : Tendsto (fun k => q * k) atTop atTop := tendsto_atTop.2 fun b =>
    (eventually_ge_atTop b).mono fun k hk => hk.trans (Nat.le_mul_of_pos_left _ hq)
  obtain ⟨C, hC⟩ := quadratic_nat (tile σ q) a w ne h₁ h₂ (fun k => by
    simp only [tile_power]; exact hp _)
    (by simpa only [tile_power, Function.comp_def] using hl.comp htop)
  apply IsBigO.of_bound (C : ℝ)
  filter_upwards [eventually_ge_atTop (2 : ℕ)] with n hn
  simp only [Real.norm_eq_abs, abs_pow, Nat.abs_cast]
  exact_mod_cast hC n hn

private abbrev BoundedTile {A : Type} (σ : A → List A) (x : A) :=
  ∃ C, ∀ k, (tile σ k x).length ≤ C

private lemma bounded_stabilize {A : Type} [Finite A] (σ : A → List A) :
    ∃ q : ℕ, 0 < q ∧ ∀ x, BoundedTile σ x → (tile σ q x).flatMap (tile σ q) = tile σ q x := by
  classical
  let S : Set (List A) := {u | ∃ x, BoundedTile σ x ∧ ∃ k, u = tile σ k x}
  have hb (x : A) : ∃ c, ∀ k, BoundedTile σ x → (tile σ k x).length ≤ c := by
    by_cases h : BoundedTile σ x
    · exact ⟨h.choose, fun k _ => h.choose_spec k⟩
    · exact ⟨0, fun _ hh => (h hh).elim⟩
  choose c hc using hb
  let _ := Fintype.ofFinite A
  have hs : S.Finite := (finite_words_of_length_bound S).2 ⟨Finset.univ.sup c, by
    rintro _ ⟨x, hx, k, rfl⟩; exact (hc x k hx).trans (Finset.le_sup (Finset.mem_univ x))⟩
  let _ := hs.fintype
  let F (u : S) : S := ⟨u.val.flatMap σ, by
    obtain ⟨x, hx, k, he⟩ := u.property
    exact ⟨x, hx, k + 1, by rw [he, tile_succ]⟩⟩
  have it (k : ℕ) (u : S) : (F^[k] u).val = (fun z : List A => z.flatMap σ)^[k] u.val := by
    induction k with
    | zero => rfl
    | succ k ih => simp only [Function.iterate_succ_apply', F, ih]
  obtain ⟨q, hq, h⟩ := idem_power F
  refine ⟨q, hq, fun x hx => ?_⟩
  let u : S := ⟨[x], x, hx, 0, rfl⟩
  have he := congrArg Subtype.val (congrFun h u)
  simp only [it] at he
  change tile σ (q + q) x = tile σ q x at he
  rwa [tile_add] at he

private lemma imageCut_one {A : Type} (T : A → List A) (w : ℕ → A) (i : ℕ) :
    imageCut T w (i + 1) = imageCut T w i + (T (w i)).length := by
  rw [imageCut_add]; simp [segment, List.ofFn_succ]

private lemma imageCut_bounds {A : Type} (T : A → List A) (w : ℕ → A)
    (hne : ∀ x, T x ≠ []) {D : ℕ} (hD : ∀ x, (T x).length ≤ D) {i j : ℕ} (h : i ≤ j) :
    imageCut T w i + (j - i) ≤ imageCut T w j ∧ imageCut T w j ≤ imageCut T w i + D * (j - i) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [imageCut_add, Nat.add_sub_cancel_left]
  have h₁ := length_flatMap_ge hne (segment w i d)
  have h₂ := length_flatMap_le hD (segment w i d)
  rw [segment_length] at h₁ h₂
  omega

private lemma list_map_stable {A : Type} (T : A → List A) (B : A → Prop)
    (hs : ∀ x, B x → (T x).flatMap T = T x) (u : List A) (hu : ∀ x ∈ u, B x) :
    (u.flatMap T).flatMap T = u.flatMap T := by
  rw [List.flatMap_assoc]
  exact List.flatMap_congr (fun x hx => hs x (hu x hx))

private lemma stable_segment {A : Type} (T : A → List A) (w : ℕ → A) (B : A → Prop)
    (hs : ∀ x, B x → (T x).flatMap T = T x)
    (image : ∀ i n, (segment w i n).flatMap T =
      segment w (imageCut T w i) ((segment w i n).flatMap T).length)
    (i m : ℕ) (hb : ∀ j < m, B (w (i + j))) :
    let u := (segment w i m).flatMap T
    segment w (imageCut T w (imageCut T w i)) u.length = segment w (imageCut T w i) u.length := by
  let u := (segment w i m).flatMap T
  have he : u.flatMap T = u := list_map_stable T B hs _ (by
    intro x hx; obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hx; exact hb j.val j.isLt)
  have hw : u = segment w (imageCut T w i) u.length := image i m
  have h := image (imageCut T w i) u.length
  rw [← hw, he] at h
  exact h.symm.trans hw

private lemma no_bounded_tail {A : Type} (T : A → List A) (w : ℕ → A) (B : A → Prop)
    (hne : ∀ x, T x ≠ []) (hstart : 2 ≤ (T (w 0)).length)
    (hs : ∀ x, B x → (T x).flatMap T = T x)
    (image : ∀ i n, (segment w i n).flatMap T =
      segment w (imageCut T w i) ((segment w i n).flatMap T).length)
    (haper : ¬ IsEventuallyPeriodic w) (N : ℕ) : ∃ j ≥ N, ¬B (w j) := by
  by_contra! h
  let c := imageCut T w
  have cg (i : ℕ) (hi : 1 ≤ i) : i < c i := by
    have h₀ : c 1 = (T (w 0)).length := by simp [c, imageCut, segment, List.ofFn_succ]
    have e := imageCut_add T w 1 (i - 1)
    change c (1 + (i - 1)) = c 1 + _ at e
    rw [Nat.add_sub_of_le hi] at e
    have g := length_flatMap_ge hne (segment w 1 (i - 1))
    rw [segment_length] at g
    omega
  let i := N + 1
  have ci := cg i (Nat.succ_pos N)
  have cci := cg (c i) (by omega)
  apply haper
  refine ⟨c (c i) - c i, c i, by omega, fun t ht => ?_⟩
  let m := t + 1
  have eqs := stable_segment T w B hs image i m (fun j _ => h (i + j) (by dsimp [i]; omega))
  have lo := length_flatMap_ge hne (segment w i m)
  rw [segment_length] at lo
  have ht' : t - c i < ((segment w i m).flatMap T).length := by
    change m ≤ ((segment w i m).flatMap T).length at lo
    exact lt_of_lt_of_le (show t - c i < m by dsimp [m]; omega) lo
  have e := segment_congr.mp eqs (t - c i) ht'
  change w (c (c i) + (t - c i)) = w (c i + (t - c i)) at e
  rwa [show c (c i) + (t - c i) = t + (c (c i) - c i) by omega, Nat.add_sub_of_le ht] at e

private def Gap {A : Type} (w : ℕ → A) (B : A → Prop) (p r : ℕ) : Prop :=
  p < r ∧ ¬B (w p) ∧ ¬B (w r) ∧ ∀ t, p < t → t < r → B (w t)

private lemma bracket_segment {A : Type} (w : ℕ → A) (B : A → Prop)
    (start : ¬B (w 0)) (hits : ∀ N, ∃ j ≥ N, ¬B (w j)) (i n : ℕ) (hn : 0 < n)
    (hb : ∀ t < n, B (w (i + t))) : ∃ p r, Gap w B p r ∧ p < i ∧ i + n ≤ r := by
  classical
  have lex : ∃ d, d ≤ i ∧ ¬ B (w (i - d)) := ⟨i, le_rfl, by simpa using start⟩
  have rex : ∃ d, ¬ B (w (i + n + d)) := by
    obtain ⟨j, hj, he⟩ := hits (i + n); exact ⟨j - (i + n), by rwa [Nat.add_sub_of_le hj]⟩
  let d := Nat.find lex
  let e := Nat.find rex
  obtain ⟨hd, hl⟩ := Nat.find_spec lex
  have hr := Nat.find_spec rex
  change d ≤ i at hd
  change ¬B (w (i - d)) at hl
  change ¬B (w (i + n + e)) at hr
  have hpi : i - d < i := by
    have hh := hb 0 hn; rw [Nat.add_zero] at hh
    by_contra! h; exact hl (by rwa [show i - d = i by omega])
  refine ⟨i - d, i + n + e, ⟨by omega, hl, hr, fun t ht hu => ?_⟩, hpi, by omega⟩
  by_cases hti : t < i
  · by_contra h
    have hf := Nat.find_min lex (m := i - t) (show i - t < d by omega)
    exact hf ⟨by omega, by rwa [show i - (i - t) = t by omega]⟩
  by_cases htn : t < i + n
  · simpa only [Nat.add_sub_of_le (show i ≤ t by omega)] using hb (t - i) (by omega)
  have hh := Nat.find_min rex (m := t - (i + n)) (show t - (i + n) < e by omega)
  simpa [Nat.add_sub_of_le (show i + n ≤ t by omega)] using hh

private lemma parent_classes {A : Type} [Finite A] (σ : A → List A) (hne : ∀ x, σ x ≠ [])
    (q : ℕ) (x : A) : BoundedTile σ x ↔ ∀ y ∈ tile σ q x, BoundedTile σ y := by
  classical
  constructor
  · rintro ⟨C, hC⟩ y hy
    refine ⟨C, fun n => ?_⟩
    have h := component_le_flatMap (tile σ n) _ hy
    rw [← tile_add] at h
    exact h.trans (hC _)
  · intro h
    have ex (y : A) : ∃ C, ∀ n, y ∈ tile σ q x → (tile σ n y).length ≤ C := by
      by_cases hy : y ∈ tile σ q x
      · obtain ⟨C, hC⟩ := h y hy; exact ⟨C, fun n _ => hC n⟩
      · exact ⟨0, fun _ hb => (hy hb).elim⟩
    choose c hc using ex
    let _ := Fintype.ofFinite A
    let C := Finset.univ.sup c
    have mono : Monotone fun n => (tile σ n x).length := monotone_nat_of_le_succ fun n => by
      rw [tile_succ]; exact length_flatMap_ge hne _
    refine ⟨C * (tile σ q x).length, fun n => (mono (Nat.le_add_right n q)).trans ?_⟩
    change (tile σ (n + q) x).length ≤ _
    rw [tile_add]
    let u := tile σ q x
    have aux (v : List A) (hv : ∀ y ∈ v, y ∈ u) : (v.flatMap (tile σ n)).length ≤ C * v.length := by
      induction v with
      | nil => simp
      | cons y v ih =>
        have hy := (hc y n (hv y (by simp))).trans (Finset.le_sup (Finset.mem_univ y) : c y ≤ C)
        have hh := ih (fun z hz => hv z (by simp [hz]))
        change (tile σ n y).length ≤ C at hy
        rw [List.flatMap_cons, List.length_append, List.length_cons, Nat.mul_succ]
        omega
    exact aux u fun _ hy => hy

private lemma gap_descent {A : Type} (w : ℕ → A) (T : A → List A) (B : A → Prop)
    (hne : ∀ x, T x ≠ []) {D : ℕ} (hD : ∀ x, (T x).length ≤ D)
    (cls : ∀ x, B x ↔ ∀ y ∈ T x, B y) (stable : ∀ x, B x → (T x).flatMap T = T x)
    (image : ∀ i n, (segment w i n).flatMap T =
      segment w (imageCut T w i) ((segment w i n).flatMap T).length)
    {p r N : ℕ} (gap : Gap w B p r) (hrN : r < imageCut T w N) :
    let c := imageCut T w
    c r - c (p + 1) ≤ D ^ 2 ∨ ∃ i j, Gap w B i j ∧ j < N ∧
      c r - c (p + 1) ≤ c j - c (i + 1) + 2 * D ^ 2 := by
  classical
  let c := imageCut T w
  have hz : c 0 = 0 := by simp [c, imageCut, segment]
  have cs (i) : c (i + 1) = c i + (T (w i)).length := imageCut_one _ _ _
  have inc (i) : c i < c (i + 1) := by rw [cs]; have := List.length_pos_iff.mpr (hne (w i)); omega
  have mono := strictMono_nat_of_lt_succ inc
  have cv (i) : T (w i) = segment w (c i) (T (w i)).length := by
    have hs : segment w i 1 = [w i] := by simp [segment, List.ofFn_succ]
    simpa only [hs, List.flatMap_singleton] using image i 1
  have mem (i t) (lt : c i ≤ t) (rt : t < c (i + 1)) : w t ∈ T (w i) := by
    rw [cv]; apply List.mem_ofFn.mpr
    exact ⟨⟨t - c i, by have := cs i; omega⟩, by simp [Nat.add_sub_of_le lt]⟩
  have exists_mark (i) (h : ¬B (w i)) : ∃ t, c i ≤ t ∧ t < c (i + 1) ∧ ¬B (w t) := by
    have hh := mt (cls (w i)).2 h
    push Not at hh
    obtain ⟨y, hy, hny⟩ := hh
    rw [cv] at hy
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hy
    exact ⟨c i + j.val, by omega, by have := cs i; omega, hny⟩
  obtain ⟨hp, hbp, hbr, interior⟩ := gap
  have locate (t : ℕ) : ∃ i, c i ≤ t ∧ t < c (i + 1) := by
    have ex : ∃ i, t < c i := ⟨t + 1, Nat.lt_of_succ_le (mono.id_le _)⟩
    let i := Nat.find ex
    have hi : t < c i := Nat.find_spec ex
    have h0 : i ≠ 0 := by intro h; rw [h, hz] at hi; omega
    refine ⟨i - 1, Nat.le_of_not_gt (Nat.find_min ex (show i - 1 < i by omega)), ?_⟩
    rwa [show i - 1 + 1 = i by omega]
  obtain ⟨i, hip, hpi⟩ := locate p
  obtain ⟨j, hjr, hrj⟩ := locate r
  have jN : j < N := mono.lt_iff_lt.mp (lt_of_le_of_lt hjr hrN)
  have ij : i ≤ j := by
    by_contra! h
    have hh : c (j + 1) ≤ c i := mono.monotone h
    omega
  have dist (k : ℕ) : c (c (k + 1)) ≤ c (c k) + D ^ 2 := by
    have h := (imageCut_bounds T w hne hD (inc k).le).2
    change c (c (k + 1)) ≤ c (c k) + D * (c (k + 1) - c k) at h
    rw [cs, Nat.add_sub_cancel_left] at h
    rw [cs, pow_two]
    exact h.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ (hD (w k))) _)
  have hlp : c (c i) ≤ c (p + 1) := mono.monotone (by omega)
  have hrp : c r ≤ c (c (j + 1)) := mono.monotone hrj.le
  have hdi := dist i
  have hdj := dist j
  rcases ij.eq_or_lt with rfl | hij
  · exact Or.inl (show c r - c (p + 1) ≤ D ^ 2 by omega)
  have bi := mt (fun hb => (cls _).1 hb _ (mem i p hip hpi)) hbp
  have bj := mt (fun hb => (cls _).1 hb _ (mem j r hjr hrj)) hbr
  have inter (k : ℕ) (hik : i < k) (hkj : k < j) : B (w k) := by
    by_contra h
    obtain ⟨t, ht, ht', hn⟩ := exists_mark k h
    have h₁ : c (i + 1) ≤ c k := mono.monotone hik
    have h₂ : c (k + 1) ≤ c j := mono.monotone hkj
    exact hn (interior t (by omega) (by omega))
  let m := j - (i + 1)
  have hjm : i + 1 + m = j := Nat.add_sub_of_le hij
  let u := segment w (i + 1) m
  let v := u.flatMap T
  have he : v.flatMap T = v := list_map_stable T B stable u (by
    intro x hx; obtain ⟨z, rfl⟩ := List.mem_ofFn.mp hx
    exact inter _ (by omega) (by have := z.isLt; dsimp [m] at this; omega))
  have ev : v = segment w (c (i + 1)) v.length := image _ _
  have h₁ : c j = c (i + 1) + v.length := by
    simpa only [hjm] using imageCut_add T w (i + 1) m
  have h₂ := imageCut_add T w (c (i + 1)) v.length
  change c (c (i + 1) + v.length) = c (c (i + 1)) + _ at h₂
  rw [← h₁, ← ev, he] at h₂
  exact Or.inr ⟨i, j, ⟨hij, bi, bj, inter⟩, jN, by
    change c r - c (p + 1) ≤ c j - c (i + 1) + 2 * D ^ 2
    omega⟩

private lemma dense_gap_weights {A : Type} (w : ℕ → A) (T : A → List A) (B : A → Prop)
    (hne : ∀ x, T x ≠ []) {D : ℕ} (hD : ∀ x, (T x).length ≤ D)
    (cls : ∀ x, B x ↔ ∀ y ∈ T x, B y) (stable : ∀ x, B x → (T x).flatMap T = T x)
    (image : ∀ i n, (segment w i n).flatMap T =
      segment w (imageCut T w i) ((segment w i n).flatMap T).length)
    (len : ℕ → ℕ) (lz : len 0 = 1) (ls : ∀ k, len (k + 1) = imageCut T w (len k))
    (hl : Tendsto len atTop atTop)
    (unb : ∀ z, ∃ p r, Gap w B p r ∧ z ≤ r - (p + 1)) (z : ℕ) :
    let c := imageCut T w
    ∃ p r, Gap w B p r ∧ z ≤ c r - c (p + 1) ∧ c r - c (p + 1) ≤ z + 2 * D ^ 2 := by
  classical
  let c := imageCut T w
  let Q (k : ℕ) := ∃ p r, Gap w B p r ∧ r < len k ∧ z ≤ c r - c (p + 1)
  obtain ⟨p, r, hg, hpr⟩ := unb z
  obtain ⟨k, hk⟩ := eventually_atTop.1 (tendsto_atTop.1 hl (r + 1))
  have hbd := (imageCut_bounds T w hne hD (show p + 1 ≤ r from hg.1)).1
  have ex : ∃ k, Q k := ⟨k, p, r, hg, hk k le_rfl, by change c (p + 1) + _ ≤ c r at hbd; omega⟩
  let k := Nat.find ex
  obtain ⟨p, r, gap, hr, hz⟩ := Nat.find_spec ex
  change r < len k at hr
  have kn : k ≠ 0 := by intro he; rw [he, lz] at hr; have := gap.1; omega
  let t := k - 1
  have kt : t + 1 = k := by dsimp [t]; omega
  have prev : ¬Q t := Nat.find_min ex (show t < k by dsimp [t]; omega)
  rw [← kt, ls] at hr
  refine ⟨p, r, gap, hz, ?_⟩
  rcases gap_descent w T B hne hD cls stable image gap hr with small | ⟨i, j, h, hj, hle⟩
  · omega
  · have hd : c j - c (i + 1) < z := by by_contra! hd; exact prev ⟨i, j, h, hj, hd⟩
    change c r - c (p + 1) ≤ c j - c (i + 1) + _ at hle
    change c r - c (p + 1) ≤ _
    omega

private lemma overlap_gaps {A : Type} {w : ℕ → A} {B : A → Prop} {p r i j : ℕ}
    (a : Gap w B p r) (b : Gap w B i j) (hp : p < j) (hi : i < r) : p = i ∧ r = j := by
  obtain ⟨hpr, hbp, hbr, ha⟩ := a
  obtain ⟨hij, hbi, hbj, hb⟩ := b
  constructor
  · rcases lt_trichotomy p i with h | h | h
    · exact (hbi (ha i h hi)).elim
    · exact h
    · exact (hbp (hb p h hp)).elim
  · rcases lt_trichotomy r j with h | h | h
    · exact (hbr (hb r hi h)).elim
    · exact h
    · exact (hbj (ha j hp h)).elim

private lemma encode_gaps {A : Type} [Finite A] (w : ℕ → A) (T : A → List A) (B : A → Prop)
    (m n : ℕ) (p r : Fin m → ℕ) (h : ∀ i, Gap w B (p i) (r i))
    (hp : ∀ i, m ≤ p i) (lo : ∀ i, p i + m ≤ r i) (hi : ∀ i, m + r i ≤ n + p i)
    (inj : Function.Injective (fun i => imageCut T w (r i) - imageCut T w (p i + 1))) :
    m ^ 2 ≤ wordFactorComplexity w n := by
  classical
  let S := InfiniteWord.factorSet w n
  let _ := (InfiniteWord.finite_factorSet w n).fintype
  let start (a : Fin m × Fin m) := p a.1 - a.2.val
  let key (a : Fin m × Fin m) : S := ⟨_, start a, rfl⟩
  have unique : Function.Injective key := by
    intro a b he
    have ef : InfiniteWord.factor w n (start a) = InfiniteWord.factor w n (start b) :=
      congrArg Subtype.val he
    have matchAt (t : ℕ) (ht : t < n) : w (start a + t) = w (start b + t) := congrFun ef ⟨t, ht⟩
    let l (a : Fin m × Fin m) := r a.1 - p a.1
    have bounds (z : Fin m × Fin m) : start z + z.2.val = p z.1 ∧
        start z + (z.2.val + l z) = r z.1 ∧ z.2.val + l z < n ∧ m ≤ l z := by
      dsimp [start, l]; have := hp z.1; have := lo z.1; have := hi z.1; omega
    have ha := bounds a
    have hb := bounds b
    let v t := w (start a + t)
    have ga : Gap v B a.2.val (a.2.val + l a) := by
      obtain ⟨g, x, y, bnd⟩ := h a.1
      exact ⟨by omega, by simpa only [v, ha.1] using x, by simpa only [v, ha.2.1] using y,
        fun t ht hu => bnd _ (by omega) (by omega)⟩
    have gb : Gap v B b.2.val (b.2.val + l b) := by
      obtain ⟨g, x, y, bnd⟩ := h b.1
      refine ⟨by omega, ?_, ?_, fun t ht hu => ?_⟩
      · simpa only [v, matchAt _ (by omega : b.2.val < n), hb.1] using x
      · simpa only [v, matchAt _ hb.2.2.1, hb.2.1] using y
      · change B (w (start a + t))
        rw [matchAt t (by omega)]
        exact bnd _ (by omega) (by omega)
    obtain ⟨ed, er⟩ := overlap_gaps ga gb (by omega) (by omega)
    let len := l a - 1
    have ea : p a.1 + 1 + len = r a.1 := by dsimp [len, l]; have := (h a.1).1; omega
    have eb : p b.1 + 1 + len = r b.1 := by dsimp [len]; omega
    have es : segment w (p a.1 + 1) len = segment w (p b.1 + 1) len := segment_congr.mpr <|
      fun t ht => by
        have e := matchAt (a.2.val + 1 + t) (by dsimp [len] at ht; omega)
        rwa [show start a + (a.2.val + 1 + t) = p a.1 + 1 + t by omega,
          show start b + (a.2.val + 1 + t) = p b.1 + 1 + t by omega] at e
    have him := congrArg (fun u : List A => (u.flatMap T).length) es
    have w₁ := imageCut_add T w (p a.1 + 1) len
    have w₂ := imageCut_add T w (p b.1 + 1) len
    rw [ea] at w₁
    rw [eb] at w₂
    exact Prod.ext (inj (by dsimp; omega)) (Fin.ext ed)
  have hcard := Fintype.card_le_of_injective key unique
  rw [Fintype.card_prod, Fintype.card_fin, ← Nat.card_eq_fintype_card] at hcard
  rw [pow_two]
  change m * m ≤ S.ncard
  exact hcard

private lemma quadratic_from_gaps {A : Type} [Finite A] (w : ℕ → A) (T : A → List A)
    (B : A → Prop) (hne : ∀ x, T x ≠ []) {D E : ℕ} (hD : ∀ x, (T x).length ≤ D)
    (rich : ∀ z, ∃ p r, Gap w B p r ∧ z ≤ imageCut T w r - imageCut T w (p + 1) ∧
      imageCut T w r - imageCut T w (p + 1) ≤ z + E) :
    (fun n : ℕ => (n : ℝ) ^ 2) =O[atTop] (fun n => (wordFactorComplexity w n : ℝ)) := by
  classical
  let L := E + 1
  let C := D + 3 * L + 4
  have hC : 0 < C := by dsimp [C]; omega
  apply IsBigO.of_bound ((2 * C : ℕ) ^ 2 : ℕ)
  filter_upwards [eventually_ge_atTop C] with n hn
  let m := n / C
  have hm : 1 ≤ m := (Nat.le_div_iff_mul_le hC).2 (by simpa using hn)
  have hmC : m * C ≤ n := Nat.div_mul_le_self n C
  have hnC : n < (m + 1) * C := (Nat.div_lt_iff_lt_mul hC).1 (Nat.lt_succ_self m)
  let z (j : ℕ) := D * m + 1 + j * L
  choose p r hg hlow hupp using fun j => rich (z j)
  let weight j := imageCut T w (r j) - imageCut T w (p j + 1)
  have strict : StrictMono weight := strictMono_nat_of_lt_succ fun j => by
    have h₁ := hupp j; have h₂ := hlow (j + 1)
    change weight j ≤ z j + E at h₁; change z (j + 1) ≤ weight (j + 1) at h₂
    dsimp [z, L] at h₁ h₂; rw [Nat.succ_mul] at h₂; omega
  have span (j) : p j + m ≤ r j := by
    have hh := (imageCut_bounds T w hne hD (show p j + 1 ≤ r j from (hg j).1)).2
    have hw := hlow j
    by_contra! h
    have hmul := Nat.mul_le_mul_left D (show r j - (p j + 1) ≤ m by omega)
    dsimp [z] at hw; omega
  have upper (j : ℕ) (hj : j < 2 * m) : m + r j ≤ n + p j := by
    have hh := (imageCut_bounds T w hne hD (show p j + 1 ≤ r j from (hg j).1)).1
    have hw := hupp j
    dsimp [z] at hw
    have hmul := Nat.mul_le_mul_right L hj.le
    have he : E ≤ m * L := (show E ≤ L by dsimp [L]; omega).trans (Nat.le_mul_of_pos_left L hm)
    have hg' := (hg j).1
    have hle : r j ≤ p j + 1 + (D * m + 1 + j * L + E) := by omega
    dsimp [C] at hmC
    nlinarith only [hle, hmul, he, hmC, hm]
  have pick (i : Fin m) : ∃ j, 2 * i.val ≤ j ∧ j < 2 * i.val + 2 ∧ m ≤ p j := by
    let j := 2 * i.val
    by_cases h : m ≤ p j
    · exact ⟨j, le_rfl, by omega, h⟩
    refine ⟨j + 1, by omega, by omega, ?_⟩
    by_contra! hh
    have a := span j; have b := span (j + 1)
    obtain ⟨ep, er⟩ := overlap_gaps (hg j) (hg (j + 1)) (by omega) (by omega)
    exact (strict (Nat.lt_succ_self j)).ne (by dsimp [weight]; rw [ep, er])
  choose idx hi hj hp using pick
  have inj : Function.Injective idx := by
    intro i j h
    have := hi i; have := hi j; have := hj i; have := hj j; apply Fin.ext; omega
  have hcnt := encode_gaps w T B m n (fun i => p (idx i)) (fun i => r (idx i))
    (fun i => hg _) hp (fun i => span _) (fun i => upper _ (by have := hj i; omega))
    (strict.injective.comp inj)
  have hnm : n ≤ (2 * C) * m := by nlinarith [Nat.le_mul_of_pos_left C hm]
  have hfinal : n ^ 2 ≤ (2 * C) ^ 2 * wordFactorComplexity w n := by
    calc
      _ ≤ ((2 * C) * m) ^ 2 := Nat.pow_le_pow_left hnm _
      _ = _ := mul_pow _ _ 2
      _ ≤ _ := Nat.mul_le_mul_left _ hcnt
  simp only [Real.norm_eq_abs, abs_pow, Nat.abs_cast]
  exact_mod_cast hfinal

private lemma quadratic_lower {A : Type} [Finite A] (σ : A → List A) (a : A) (w : ℕ → A)
    (hne : ∀ x, σ x ≠ [])
    (hp : ∀ k, tile σ k a = List.ofFn (fun j : Fin (tile σ k a).length => w j))
    (hl : Tendsto (fun k => (tile σ k a).length) atTop atTop) (ha : ¬ IsEventuallyPeriodic w)
    (hinf : Set.Infinite {v : List A | (∃ i, v = List.ofFn fun j : Fin v.length => w (i + j)) ∧
      ∀ x ∈ v, BoundedTile σ x}) :
    (fun n : ℕ => (n : ℝ) ^ 2) =O[atTop] (fun n => (wordFactorComplexity w n : ℝ)) := by
  classical
  obtain ⟨q, hq, stable⟩ := bounded_stabilize σ
  let T := tile σ q
  let B := BoundedTile σ
  have ne (x : A) := List.length_pos_iff.mp (tile_pos σ hne q x)
  have e0 : a = w 0 := by simpa [tile, List.ofFn_succ] using hp 0
  have nb : ¬B (w 0) := by
    rw [← e0]; rintro ⟨C, h⟩
    obtain ⟨k, hk⟩ := eventually_atTop.1 (tendsto_atTop.1 hl (C + 1))
    exact Nat.not_succ_le_self C ((hk k le_rfl).trans (h k))
  have top : Tendsto (fun k => q * k) atTop atTop := tendsto_atTop.2 fun b =>
    (eventually_ge_atTop b).mono fun k hk => hk.trans (Nat.le_mul_of_pos_left _ hq)
  let len k := (tile T k a).length
  have lim : Tendsto len atTop atTop := by
    simpa [len, T, tile_power, Function.comp_def] using hl.comp top
  have start : 2 ≤ (T (w 0)).length := by
    rw [← e0]; by_contra! h
    have e : T a = [a] := by
      have he := hp q
      have hpos := tile_pos σ hne q a
      have h1 : (tile σ q a).length = 1 := by change (tile σ q a).length < 2 at h; omega
      have es := congrArg (fun u : List A => u[0]?) he
      cases ht : T a with
      | nil => exact (ne a ht).elim
      | cons x xs =>
        change (T a).length = 1 at h1
        rw [ht, List.length_cons] at h1
        have hh : xs = [] := List.length_eq_zero_iff.mp (by omega)
        change (T a)[0]? = (List.ofFn fun j : Fin (T a).length => w j)[0]? at es
        have hhd : (T a)[0]? = some (w 0) := by
          simpa only [List.getElem?_ofFn, dite_eq_left (show 0 < (T a).length from hpos)] using es
        simpa [ht, hh, ← e0] using hhd
    have fixed (k : ℕ) : tile T k a = [a] := by
      induction k with | zero => rfl | succ k ih => rw [tile_succ, ih]; simpa using e
    obtain ⟨k, hk⟩ := eventually_atTop.1 (tendsto_atTop.1 lim 2)
    have ht := hk k le_rfl; simp [len, fixed] at ht
  have img := image_segment σ a w hp hl q
  have hit := no_bounded_tail T w B ne start stable img ha
  let _ := Fintype.ofFinite A
  let D := Finset.univ.sup fun x => (T x).length
  have hd (x : A) : (T x).length ≤ D :=
    Finset.le_sup (f := fun z => (T z).length) (Finset.mem_univ x)
  apply quadratic_from_gaps w T B ne hd (E := 2 * D ^ 2)
  apply dense_gap_weights w T B ne hd (parent_classes σ hne q) stable img len rfl _ lim
  · intro z
    have no := mt (finite_words_of_length_bound _).2 hinf
    push Not at no
    obtain ⟨u, ⟨⟨i, hi⟩, hu⟩, hz⟩ := no z
    have hm (t : ℕ) (ht : t < u.length) : B (w (i + t)) := by
      apply hu
      have e : (List.ofFn fun j : Fin u.length => w (i + j.val))[t]? = some (w (i + t)) := by
        simp [ht]
      rw [← hi] at e
      exact List.mem_of_getElem? e
    obtain ⟨p, r, h, hp', hr⟩ := bracket_segment w B nb hit i u.length (by omega) hm
    exact ⟨p, r, h, by omega⟩
  · intro k
    have he : tile T k a = segment w 0 (len k) := by
      simpa [T, tile_power, len, segment] using hp (q * k)
    change (tile T (k + 1) a).length = _
    rw [tile_succ, he]; rfl

private lemma scaled_flatMap {A : Type} (T : A → List A) (u : List A) (g C : ℝ)
    (h : ∀ x, g ≤ C * (T x).length) : g * u.length ≤ C * (u.flatMap T).length := by
  induction u with
  | nil => simp
  | cons x u ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_cons, Nat.cast_add, Nat.cast_one]
    linarith [h x]

private lemma uniform_growth_constants {A : Type} [Finite A] (σ : A → List A) {β : ℝ}
    (hb : 1 < β) (α : A → ℕ) (h : ∀ x, (fun k => ((tile σ k x).length : ℝ)) =Θ[atTop]
      (fun k => (k : ℝ) ^ α x * β ^ k)) : ∃ C : ℕ, 0 < C ∧ ∀ᶠ k in atTop, ∀ x,
      ((tile σ k x).length : ℝ) ≤ C * ((k : ℝ) ^ α x * β ^ k) ∧
      (k : ℝ) ^ α x * β ^ k ≤ C * (tile σ k x).length := by
  classical
  let _ := Fintype.ofFinite A
  have aux (x : A) : ∃ c : ℕ, ∀ᶠ k in atTop,
      ((tile σ k x).length : ℝ) ≤ c * ((k : ℝ) ^ α x * β ^ k) ∧
      (k : ℝ) ^ α x * β ^ k ≤ c * (tile σ k x).length := by
    obtain ⟨r, _, hr⟩ := (h x).isBigO.exists_pos
    obtain ⟨s, _, hs⟩ := (h x).symm.isBigO.exists_pos
    obtain ⟨c, hc⟩ := exists_nat_ge (max r s)
    refine ⟨c, ?_⟩
    filter_upwards [hr.bound, hs.bound] with k h₁ h₂
    have hβ := (zero_lt_one.trans hb).le
    simp only [Real.norm_eq_abs, Nat.abs_cast, abs_mul, abs_pow, abs_of_nonneg hβ] at h₁ h₂
    exact ⟨h₁.trans (mul_le_mul_of_nonneg_right ((le_max_left _ _).trans hc) (by positivity)),
      h₂.trans (mul_le_mul_of_nonneg_right ((le_max_right _ _).trans hc) (Nat.cast_nonneg _))⟩
  choose c hc using aux
  let C := Finset.univ.sup c + 1
  refine ⟨C, Nat.succ_pos _, Filter.eventually_all.mpr fun x => ?_⟩
  have hcx : (c x : ℝ) ≤ (C : ℝ) := by
    exact_mod_cast (Finset.le_sup (Finset.mem_univ x)).trans (Nat.le_succ _)
  filter_upwards [hc x] with k hk
  have hβ := (zero_lt_one.trans hb).le
  exact ⟨hk.1.trans (mul_le_mul_of_nonneg_right hcx (by positivity)),
    hk.2.trans (mul_le_mul_of_nonneg_right hcx (Nat.cast_nonneg _))⟩

private lemma zero_growth_degree {A : Type} [Finite A] (σ : A → List A) (a : A) {β : ℝ}
    (hb : 1 < β) (α : A → ℕ) (h : ∀ x, (fun k => ((tile σ k x).length : ℝ)) =Θ[atTop]
      (fun k => (k : ℝ) ^ α x * β ^ k)) : ∃ x, α x = 0 := by
  classical
  have ex : ∃ d, ∃ x, α x = d := ⟨α a, a, rfl⟩
  let d := Nat.find ex
  obtain ⟨x, hx⟩ := Nat.find_spec ex
  change α x = d at hx
  have hd y : d ≤ α y := Nat.find_min' ex ⟨y, rfl⟩
  refine ⟨x, ?_⟩
  rw [hx]
  by_contra! hz
  obtain ⟨C, hC, u⟩ := uniform_growth_constants σ hb α h
  obtain ⟨N, hu⟩ := eventually_atTop.1 u
  let k := N + C ^ 3 * 2 ^ d + 1
  have hk : N ≤ k := by dsimp [k]; omega
  have hk₁ : (1 : ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by dsimp [k]; omega)
  let g := (k : ℝ) ^ d * β ^ k
  have hb' : 0 < β := zero_lt_one.trans hb
  have hg : 0 < g := mul_pos (pow_pos (zero_lt_one.trans_le hk₁) _) (pow_pos hb' _)
  have low y : g ≤ C * (tile σ k y).length :=
    (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hk₁ (hd y)) (pow_nonneg hb'.le _)).trans
      (hu k hk y).2
  have sq : g * g ≤ (C : ℝ) ^ 2 * (tile σ (k + k) x).length := by
    have h₁ := mul_le_mul_of_nonneg_left (low x) hg.le
    have h₂ := mul_le_mul_of_nonneg_left (scaled_flatMap (tile σ k) (tile σ k x) g C low)
      (Nat.cast_nonneg C : (0 : ℝ) ≤ C)
    rw [← tile_add] at h₂
    linarith only [h₁, h₂]
  have up := (hu (k + k) (by omega) x).1
  rw [hx, Nat.cast_add, ← two_mul (k : ℝ), mul_pow, pow_add] at up
  have ub : (k : ℝ) ^ d * g * β ^ k ≤ (C : ℝ) ^ 3 * 2 ^ d * g * β ^ k := by
    have hh := sq.trans (mul_le_mul_of_nonneg_left up (sq_nonneg (C : ℝ)))
    dsimp [g] at hh ⊢; linarith only [hh]
  have hkpow : (k : ℝ) ≤ (k : ℝ) ^ d := by
    simpa only [pow_one] using pow_le_pow_right₀ hk₁ (show 1 ≤ d by omega)
  have bad := hkpow.trans (le_of_mul_le_mul_right (le_of_mul_le_mul_right ub (pow_pos hb' _)) hg)
  have bad' : k ≤ C ^ 3 * 2 ^ d := by exact_mod_cast bad
  dsimp [k] at bad'; omega

private lemma gap_transport {A : Type} {w : ℕ → A} {B : A → Prop} {n i j l r : ℕ}
    (h : InfiniteWord.factor w n i = InfiniteWord.factor w n j) (hr : r < n)
    (g : Gap w B (i + l) (i + r)) : Gap w B (j + l) (j + r) := by
  obtain ⟨hl, ha, hb, hg⟩ := g
  have e (t : ℕ) (ht : t < n) : w (i + t) = w (j + t) := congrFun h ⟨t, ht⟩
  refine ⟨by omega, (e l (by omega)) ▸ ha, (e r hr) ▸ hb, fun t ht hu => ?_⟩
  have he := e (t - j) (by omega)
  rw [Nat.add_sub_of_le (by omega : j ≤ t)] at he
  rw [← he]; exact hg _ (by omega) (by omega)

private lemma multiscale_count {A : Type} [Finite A] (w : ℕ → A) (B : A → Prop)
    (m n s H : ℕ) (p r R U : Fin s → ℕ) (cuts : Fin s → Fin H → ℕ)
    (gap : ∀ i, Gap w B (p i) (r i)) (left : ∀ i, m ≤ p i)
    (right : ∀ i, m + r i ≤ n + p i) (len : ∀ i, R i ≤ r i - (p i + 1))
    (sep : ∀ i j, i < j → U i < R j)
    (cap : ∀ i x y, p i - m ≤ x → y ≤ p i + n → Gap w B x y → y - (x + 1) ≤ U i)
    (cross : ∀ i x y, p i - m ≤ x → y ≤ p i + n → Gap w B x y → R i ≤ y - (x + 1) →
      ∃ k, x < cuts i k ∧ cuts i k ≤ y) : s * m ≤ wordFactorComplexity w n * H := by
  classical
  let start (a : Fin s × Fin m) := p a.1 - a.2.val
  let width (i : Fin s) := r i - p i
  let win (a : Fin s × Fin m) := InfiniteWord.factor w n (start a)
  have ends (a : Fin s × Fin m) : start a + a.2.val = p a.1 ∧
      start a + (a.2.val + width a.1) = r a.1 ∧ a.2.val + width a.1 < n ∧
      R a.1 ≤ width a.1 - 1 ∧ p a.1 - m ≤ start a ∧ start a ≤ p a.1 := by
    have := left a.1; have := right a.1; have := (gap a.1).1; have := len a.1
    dsimp [start, width]; omega
  have transfer (a b : Fin s × Fin m) (e : win a = win b) :
      Gap w B (start b + a.2.val) (start b + (a.2.val + width a.1)) := by
    apply gap_transport e (ends a).2.2.1
    rw [(ends a).1, (ends a).2.1]; exact gap _
  have bound (a b : Fin s × Fin m) (e : win a = win b) : R a.1 ≤ U b.1 := by
    have ha := ends a; have hb := ends b
    have hc := cap b.1 _ _ (by omega) (by omega) (transfer a b e)
    omega
  have level (a b : Fin s × Fin m) (e : win a = win b) : a.1 = b.1 := by
    rcases lt_trichotomy a.1 b.1 with h | h | h
    · exact ((sep _ _ h).not_ge (bound b a e.symm)).elim
    · exact h
    · exact ((sep _ _ h).not_ge (bound a b e)).elim
  let rep (v : Set.range win) := v.property.choose
  let ref (a : Fin s × Fin m) := rep ⟨win a, a, rfl⟩
  have same (a : Fin s × Fin m) : win a = win (ref a) := (Exists.choose_spec
    (show ∃ b, win b = win a from ⟨a, rfl⟩)).symm
  have mark (a : Fin s × Fin m) : ∃ k, start (ref a) + a.2.val < cuts (ref a).1 k ∧
      cuts (ref a).1 k ≤ start (ref a) + (a.2.val + width a.1) := by
    have ha := ends a; have hb := ends (ref a)
    apply cross _ _ _ (by omega) (by omega) (transfer a (ref a) (same a))
    rw [← level a (ref a) (same a)]; omega
  choose tag before after using mark
  let S := InfiniteWord.factorSet w n
  let _ := (InfiniteWord.finite_factorSet w n).fintype
  let key (a : Fin s × Fin m) : S × Fin H := (⟨win a, start a, rfl⟩, tag a)
  have inj : Function.Injective key := by
    intro a b e
    have ew : win a = win b := congrArg (fun z : S × Fin H => z.1.val) e
    have et : tag a = tag b := congrArg Prod.snd e
    have er : ref a = ref b := congrArg rep (Subtype.ext ew)
    have ga := transfer a (ref a) (same a)
    have gb := transfer b (ref b) (same b)
    have h₁ := before a; have h₂ := after a; have h₃ := before b; have h₄ := after b
    rw [er, et] at h₁ h₂
    rw [er] at ga
    have ov := overlap_gaps ga gb (by omega) (by omega)
    exact Prod.ext (level a b ew) (Fin.ext (by omega))
  have hc := Fintype.card_le_of_injective key inj
  rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, Fintype.card_fin,
    ← Nat.card_eq_fintype_card] at hc
  change s * m ≤ S.ncard * H
  exact hc

private abbrev Reaches {A : Type} (σ : A → List A) (x y : A) := ∃ k, y ∈ tile σ k x

private lemma reaches_trans {A : Type} {σ : A → List A} {x y z : A}
    (h : Reaches σ x y) (h' : Reaches σ y z) : Reaches σ x z := by
  obtain ⟨k, hk⟩ := h
  obtain ⟨j, hj⟩ := h'
  exact ⟨j + k, by rw [tile_add]; exact List.mem_flatMap.mpr ⟨y, hk, hj⟩⟩

private abbrev ExponentialCap {A : Type} (σ : A → List A) (β : ℝ) (x : A) :=
  ∃ C : ℝ, 0 < C ∧ ∀ n, ((tile σ n x).length : ℝ) ≤ C * β ^ n

private lemma descendant_comparison {A : Type} [Finite A] (σ : A → List A) (hne : ∀ x, σ x ≠ [])
    (x : A) : ∃ C : ℕ, 0 < C ∧ ∀ y, Reaches σ x y → ∀ k,
      (tile σ k y).length ≤ C * (tile σ k x).length := by
  classical
  let _ := Fintype.ofFinite A
  let Y := {y : A // Reaches σ x y}
  let a (y : Y) := y.property.choose
  let q := Finset.univ.sup a
  let C := Finset.univ.sup (fun z : A => (tile σ q z).length) + 1
  refine ⟨C, Nat.succ_pos _, fun y hy k => ?_⟩
  let z : Y := ⟨y, hy⟩
  have hc := component_le_flatMap (tile σ k) _ z.property.choose_spec
  change (tile σ k y).length ≤ ((tile σ (a z) x).flatMap (tile σ k)).length at hc
  rw [← tile_add] at hc
  have mon : Monotone (fun n => (tile σ n x).length) := monotone_nat_of_le_succ fun n => by
    rw [tile_succ]; exact length_flatMap_ge hne _
  have hq : a z ≤ q := Finset.le_sup (Finset.mem_univ z)
  have hb : (tile σ (k + a z) x).length ≤ (tile σ (q + k) x).length := mon (by omega)
  apply (hc.trans hb).trans
  rw [tile_add]
  apply length_flatMap_le
  intro b
  exact (Finset.le_sup (f := fun z : A => (tile σ q z).length) (Finset.mem_univ b)).trans
    (Nat.le_succ _)

private lemma flatMap_on_class {A : Type} (T : A → List A) {c : ℝ} (u : List A)
    (bound : ∀ y ∈ u, ((T y).length : ℝ) ≤ c) : ((u.flatMap T).length : ℝ) ≤ c * u.length := by
  induction u with
  | nil => simp
  | cons y u ih =>
    have hy := bound y (by simp)
    have hu := ih (fun z hz => bound z (by simp [hz]))
    simp only [List.flatMap_cons, List.length_append, Nat.cast_add, List.length_cons, Nat.cast_one]
    linarith

private lemma exponential_alternative {A : Type} [Finite A] (σ : A → List A)
    (hne : ∀ x, σ x ≠ []) {β : ℝ} (hb : 1 ≤ β) (x : A) (fast : ¬ ExponentialCap σ β x) :
    ∃ C : ℕ, 0 < C ∧ ∀ k > 0, β ^ k ≤ C * (tile σ k x).length := by
  classical
  obtain ⟨C, hC, hcmp⟩ := descendant_comparison σ hne x
  refine ⟨C, hC, fun k hk => ?_⟩
  by_contra! h
  have hb' : 0 < β := zero_lt_one.trans_le hb
  have hsmall y (hy : Reaches σ x y) : ((tile σ k y).length : ℝ) ≤ β ^ k :=
    (show ((tile σ k y).length : ℝ) ≤ C * (tile σ k x).length by
      exact_mod_cast hcmp y hy k).trans h.le
  have step (n : ℕ) : ((tile σ (k + n) x).length : ℝ) ≤ β ^ k * (tile σ n x).length := by
    rw [tile_add]
    exact flatMap_on_class _ _ (fun y hy => hsmall y ⟨n, hy⟩)
  have rep (j r : ℕ) : ((tile σ (k * j + r) x).length : ℝ) ≤ β ^ (k * j) * (tile σ r x).length := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [show k * (j + 1) + r = k + (k * j + r) by ring]
      apply (step _).trans
      have hh := mul_le_mul_of_nonneg_left ih (pow_nonneg hb'.le k)
      simpa only [← mul_assoc, ← pow_add, show k + k * j = k * (j + 1) by ring] using hh
  let U := (Finset.range k).sup (fun r => (tile σ r x).length) + 1
  apply fast
  refine ⟨U, Nat.cast_pos.mpr (Nat.succ_pos _), fun n => ?_⟩
  have hr := rep (n / k) (n % k)
  have he : k * (n / k) + n % k = n := by rw [Nat.add_comm, Nat.mod_add_div]
  rw [he] at hr
  have hle : (tile σ (n % k) x).length ≤ U :=
    (Finset.le_sup (f := fun r => (tile σ r x).length)
      (Finset.mem_range.mpr (Nat.mod_lt _ hk))).trans
      (Nat.le_succ _)
  have hpow := pow_le_pow_right₀ hb (show k * (n / k) ≤ n by omega)
  rw [mul_comm (U : ℝ)]
  exact hr.trans (mul_le_mul hpow (by exact_mod_cast hle) (Nat.cast_nonneg _) (pow_nonneg hb'.le _))

private lemma locate_increasing (c : ℕ → ℕ) (zero : c 0 = 0) (inc : StrictMono c) (t : ℕ) :
    ∃ i, c i ≤ t ∧ t < c (i + 1) := by
  classical
  have ex : ∃ i, t < c i := ⟨t + 1, Nat.lt_of_succ_le (inc.id_le _)⟩
  let i := Nat.find ex
  have hi : t < c i := Nat.find_spec ex
  have hi₀ : i ≠ 0 := by intro h; rw [h, zero] at hi; omega
  refine ⟨i - 1, Nat.le_of_not_gt (Nat.find_min ex (show i - 1 < i by omega)), ?_⟩
  rwa [show i - 1 + 1 = i by omega]

private structure SlowGrid {A : Type} (w : ℕ → A) (B : A → Prop) where
  cut : ℕ → ℕ → ℕ
  size : ℕ → ℕ
  degree : ℕ
  start : ∀ k, cut k 0 = 0
  strict : ∀ k, StrictMono (cut k)
  base : ∀ i, cut 0 i = i
  compose : ∀ k l i, cut (k + l) i = cut k (cut l i)
  step : ∀ i, cut 1 (i + 1) ≤ cut 1 i + degree
  slow : ∀ k i, B (w i) → cut k (i + 1) ≤ cut k i + size k
  fast : ∀ i, ¬B (w i) ↔ ∃ t, cut 1 i ≤ t ∧ t < cut 1 (i + 1) ∧ ¬B (w t)
  double : ∀ k, 2 * size k ≤ size (k + 1)

private lemma SlowGrid.slow_sum {A : Type} {w : ℕ → A} {B : A → Prop} (g : SlowGrid w B)
    (k : ℕ) {p r : ℕ} (h : p ≤ r) (hs : ∀ t, p ≤ t → t < r → B (w t)) :
    g.cut k r ≤ g.cut k p + (r - p) * g.size k := by
  induction r, h using Nat.le_induction with
  | base => simp
  | succ r hr ih =>
    have hh := ih (fun t ht ht' => hs t ht (by omega))
    have e := g.slow k r (hs r hr (by omega))
    rw [show r + 1 - p = (r - p) + 1 by omega, Nat.succ_mul]
    omega

private lemma SlowGrid.coarse_bound {A : Type} {w : ℕ → A} {B : A → Prop} (g : SlowGrid w B)
    (t k l h p r : ℕ) (hl : g.cut t l ≤ p) (hr : r < g.cut t h) (gap : Gap w B p r) :
    g.cut k r - g.cut k (p + 1) + 2 * g.degree * g.size k ≤
      ((h - l) + 2 * g.degree) * g.size (k + t) := by
  have sm : Monotone g.size := monotone_nat_of_le_succ (fun i => by have := g.double i; omega)
  induction t generalizing k p r with
  | zero =>
    simp only [g.base, Nat.add_zero] at hl hr ⊢
    have hs := g.slow_sum k (show p + 1 ≤ r from gap.1) (fun j hj hj' => gap.2.2.2 j hj hj')
    have hh := Nat.mul_le_mul_right (g.size k) (show r - (p + 1) ≤ h - l by omega)
    rw [Nat.add_mul]; omega
  | succ t ih =>
    let c := g.cut 1
    let W := g.cut k
    let D := g.degree
    let R := g.size k
    have hm : StrictMono c := g.strict 1
    have hwm : Monotone W := (g.strict k).monotone
    have hsucc (j) : g.cut (t + 1) j = c (g.cut t j) := by rw [Nat.add_comm, g.compose]
    rw [hsucc] at hl hr
    obtain ⟨i, hip, hpi⟩ := locate_increasing c (g.start _) hm p
    obtain ⟨j, hjr, hrj⟩ := locate_increasing c (g.start _) hm r
    have hpr := gap.1
    have ij : i ≤ j := by
      by_contra! h
      have hc : c (j + 1) ≤ c i := hm.monotone h
      omega
    have gi := (g.fast i).2 ⟨p, hip, hpi, gap.2.1⟩
    have gj := (g.fast j).2 ⟨r, hjr, hrj, gap.2.2.1⟩
    have hdi : c (i + 1) ≤ c i + D := g.step i
    have hdj : c (j + 1) ≤ c j + D := g.step j
    have hd : 2 * R ≤ g.size (k + 1) := g.double k
    change W r - W (p + 1) + 2 * D * R ≤ (h - l + 2 * D) * g.size (k + (t + 1))
    rcases ij.eq_or_lt with rfl | hij
    · have hs := g.slow_sum k hpr (fun z hz hz' => gap.2.2.2 z hz hz')
      change W r ≤ W (p + 1) + (r - (p + 1)) * R at hs
      have hh := Nat.mul_le_mul_right R (show r - (p + 1) ≤ D by omega)
      have dbl : 2 * R ≤ g.size (k + (t + 1)) := hd.trans (sm (by omega))
      have ub := Nat.mul_le_mul (show 2 * D ≤ h - l + 2 * D by omega) dbl
      have : W r - W (p + 1) ≤ D * R := by omega
      nlinarith only [this, ub, Nat.zero_le (D * R)]
    · have cIJ : c (i + 1) ≤ c j := hm.monotone hij
      have pa : Gap w B i j := ⟨hij, gi, gj, fun b hib hbj => by
        by_contra hn
        obtain ⟨z, hz, hz', hbad⟩ := (g.fast b).1 hn
        change c b ≤ z at hz
        change z < c (b + 1) at hz'
        have h₁ : c (i + 1) ≤ c b := hm.monotone hib
        have h₂ : c (b + 1) ≤ c j := hm.monotone hbj
        exact hbad (gap.2.2.2 _ (by omega) (by omega))⟩
      have sli : g.cut t l ≤ i := by
        have hi : c (g.cut t l) < c (i + 1) := hl.trans_lt hpi
        exact Nat.le_of_lt_succ (hm.lt_iff_lt.mp hi)
      have sjh : j < g.cut t h := hm.lt_iff_lt.mp (hjr.trans_lt hr)
      have prev := ih (k + 1) i j sli sjh pa
      rw [g.compose k 1 j, g.compose k 1 (i + 1)] at prev
      change W (c j) - W (c (i + 1)) + 2 * D * g.size (k + 1) ≤ _ at prev
      have le₁ := g.slow_sum k (show p + 1 ≤ c (i + 1) by omega)
        (fun z hz hz' => gap.2.2.2 _ hz (by omega))
      have le₂ := g.slow_sum k hjr (fun z hz hz' => gap.2.2.2 _ (by omega) hz')
      change W (c (i + 1)) ≤ W (p + 1) + (c (i + 1) - (p + 1)) * R at le₁
      change W r ≤ W (c j) + (r - c j) * R at le₂
      have b₁ := Nat.mul_le_mul_right R (show c (i + 1) - (p + 1) ≤ D by omega)
      have b₂ := Nat.mul_le_mul_right R (show r - c j ≤ D by omega)
      have hww := hwm cIJ
      have join : W r - W (p + 1) ≤ (W (c j) - W (c (i + 1))) + 2 * (D * R) := by omega
      have add := Nat.mul_le_mul_left (2 * D) hd
      have e : k + (t + 1) = (k + 1) + t := by omega
      rw [e]
      nlinarith only [prev, join, add]

private lemma SlowGrid.late_fast {A : Type} {w : ℕ → A} {B : A → Prop} (g : SlowGrid w B)
    (hz : 0 < g.size 0) (p : ℕ)
    (large : ∀ C, ∃ k, C * g.size k < g.cut k (p + 1) - g.cut k p) (N : ℕ) :
    ∃ i ≥ N, ¬B (w i) := by
  by_contra! h
  let L := N + p + 1
  let D := L + g.cut 1 L
  have upper (k : ℕ) : g.cut k L ≤ D * g.size k := by
    induction k with
    | zero =>
      rw [g.base]
      exact (show L ≤ D by dsimp [D]; omega).trans (Nat.le_mul_of_pos_right D hz)
    | succ k ih =>
      rw [g.compose k 1]
      have hL : L ≤ g.cut 1 L := (g.strict 1).id_le L
      have e := g.slow_sum k hL (fun j hj _ => h j (by dsimp [L] at hj; omega))
      have hd := Nat.mul_le_mul_right (g.size k) (show g.cut 1 L - L ≤ D by dsimp [D]; omega)
      have hh := Nat.mul_le_mul_left D (g.double k)
      rw [← Nat.mul_assoc, Nat.mul_comm D 2, Nat.mul_assoc] at hh
      omega
  obtain ⟨k, hk⟩ := large D
  have hp := (g.strict k).monotone (show p + 1 ≤ L by dsimp [L]; omega)
  have := upper k
  omega

private lemma SlowGrid.internal_cross {A : Type} {w : ℕ → A} {B : A → Prop} (g : SlowGrid w B)
    (k p r l h : ℕ) (hl : g.cut k l ≤ p) (hr : r < g.cut k h) (hg : Gap w B p r)
    (long : (1 + 2 * g.degree) * g.size k < r - (p + 1)) :
    ∃ j, l < j ∧ j ≤ h ∧ p < g.cut k j ∧ g.cut k j ≤ r := by
  obtain ⟨i, hi, hi'⟩ := locate_increasing _ (g.start k) (g.strict k) p
  have hli : l ≤ i := Nat.le_of_lt_succ ((g.strict k).lt_iff_lt.mp (hl.trans_lt hi'))
  by_cases hri : r < g.cut k (i + 1)
  · have hb := g.coarse_bound k 0 i (i + 1) p r hi hri hg
    simp only [g.base, Nat.zero_add, Nat.add_sub_cancel_left] at hb
    omega
  · exact ⟨i + 1, by omega, ((g.strict k).lt_iff_lt.mp (lt_of_le_of_lt (by omega) hr)).le,
      hi', by omega⟩

private lemma SlowGrid.marked_tile {A : Type} {w : ℕ → A} {B : A → Prop} (g : SlowGrid w B)
    (k i : ℕ) : ¬B (w i) ↔ ∃ j, g.cut k i ≤ j ∧ j < g.cut k (i + 1) ∧ ¬B (w j) := by
  induction k generalizing i with
  | zero =>
    simp only [g.base]
    exact ⟨fun h => ⟨i, le_rfl, Nat.lt_succ_self _, h⟩, fun ⟨j, hj, hj', h⟩ => by
      rwa [show j = i by omega] at h⟩
  | succ k ih =>
    rw [g.compose, g.compose, g.fast i]
    constructor
    · rintro ⟨j, hj, hj', h⟩
      obtain ⟨t, ht, ht', hg⟩ := (ih j).1 h
      exact ⟨t, ((g.strict k).monotone hj).trans ht,
        ht'.trans_le ((g.strict k).monotone (Nat.succ_le_of_lt hj')), hg⟩
    · rintro ⟨t, ht, ht', hg⟩
      obtain ⟨j, hj, hj'⟩ := locate_increasing _ (g.start k) (g.strict k) t
      exact ⟨j, Nat.le_of_lt_succ ((g.strict k).lt_iff_lt.mp (ht.trans_lt hj')),
        (g.strict k).lt_iff_lt.mp (hj.trans_lt ht'), (ih j).2 ⟨t, hj, hj', hg⟩⟩

private lemma SlowGrid.step_bound {A : Type} {w : ℕ → A} {B : A → Prop} (g : SlowGrid w B)
    (k l n : ℕ) : g.cut k (l + n) ≤ g.cut k l + g.degree ^ k * n := by
  have step (l n : ℕ) : g.cut 1 (l + n) ≤ g.cut 1 l + g.degree * n := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.mul_succ, ← Nat.add_assoc l n 1]
      have := g.step (l + n); omega
  induction k with
  | zero => simp [g.base]
  | succ k ih =>
    rw [show k + 1 = 1 + k by omega, g.compose, g.compose, pow_add, pow_one]
    have hm := (g.strict k).monotone (show l ≤ l + n by omega)
    have h := step (g.cut k l) (g.cut k (l + n) - g.cut k l)
    rw [Nat.add_sub_of_le hm] at h
    have h' := Nat.mul_le_mul_left g.degree
      (show g.cut k (l + n) - g.cut k l ≤ g.degree ^ k * n by omega)
    rw [Nat.mul_assoc]; omega

private lemma SlowGrid.at_scale {A : Type} {w : ℕ → A} {B : A → Prop} (g : SlowGrid w B)
    (s0 : ¬ B (w 0)) (hits : ∀ N, ∃ j ≥ N, ¬B (w j)) (l u h m n k t M : ℕ)
    (lu : l < u) (uh : u < h) (width : h + 1 ≤ l + M) (fl : ¬B (w l)) (fh : ¬B (w h))
    (su : B (w u)) (big : g.size k = g.cut k (u + 1) - g.cut k u)
    (longl : 2 * n ≤ g.cut k (l + 1) - g.cut k l)
    (longr : n ≤ g.cut k (h + 1) - g.cut k h)
    (short : (M + 2 * g.degree) * g.size k + m + 2 ≤ n) (ht : t ≤ k)
    (coarse : (1 + 2 * g.degree) * g.size (k - t) < g.size k) :
    ∃ (p r : ℕ) (cuts : Fin (g.degree ^ t * M + 1) → ℕ), Gap w B p r ∧ m ≤ p ∧
      m + r ≤ n + p ∧ g.size k ≤ r - (p + 1) ∧
      (∀ x y, p - m ≤ x → y ≤ p + n → Gap w B x y → y - (x + 1) ≤ (M + 2 * g.degree) * g.size k) ∧
      ∀ x y, p - m ≤ x → y ≤ p + n → Gap w B x y → g.size k ≤ y - (x + 1) →
        ∃ j, x < cuts j ∧ cuts j ≤ y := by
  obtain ⟨a, ha, ha', hfa⟩ := (g.marked_tile k l).1 fl
  obtain ⟨b, hb, hb', hfb⟩ := (g.marked_tile k h).1 fh
  have uc : g.cut k u < g.cut k (u + 1) := g.strict k (Nat.lt_succ_self u)
  have sizepos : 0 < g.size k := by rw [big]; omega
  have interior (d : ℕ) (hd : d < g.size k) : B (w (g.cut k u + d)) := by
    by_contra hn
    exact ((g.marked_tile k u).2 ⟨_, by omega, by omega, hn⟩) su
  obtain ⟨p, r, hg, hp, hr⟩ := bracket_segment w B s0 hits (g.cut k u) (g.size k) sizepos interior
  have lau : g.cut k (l + 1) ≤ g.cut k u := (g.strict k).monotone lu
  have uah : g.cut k (u + 1) ≤ g.cut k h := (g.strict k).monotone uh
  have hlp : a ≤ p := by by_contra! e; exact hfa (hg.2.2.2 a e (by omega))
  have hrb : r ≤ b := by by_contra! e; exact hfb (hg.2.2.2 b (by omega) e)
  have leM := Nat.mul_le_mul_right (g.size k)
    (show h + 1 - l + 2 * g.degree ≤ M + 2 * g.degree by omega)
  have bound (x y) (hx : g.cut k l ≤ x) (hy : y < g.cut k (h + 1)) (gap : Gap w B x y) :
      y - (x + 1) ≤ (M + 2 * g.degree) * g.size k := by
    have he := g.coarse_bound k 0 l (h + 1) x y hx hy gap
    simp only [g.base, Nat.zero_add] at he
    omega
  have hlen := bound p r (by omega) (by omega) hg
  have hpr := hg.1
  have lp : g.cut k l + m ≤ p := by omega
  have rp : p + n < g.cut k (h + 1) := by omega
  let L := g.cut t l
  let cuts (j : Fin (g.degree ^ t * M + 1)) := g.cut (k - t) (L + j.val)
  refine ⟨p, r, cuts, hg, by omega, by omega, by omega,
    fun x y hx hy => bound x y (by omega) (by omega), ?_⟩
  intro x y hx hy gap gl
  have eq (z : ℕ) : g.cut k z = g.cut (k - t) (g.cut t z) := by
    rw [← g.compose, Nat.sub_add_cancel ht]
  have cx : g.cut (k - t) L ≤ x := by change g.cut (k - t) (g.cut t l) ≤ x; rw [← eq]; omega
  have cy : y < g.cut (k - t) (g.cut t (h + 1)) := by rw [← eq]; omega
  obtain ⟨j, hj, hj', ha, hb⟩ :=
    g.internal_cross _ x y L (g.cut t (h + 1)) cx cy gap (coarse.trans_le gl)
  have hw := g.step_bound t l M
  have mw := (g.strict t).monotone width
  have bj : j - L ≤ g.degree ^ t * M := by dsimp [L] at hj ⊢; omega
  exact ⟨⟨j - L, Nat.lt_succ_of_le bj⟩, by simpa [cuts, Nat.add_sub_of_le hj.le] using ha,
    by simpa [cuts, Nat.add_sub_of_le hj.le] using hb⟩

private lemma substitution_grid {A : Type} [Finite A] (σ : A → List A) (a : A) (w : ℕ → A)
    (hne : ∀ x, σ x ≠ []) (dbl : ∀ x, 2 ≤ (σ x).length)
    (hp : ∀ k, tile σ k a = List.ofFn (fun j : Fin (tile σ k a).length => w j))
    (hl : Tendsto (fun k => (tile σ k a).length) atTop atTop) (B : A → Prop)
    (cls : ∀ x, B x ↔ ∀ y ∈ σ x, B y) (slow : ∃ x, B x) :
    ∃ g : SlowGrid w B, (∀ k i, g.cut k i = imageCut (tile σ k) w i) ∧
      ∀ k, ∃ x, B x ∧ g.size k = (tile σ k x).length := by
  classical
  let _ := Fintype.ofFinite A
  let S := {x // B x}
  let R (k : ℕ) := Finset.univ.sup (fun x : S => (tile σ k x.val).length)
  have leR (k : ℕ) (x : S) : (tile σ k x.val).length ≤ R k :=
    Finset.le_sup (f := fun y : S => (tile σ k y.val).length) (Finset.mem_univ x)
  have mx (k : ℕ) : ∃ x : S, R k = (tile σ k x.val).length := by
    by_contra! h
    obtain ⟨y, hy⟩ := slow
    let z : S := ⟨y, hy⟩
    have hz := (tile_pos σ hne k y).trans_le (leR k z)
    have bad : R k ≤ R k - 1 := Finset.sup_le (fun x _ => by have := leR k x; have := h x; omega)
    omega
  let cut k := imageCut (tile σ k) w
  let D := Finset.univ.sup (fun x : A => (σ x).length)
  have comp (k l i : ℕ) : cut (k + l) i = cut k (cut l i) := by
    have e := image_prefix σ a w hp hl l i
    change ((segment w 0 i).flatMap (tile σ (k + l))).length =
      ((segment w 0 (cut l i)).flatMap (tile σ k)).length
    rw [← e, List.flatMap_assoc]
    exact congrArg (fun T => ((segment w 0 i).flatMap T).length) (funext (tile_add σ k l))
  let g : SlowGrid w B := {
    cut := cut, size := R, degree := D
    start := fun k => by simp [cut, imageCut, segment]
    strict := fun k => strictMono_nat_of_lt_succ fun i => by
      change cut k i < imageCut (tile σ k) w (i + 1)
      rw [imageCut_one]; exact Nat.lt_add_of_pos_right (tile_pos σ hne k _)
    base := fun i => by
      change ((segment w 0 i).flatMap (tile σ 0)).length = i
      rw [← tile_flatMap]; exact segment_length w 0 i
    compose := comp
    step := fun i => by
      change imageCut (tile σ 1) w (i + 1) ≤ _
      rw [imageCut_one]; apply Nat.add_le_add_left
      simpa [tile] using (Finset.le_sup (f := fun z : A => (σ z).length) (Finset.mem_univ (w i)))
    slow := fun k i hi => by
      rw [show cut k (i + 1) = _ from imageCut_one _ _ i]
      exact Nat.add_le_add_left (leR k ⟨_, hi⟩) _
    fast := fun i => by
      have eq₁ : tile σ 1 = σ := by funext x; simp [tile]
      have one : segment w i 1 = [w i] := by simp [segment, List.ofFn_succ]
      have he := image_segment σ a w hp hl 1 i 1
      simp only [eq₁, one, List.flatMap_singleton] at he
      have cs : cut 1 (i + 1) = cut 1 i + (σ (w i)).length := by
        have e : cut 1 = imageCut σ w := congrArg (fun T => imageCut T w) eq₁
        rw [e, imageCut_one]
      rw [cls, cs]; push Not
      constructor
      · rintro ⟨y, hy, hn⟩
        rw [he] at hy; obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hy
        exact ⟨cut 1 i + j.val, by omega, by omega, by simpa only [cut, eq₁] using hn⟩
      · rintro ⟨j, h₁, h₂, h⟩
        refine ⟨w j, ?_, h⟩
        have hi : j - cut 1 i < (σ (w i)).length := by omega
        rw [he]; apply List.mem_ofFn.mpr
        have hcut : imageCut σ w i = cut 1 i := by simp only [cut, eq₁]
        exact ⟨⟨j - cut 1 i, hi⟩, by
          change w (imageCut σ w i + (j - cut 1 i)) = w j
          rw [hcut, Nat.add_sub_of_le h₁]⟩
    double := fun k => by
      obtain ⟨x, hx⟩ := mx k
      rw [hx]; apply le_trans _ (leR (k + 1) x)
      rw [tile_succ]; exact length_flatMap_lower _ dbl _ }
  refine ⟨g, fun _ _ => rfl, fun k => ?_⟩
  obtain ⟨x, hx⟩ := mx k; exact ⟨x.val, x.property, hx⟩

private lemma SlowGrid.count_scales {A : Type} [Finite A] {w : ℕ → A} {B : A → Prop}
    (g : SlowGrid w B) (s0 : ¬ B (w 0)) (hits : ∀ N, ∃ j ≥ N, ¬B (w j))
    (M : ℕ) (seeds : ∀ k, ∃ l u h, l < u ∧ u < h ∧ h + 1 ≤ l + M ∧
      ¬B (w l) ∧ ¬B (w h) ∧ B (w u) ∧ g.size k = g.cut k (u + 1) - g.cut k u)
    (n m s t : ℕ) (level : Fin s → ℕ)
    (large : ∀ i j, ¬B (w j) → 2 * n ≤ g.cut (level i) (j + 1) - g.cut (level i) j)
    (small : ∀ i, (M + 2 * g.degree) * g.size (level i) + m + 2 ≤ n)
    (ht : ∀ i, t ≤ level i)
    (coarse : ∀ i, (1 + 2 * g.degree) * g.size (level i - t) < g.size (level i))
    (sep : ∀ i j, i < j → (M + 2 * g.degree) * g.size (level i) < g.size (level j)) :
    s * m ≤ wordFactorComplexity w n * (g.degree ^ t * M + 1) := by
  choose l u h lu uh width fl fh su big using fun i => seeds (level i)
  choose p r cuts gap left right len cap cross using fun i =>
    g.at_scale s0 hits (l i) (u i) (h i) m n (level i) t M (lu i) (uh i) (width i)
      (fl i) (fh i) (su i) (big i) (large i _ (fl i))
      ((show n ≤ 2 * n by omega).trans (large i _ (fh i))) (small i) (ht i) (coarse i)
  exact multiscale_count w B m n s _ p r _ _ cuts gap left right len sep cap cross

private lemma finite_seeds {A : Type} [Finite A] {w : ℕ → A} {B : A → Prop} (g : SlowGrid w B)
    (s0 : ¬B (w 0)) (hits : ∀ N, ∃ j ≥ N, ¬B (w j)) (occ : ∀ x, ∃ i, w i = x)
    (attain : ∀ k, ∃ x, B x ∧ ∀ i, w i = x → g.size k = g.cut k (i + 1) - g.cut k i) :
    ∃ M, ∀ k, ∃ l u h, l < u ∧ u < h ∧ h + 1 ≤ l + M ∧
      ¬B (w l) ∧ ¬B (w h) ∧ B (w u) ∧ g.size k = g.cut k (u + 1) - g.cut k u := by
  classical
  let _ := Fintype.ofFinite A
  choose u hu using occ
  choose h hh hf using fun x => hits (u x + 1)
  let M := Finset.univ.sup h + 1
  refine ⟨M, fun k => ?_⟩
  obtain ⟨x, hx, he⟩ := attain k
  have bx : B (w (u x)) := by rw [hu]; exact hx
  have hux : 0 < u x := by by_contra! e; exact s0 (by rwa [show u x = 0 by omega] at bx)
  have hm : h x ≤ Finset.univ.sup h := Finset.le_sup (Finset.mem_univ x)
  exact ⟨0, u x, h x, hux, hh x, by dsimp [M]; omega, s0, hf x, bx, he _ (hu x)⟩

private lemma eventually_cap {A : Type} (σ : A → List A) {b : ℝ} (hb : 1 ≤ b)
    (x : A) {C : ℝ} (h : ∀ᶠ k : ℕ in atTop, ((tile σ k x).length : ℝ) ≤ C * b ^ k) :
    ExponentialCap σ b x := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 h
  let U := (Finset.range N).sup (fun k => (tile σ k x).length) + 1
  refine ⟨max C U, (Nat.cast_pos.mpr (Nat.succ_pos _) : (0 : ℝ) < U).trans_le (le_max_right ..),
    fun k => ?_⟩
  by_cases hk : N ≤ k
  · exact (hN k hk).trans (mul_le_mul_of_nonneg_right (le_max_left ..) (pow_nonneg (by linarith) _))
  have hU : (tile σ k x).length ≤ U := (Finset.le_sup (f := fun j => (tile σ j x).length)
    (Finset.mem_range.mpr (by omega : k < N))).trans (Nat.le_succ _)
  exact (show ((tile σ k x).length : ℝ) ≤ U by exact_mod_cast hU).trans
    ((le_max_right C (U : ℝ)).trans (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hb)))

private lemma cap_constants {A : Type} [Finite A] (σ : A → List A) {b : ℝ} (hb : 1 ≤ b) :
    ∃ C : ℕ, 0 < C ∧ ∀ x, ExponentialCap σ b x → ∀ k, ((tile σ k x).length : ℝ) ≤ C * b ^ k := by
  classical
  let _ := Fintype.ofFinite A
  have ex (x : A) : ∃ c : ℕ, ExponentialCap σ b x → ∀ k,
      ((tile σ k x).length : ℝ) ≤ c * b ^ k := by
    by_cases h : ExponentialCap σ b x
    · obtain ⟨r, _, hr⟩ := h
      obtain ⟨c, hc⟩ := exists_nat_ge r
      exact ⟨c, fun _ k => (hr k).trans
        (mul_le_mul_of_nonneg_right hc (pow_nonneg (by linarith) _))⟩
    · exact ⟨0, fun h' => (h h').elim⟩
  choose c hc using ex
  refine ⟨Finset.univ.sup c + 1, Nat.succ_pos _, fun x hx k => (hc x hx k).trans ?_⟩
  apply mul_le_mul_of_nonneg_right _ (pow_nonneg (by linarith) _)
  exact_mod_cast (Finset.le_sup (f := c) (Finset.mem_univ x)).trans (Nat.le_succ _)

private lemma cap_children {A : Type} [Finite A] (σ : A → List A) (hne : ∀ x, σ x ≠ [])
    {b : ℝ} (hb : 1 ≤ b) (q : ℕ) (x : A) :
    ExponentialCap σ b x ↔ ∀ y ∈ tile σ q x, ExponentialCap σ b y := by
  constructor
  · rintro ⟨C, hC, h⟩ y hy
    obtain ⟨D, hD, hd⟩ := descendant_comparison σ hne x
    refine ⟨D * C, mul_pos (by exact_mod_cast hD) hC, fun k => ?_⟩
    have he : ((tile σ k y).length : ℝ) ≤ D * (tile σ k x).length := by
      exact_mod_cast hd y ⟨q, hy⟩ k
    exact he.trans (by simpa only [mul_assoc] using
      mul_le_mul_of_nonneg_left (h k) (Nat.cast_nonneg D))
  · intro h
    obtain ⟨C, _, hc⟩ := cap_constants σ hb
    apply eventually_cap σ hb x (C := C * (tile σ q x).length)
    filter_upwards [eventually_ge_atTop q] with n hn
    have e := flatMap_on_class (tile σ (n-q)) (tile σ q x) (fun y hy => hc y (h y hy) (n-q))
    rw [← tile_add, Nat.sub_add_cancel hn] at e
    have he := pow_le_pow_right₀ hb (Nat.sub_le n q)
    calc
      _ ≤ _ := e
      _ ≤ ((C : ℝ) * b ^ n) * (tile σ q x).length := by gcongr
      _ = _ := by ring

private lemma cap_mono {A : Type} {σ : A → List A} {u v : ℝ} (hu : 0 ≤ u) (huv : u ≤ v)
    {x : A} : ExponentialCap σ u x → ExponentialCap σ v x := by
  rintro ⟨C, hC, h⟩
  exact ⟨C, hC, fun k => (h k).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hu huv k) hC.le)⟩

private lemma threshold_gap {A : Type} [Finite A] (σ : A → List A) {u v : ℝ}
    (hu : 1 < u) (huv : u < v) : ∃ b c : ℝ, u < b ∧ b < c ∧ c < v ∧
      ∀ x, ExponentialCap σ b x ↔ ExponentialCap σ c x := by
  classical
  let _ := Fintype.ofFinite A
  let I := {r : ℝ // u < r ∧ r < v}
  obtain ⟨r, hr, hr'⟩ := exists_between huv
  let nxt (x : I) : I := ⟨(x.val + v) / 2, by constructor <;> linarith [x.property.1, x.property.2]⟩
  let f (i : ℕ) := (nxt^[i] ⟨r, hr, hr'⟩).val
  have mem (i : ℕ) : u < f i ∧ f i < v := (nxt^[i] ⟨r, hr, hr'⟩).property
  have inc (i : ℕ) : f i < f (i + 1) := by
    change f i < (nxt^[i+1] _).val
    rw [Function.iterate_succ_apply']; change f i < (f i + v) / 2; linarith [(mem i).2]
  let S (i : ℕ) := Finset.univ.filter (ExponentialCap σ (f i))
  have sub (i : ℕ) : S i ⊆ S (i+1) := fun x hx => Finset.mem_filter.mpr ⟨Finset.mem_univ _,
    cap_mono ((zero_lt_one.trans hu).trans (mem i).1).le (inc i).le (Finset.mem_filter.mp hx).2⟩
  have eqs : ∃ i < Fintype.card A + 1, S i = S (i + 1) := by
    by_contra! hn
    have lower (i : ℕ) (hi : i ≤ Fintype.card A + 1) : i ≤ (S i).card := by
      induction i with
      | zero => omega
      | succ i ih =>
        have hs := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨sub i, hn i (by omega)⟩)
        exact (Nat.succ_le_succ (ih (by omega))).trans hs
    have := lower _ le_rfl
    have := Finset.card_le_univ (S (Fintype.card A + 1)); omega
  obtain ⟨i, _, hi⟩ := eqs
  refine ⟨f i, f (i+1), (mem i).1, inc i, (mem _).2, fun x => ?_⟩
  have e : x ∈ S i ↔ x ∈ S (i+1) := by rw [hi]
  simpa only [S, Finset.mem_filter, Finset.mem_univ, true_and] using e

private lemma theta_slow {A : Type} (σ : A → List A) (x : A) (d : ℕ) {u b : ℝ}
    (hu : 1 < u) (hub : u < b) (h : (fun k => ((tile σ k x).length : ℝ)) =Θ[atTop]
      (fun k : ℕ => (k : ℝ)^d * u^k)) : ExponentialCap σ b x := by
  obtain ⟨C, hC, hc⟩ := h.isBigO.exists_pos
  have up : 0 < u := zero_lt_one.trans hu
  have hp : 1 < b / u := (one_lt_div up).mpr hub
  have ht : Tendsto (fun k : ℕ => (k : ℝ)^d / (b/u)^k) atTop (nhds 0) := by
    exact tendsto_pow_const_div_const_pow_of_one_lt d hp
  apply eventually_cap σ (hu.trans hub).le x (C := C)
  filter_upwards [hc.bound, ht.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1))] with k hk he
  simp only [Real.norm_eq_abs, Nat.abs_cast, abs_mul, abs_pow, abs_of_pos up] at hk
  have hh := (div_lt_iff₀ (pow_pos (zero_lt_one.trans hp) k)).mp he
  rw [one_mul, div_pow] at hh
  exact hk.trans (mul_le_mul_of_nonneg_left ((lt_div_iff₀ (pow_pos up k)).mp hh).le hC.le)

private lemma theta_fast {A : Type} (σ : A → List A) (x : A) (d : ℕ) {v b : ℝ}
    (hb : 1 < b) (hbv : b < v) (h : (fun k => ((tile σ k x).length : ℝ)) =Θ[atTop]
      (fun k : ℕ => (k : ℝ)^d * v^k)) : ¬ExponentialCap σ b x := by
  rintro ⟨U, hU, cap⟩
  obtain ⟨C, hC, hc⟩ := h.symm.isBigO.exists_pos
  have bp := zero_lt_one.trans hb
  have vp := bp.trans hbv
  have ht := tendsto_pow_atTop_atTop_of_one_lt ((one_lt_div bp).mpr hbv)
  obtain ⟨k, hk, he, hk'⟩ := (hc.bound.and ((ht.eventually_gt_atTop (C*U)).and
    (eventually_ge_atTop (1 : ℕ)))).exists
  simp only [Real.norm_eq_abs, Nat.abs_cast, abs_mul, abs_pow, abs_of_pos vp] at hk
  have hv := le_mul_of_one_le_left (pow_nonneg vp.le k)
    (one_le_pow₀ (by exact_mod_cast hk' : (1:ℝ) ≤ k) (n := d))
  have high := hv.trans (hk.trans (mul_le_mul_of_nonneg_left (cap k) hC.le))
  change C * U < (v / b) ^ k at he
  rw [div_pow] at he
  exact (not_lt_of_ge (by simpa only [mul_assoc] using high)) ((lt_div_iff₀ (pow_pos bp k)).mp he)

private structure ScaleLaw (v F : ℕ → ℝ) : Prop where
  diverges : Tendsto v atTop atTop
  upper : ∀ᶠ k in atTop, v k ≤ k
  sign : ∀ᶠ n in atTop, 0 ≤ F n
  convert : ∀ H : ℝ, 1 ≤ H → ∃ K : ℝ, 0 < K ∧ ∀ᶠ k : ℕ in atTop, ∀ n : ℕ,
    1 ≤ Real.log (n : ℝ) → Real.log (n : ℝ) ≤ H * k → F n ≤ K * v k

private lemma tile_retreat {A : Type} (T : A → List A) {D : ℕ} (hd : ∀ x, (T x).length ≤ D)
    (k d : ℕ) (x : A) : (tile T (k+d) x).length ≤ D ^ d * (tile T k x).length := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [← Nat.add_assoc, tile_succ, pow_succ', Nat.mul_assoc]
    exact (length_flatMap_le hd _).trans (Nat.mul_le_mul_left _ ih)

private lemma SlowGrid.stride {A : Type} {w : ℕ → A} {B : A → Prop} (g : SlowGrid w B)
    (pos : 0 < g.size 0) (H t i j : ℕ) (ht : H ≤ t) (hij : i + t ≤ j) :
    H * g.size i < g.size j := by
  have mono : Monotone g.size := monotone_nat_of_le_succ fun k => by have := g.double k; omega
  have grow (d : ℕ) : (d+1) * g.size i ≤ g.size (i+d) := by
    induction d with
    | zero => simp
    | succ d ih =>
      have hm := mono (show i ≤ i+d by omega)
      have hh := g.double (i+d)
      rw [Nat.succ_mul, ← Nat.add_assoc]; omega
  exact (Nat.mul_lt_mul_of_pos_right (show H < t+1 by omega)
    (pos.trans_le (mono (Nat.zero_le i)))).trans_le
    ((grow t).trans (mono hij))

private lemma grid_growth_lower {A : Type} [Finite A] (T : A → List A) (a : A) (w : ℕ → A)
    (dbl : ∀ x, 2 ≤ (T x).length)
    (hp : ∀ k, tile T k a = List.ofFn (fun j : Fin (tile T k a).length => w j))
    (hl : Tendsto (fun k => (tile T k a).length) atTop atTop) (occ : ∀ x, ∃ i, w i = x)
    (B : A → Prop) (cls : ∀ x, B x ↔ ∀ y ∈ T x, B y) (slow : ∃ x, B x) (fast : ∃ y, ¬ B y)
    {v F : ℕ → ℝ} (law : ScaleLaw v F) {C : ℝ} (hC : 0 < C)
    (gap : ∀ᶠ k in atTop, ∀ x y, B x → ¬ B y →
      Real.exp (v k) * (tile T k x).length ≤ C * (tile T k y).length) :
    (fun n : ℕ => (n : ℝ) * F n) =O[atTop] (fun n => (wordFactorComplexity w n : ℝ)) := by
  classical
  let _ := Fintype.ofFinite A
  have ne x : T x ≠ [] := List.length_pos_iff.mp (by have := dbl x; omega)
  obtain ⟨g, cuts, attain⟩ := substitution_grid T a w ne dbl hp hl B cls slow
  have width (k i : ℕ) : g.cut k (i+1) - g.cut k i = (tile T k (w i)).length := by
    rw [cuts, cuts, imageCut_one]; omega
  have mx (k : ℕ) (x : A) (hx : B x) : (tile T k x).length ≤ g.size k := by
    obtain ⟨i, hi⟩ := occ x
    have h := g.slow k i (by rwa [hi]); rw [← hi, ← width]; omega
  have rz : g.size 0 = 1 := by obtain ⟨x, _, e⟩ := attain 0; exact e
  have mono : Monotone g.size := monotone_nat_of_le_succ fun k => by have := g.double k; omega
  have rp k : 0 < g.size k := (show 0 < g.size 0 by omega).trans_le (mono (Nat.zero_le k))
  obtain ⟨y, hy⟩ := fast
  obtain ⟨p, ep⟩ := occ y
  have s0 : ¬B (w 0) := by
    intro h
    have e : a = w 0 := by simpa [tile, List.ofFn_succ] using hp 0
    have allB (k : ℕ) : ∀ x ∈ tile T k a, B x := by
      induction k with
      | zero => simpa [tile, e] using h
      | succ k ih =>
        intro x hx; rw [tile_succ] at hx
        obtain ⟨b, hb, hx⟩ := List.mem_flatMap.mp hx
        exact (cls b).mp (ih b hb) x hx
    obtain ⟨k, hk⟩ := (hl.eventually_ge_atTop (p+1)).exists
    apply hy (allB k y ?_)
    have epref := hp k
    exact epref ▸ List.mem_ofFn.mpr ⟨⟨p, hk⟩, ep⟩
  have hits := g.late_fast (rp 0) p (fun H => by
    obtain ⟨k, hk, he⟩ := (gap.and ((Real.tendsto_exp_atTop.comp law.diverges).eventually_gt_atTop
      ((H:ℝ)*C))).exists
    obtain ⟨x, hx, ex⟩ := attain k
    have hi := hk x y hx hy
    rw [← ex] at hi
    have hh := (mul_lt_mul_of_pos_right he
      (Nat.cast_pos.mpr (rp k) : (0 : ℝ) < g.size k)).trans_le hi
    refine ⟨k, ?_⟩
    rw [width, ep]
    have r : C*((H:ℝ)*g.size k) < C*(tile T k y).length := by linarith only [hh]
    exact_mod_cast (lt_of_mul_lt_mul_left r hC.le))
  obtain ⟨M, seeds⟩ := finite_seeds g s0 hits occ (fun k => by
    obtain ⟨x, hx, ex⟩ := attain k
    exact ⟨x, hx, fun i hi => by rw [width, hi, ex]⟩)
  let D := Finset.univ.sup (fun x : A => (T x).length) + 2
  have d1 : 1 ≤ D := by dsimp [D]; omega
  have d1r : (1:ℝ) ≤ D := by exact_mod_cast d1
  have du x : (T x).length ≤ D := (Finset.le_sup (f := fun z : A => (T z).length)
    (Finset.mem_univ x)).trans (by dsimp [D]; omega)
  have ds k : g.size (k+1) ≤ D * g.size k := by
    obtain ⟨x, hx, he⟩ := attain (k+1)
    rw [he, tile_succ]; exact (length_flatMap_le du _).trans (Nat.mul_le_mul_left _ (mx k x hx))
  have dp k : g.size k ≤ D^k := by
    induction k with
    | zero => simp [rz]
    | succ k ih => exact (ds k).trans (by simpa only [pow_succ'] using Nat.mul_le_mul_left D ih)
  let W := M + 2*g.degree
  let L := 4*(W+1)
  let t := W + 2*g.degree + 2
  have lp : 0 < L := by dsimp [L]; omega
  have l1 : (1:ℝ) ≤ L := by exact_mod_cast lp
  have tp : 0 < t := by dsimp [t]; omega
  have tr : (0:ℝ) < t := by exact_mod_cast tp
  let b : ℝ := 4*t*(Real.log D+1)
  have ld := Real.log_nonneg d1r
  have ll := Real.log_nonneg l1
  have bt : 4*(t:ℝ) ≤ b := by dsimp [b]; nlinarith only [mul_nonneg tr.le ld]
  have bp : 0 < b := by linarith
  let H := Real.log L + 2*Real.log D + 1
  have hH : 1 ≤ H := by dsimp [H]; linarith
  obtain ⟨K, hK, convert⟩ := law.convert H hH
  have expbig : ∀ᶠ k in atTop, 2*(L:ℝ)*D*C ≤ Real.exp (v k/2) := by
    apply (Real.tendsto_exp_atTop.comp _).eventually_ge_atTop
    exact tendsto_atTop.2 fun u => (law.diverges.eventually_ge_atTop (2*u)).mono fun k hk => by
      change u ≤ v k/2; linarith
  obtain ⟨N, bound⟩ := eventually_atTop.1 (gap.and (convert.and (law.upper.and
    ((law.diverges.eventually_ge_atTop (2*b)).and expbig))))
  let E := g.degree ^ t * M + 1
  refine IsBigO.of_bound (16*K*b*E) ?_
  have logs : Tendsto (fun n : ℕ => Real.log (n:ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop (L*g.size (N+2*t+1)), eventually_ge_atTop (8:ℕ),
    logs.eventually_ge_atTop 1, law.sign] with n hn hn8 hnlog hsign
  have ex : ∃ j, n < L*g.size j := by
    have h := g.stride (rp 0) n n 0 n le_rfl (by omega)
    rw [rz, Nat.mul_one] at h
    exact ⟨n, h.trans_le (Nat.le_mul_of_pos_left _ lp)⟩
  -- The last level whose slow tiles fit in the window is one below the first failure.
  let j := Nat.find ex
  have hj : n < L*g.size j := Nat.find_spec ex
  have hjn : N+2*t+1 < j := by
    by_contra! h
    exact (not_lt_of_ge (Nat.mul_le_mul_left L (mono h) |>.trans hn)) hj
  let k := j-1
  have kj : k+1 = j := by dsimp [k]; omega
  have kn : L*g.size k ≤ n := Nat.le_of_not_gt (Nat.find_min ex (show k < j by omega))
  have nup : n ≤ L*(D*g.size k) := hj.le.trans (Nat.mul_le_mul_left L (kj ▸ ds k))
  have hj' : n ≤ L*g.size (k+1) := by simpa only [kj] using hj.le
  have nup' := hj'.trans (Nat.mul_le_mul_left L (dp (k+1)))
  obtain ⟨gg, cv, vu, vbig, eb⟩ := bound k (by omega)
  have kr : (1:ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
  have knr : (n:ℝ) ≤ (L:ℝ)*D^(k+1) := by exact_mod_cast nup'
  have hlog := Real.log_le_log (by exact_mod_cast (show 0 < n by omega)) knr
  rw [Real.log_mul (by positivity) (by positivity), Real.log_pow,
    Nat.cast_add, Nat.cast_one] at hlog
  have fup := cv n hnlog (by
    dsimp [H]
    nlinarith only [hlog, kr, mul_nonneg ll (sub_nonneg.mpr kr),
      mul_nonneg ld (sub_nonneg.mpr kr)])
  -- The log of the fast-to-slow ratio pays for this many strides back from the last level.
  let s := ⌊v k / b⌋₊
  have vu' : 0 ≤ v k / b := div_nonneg (by linarith) bp.le
  have sv : (s:ℝ)*b ≤ v k := (le_div_iff₀ bp).mp (Nat.floor_le vu')
  have vs : v k < ((s:ℝ)+1)*b := (div_lt_iff₀ bp).mp (Nat.lt_floor_add_one _)
  have sp : 1 ≤ s := by by_contra! hs; rw [show s = 0 by omega, Nat.cast_zero] at vs; linarith
  have sr : (1:ℝ) ≤ s := by exact_mod_cast sp
  have room : 2*(t*s) ≤ k := by
    have h := mul_le_mul_of_nonneg_right bt (Nat.cast_nonneg s : (0:ℝ) ≤ s)
    exact_mod_cast (show 2*((t:ℝ)*s) ≤ k by
      nlinarith only [h, sv, vu, mul_nonneg tr.le (Nat.cast_nonneg s)])
  let lo := k-t*s
  have lot : t ≤ lo := by
    have := Nat.le_mul_of_pos_right t sp
    dsimp [lo]; omega
  let level (i : Fin s) := lo + t*i.val
  have lk (i : Fin s) : level i ≤ k := by
    have h := Nat.mul_le_mul_left t i.isLt.le
    dsimp [level, lo]; omega
  have expstep : (D:ℝ)^(t*s) ≤ Real.exp (v k/2) := by
    rw [← Real.exp_log (show (0:ℝ) < (D:ℝ)^(t*s) by positivity), Real.log_pow, Nat.cast_mul]
    apply Real.exp_le_exp.mpr
    have h := sv; dsimp [b] at h
    nlinarith only [h, mul_nonneg (mul_nonneg tr.le (Nat.cast_nonneg s)) ld,
      mul_nonneg tr.le (Nat.cast_nonneg s)]
  have factor : 2*(L:ℝ)*D*C*(D:ℝ)^(t*s) ≤ Real.exp (v k) := by
    have h := mul_le_mul eb expstep (pow_nonneg (by positivity) _) (Real.exp_nonneg _)
    rwa [← Real.exp_add, show v k/2 + v k/2 = v k by ring] at h
  obtain ⟨x, hx, exx⟩ := attain k
  have large (i : Fin s) (z : ℕ) (hz : ¬B (w z)) :
      2*n ≤ g.cut (level i) (z+1) - g.cut (level i) z := by
    rw [width]
    let d := k-level i
    have ed : level i + d = k := Nat.add_sub_of_le (lk i)
    have dd : d ≤ t*s := by dsimp [d, level, lo]; omega
    have loss := tile_retreat T du (level i) d (w z)
    rw [ed] at loss
    have loss' : ((tile T k (w z)).length : ℝ) ≤ (D:ℝ)^(t*s) * (tile T (level i) (w z)).length := by
      exact_mod_cast loss.trans (Nat.mul_le_mul_right _ (pow_le_pow_right₀ d1 dd))
    have large' := gg x (w z) hx hz
    rw [← exx] at large'
    have nupR : (n:ℝ) ≤ L*((D:ℝ)*g.size k) := by exact_mod_cast nup
    have mult : 0 < C*(D:ℝ)^(t*s) := by positivity
    have h : C*(D:ℝ)^(t*s)*(2*n) ≤ C*(D:ℝ)^(t*s)*(tile T (level i) (w z)).length := by
      nlinarith only [mul_le_mul_of_nonneg_left nupR (show 0 ≤ 2*(C*(D:ℝ)^(t*s)) by positivity),
        mul_le_mul_of_nonneg_right factor (Nat.cast_nonneg (g.size k)), large',
        mul_le_mul_of_nonneg_left loss' hC.le]
    exact_mod_cast le_of_mul_le_mul_left h mult
  let m := n/4
  have count := g.count_scales s0 hits M seeds n m s t level large (fun i => by
    have h := Nat.mul_le_mul_left L (mono (lk i)) |>.trans kn
    change W * g.size (level i) + m + 2 ≤ n
    dsimp [L] at h; dsimp [m]; rw [Nat.mul_assoc, Nat.add_mul, Nat.one_mul] at h; omega)
    (fun i => lot.trans (Nat.le_add_right ..)) (fun i => g.stride (rp 0) _ t _ _
      (by dsimp [t]; omega) (Nat.sub_add_cancel (lot.trans (Nat.le_add_right ..))).le)
    (fun i j ij => by
      apply g.stride (rp 0) _ t _ _ (by dsimp [t, W]; omega)
      have h := Nat.mul_le_mul_left t (show i.val+1 ≤ j.val from ij)
      rw [Nat.mul_succ] at h; dsimp [level]; omega)
  have cr : (s:ℝ)*m ≤ (wordFactorComplexity w n:ℝ)*E := by exact_mod_cast count
  have mr : (n:ℝ) ≤ 8*(m:ℝ) := by exact_mod_cast (show n ≤ 8*m by dsimp [m]; omega)
  have fs : F n ≤ 2*K*b*s := by
    nlinarith only [fup, mul_lt_mul_of_pos_left vs hK,
      mul_nonneg (mul_nonneg hK.le bp.le) (sub_nonneg.mpr sr)]
  simp only [Real.norm_eq_abs, abs_mul, Nat.abs_cast, abs_of_nonneg hsign]
  nlinarith only [mul_le_mul mr fs hsign (show 0 ≤ 8*(m:ℝ) by positivity),
    mul_le_mul_of_nonneg_left cr (show 0 ≤ 16*K*b by positivity)]

private lemma power_growth_lower {A : Type} [Finite A] (σ : A → List A) (a : A) (w : ℕ → A)
    (hne : ∀ x, σ x ≠ [])
    (hp : ∀ k, tile σ k a = List.ofFn (fun j : Fin (tile σ k a).length => w j))
    (hl : Tendsto (fun k => (tile σ k a).length) atTop atTop) (occ : ∀ x, ∃ i, w i = x)
    (hg : ∀ x, ¬BoundedTile σ x) (B : A → Prop) (cls : ∀ q x, B x ↔ ∀ y ∈ tile σ q x, B y)
    (slow : ∃ x, B x) (fast : ∃ y, ¬ B y) {v F : ℕ → ℝ} (law : ScaleLaw v F)
    (mon : ∀ k j, 1 ≤ k → k ≤ j → v k ≤ v j) {C : ℝ} (hC : 0 < C)
    (gap : ∀ᶠ k in atTop, ∀ x y, B x → ¬B y →
      Real.exp (v k) * (tile σ k x).length ≤ C * (tile σ k y).length) :
    (fun n : ℕ => (n:ℝ) * F n) =O[atTop] (fun n => (wordFactorComplexity w n : ℝ)) := by
  obtain ⟨q, dbl⟩ := doubling_power σ hne hg
  have qp : 0 < q := by by_contra! h; have := dbl a; simp [show q = 0 by omega, tile] at this
  have top : Tendsto (fun k => q*k) atTop atTop := tendsto_atTop.2 fun n =>
    (eventually_ge_atTop n).mono fun k hk => hk.trans (Nat.le_mul_of_pos_left k qp)
  apply grid_growth_lower (tile σ q) a w dbl (fun k => by simp only [tile_power]; exact hp _)
    (by simpa only [tile_power, Function.comp_def] using hl.comp top) occ B (cls q) slow fast law hC
  filter_upwards [top.eventually gap, eventually_ge_atTop (1:ℕ)] with k hk hk1
  intro x y hx hy; simp only [tile_power]
  exact (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (mon k (q*k) hk1
    (Nat.le_mul_of_pos_left _ qp))) (Nat.cast_nonneg _)).trans (hk x y hx hy)

private lemma loglog_law :
    ScaleLaw (fun k : ℕ => Real.log k) (fun n : ℕ => Real.log (Real.log n)) := by
  have top : Tendsto (fun k : ℕ => Real.log (k:ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  refine ⟨top, ?_, (Real.tendsto_log_atTop.comp top).eventually_ge_atTop 0, fun H hH => ?_⟩
  · filter_upwards [eventually_ge_atTop (1:ℕ)] with k hk
    exact (Real.log_le_sub_one_of_pos (by exact_mod_cast (show 0 < k by omega))).trans (by linarith)
  · refine ⟨Real.log H+1, by linarith [Real.log_nonneg hH], ?_⟩
    filter_upwards [top.eventually_ge_atTop 1, eventually_ge_atTop (1:ℕ)] with k hk hk1
    intro n hn h
    have p : (0:ℝ) < k := by exact_mod_cast (show 0 < k by omega)
    have he := Real.log_le_log (by linarith : 0 < Real.log (n:ℝ)) h
    rw [Real.log_mul (by linarith : H ≠ 0) p.ne'] at he
    change 1 ≤ Real.log (k:ℝ) at hk
    nlinarith only [he, mul_nonneg (Real.log_nonneg hH) (sub_nonneg.mpr hk)]

private lemma nloglog_lower {A : Type} [Finite A] (σ : A → List A) (a : A) (w : ℕ → A)
    (hne : ∀ x, σ x ≠ [])
    (hp : ∀ k, tile σ k a = List.ofFn (fun j : Fin (tile σ k a).length => w j))
    (hl : Tendsto (fun k => (tile σ k a).length) atTop atTop) (occ : ∀ x, ∃ i, w i = x)
    (hg : ∀ x, ¬BoundedTile σ x) {β : ℝ} (hb : 1 < β) (α : A → ℕ) (nz : α ≠ 0)
    (h : ∀ x, (fun k => ((tile σ k x).length : ℝ)) =Θ[atTop] (fun k => (k:ℝ)^α x * β^k)) :
    (fun n : ℕ => (n:ℝ)*Real.log (Real.log n)) =O[atTop]
      (fun n => (wordFactorComplexity w n:ℝ)) := by
  obtain ⟨C, hC, bounds⟩ := uniform_growth_constants σ hb α h
  have cr : (0:ℝ) < C := by exact_mod_cast hC
  have bp := zero_lt_one.trans hb
  have est : ∀ᶠ k : ℕ in atTop, ∀ x, (α x = 0 → ((tile σ k x).length:ℝ) ≤ C*β^k) ∧
      (α x ≠ 0 → (k:ℝ)*β^k ≤ C*(tile σ k x).length) := by
    filter_upwards [bounds, eventually_ge_atTop (1:ℕ)] with k hk hk1
    intro x; refine ⟨fun hx => by simpa only [hx, pow_zero, one_mul] using (hk x).1, fun hx => ?_⟩
    have pk : (k:ℝ) ≤ (k:ℝ)^α x := by
      simpa only [pow_one] using pow_le_pow_right₀ (by exact_mod_cast hk1 : (1:ℝ) ≤ k)
        (show 1 ≤ α x by omega)
    exact (mul_le_mul_of_nonneg_right pk (pow_nonneg bp.le k)).trans (hk x).2
  have eqc x : α x = 0 ↔ ExponentialCap σ β x := by
    constructor
    · intro hx; exact eventually_cap σ hb.le x (est.mono fun k hk => (hk x).1 hx)
    · rintro ⟨U, _, hu⟩; by_contra hn
      obtain ⟨k, hk, he⟩ := (est.and
        (tendsto_natCast_atTop_atTop.eventually_gt_atTop ((C:ℝ)*U))).exists
      have high := ((hk x).2 hn).trans (mul_le_mul_of_nonneg_left (hu k) cr.le)
      exact (not_lt_of_ge (le_of_mul_le_mul_right (by simpa only [mul_assoc] using high :
        (k:ℝ)*β^k ≤ ((C:ℝ)*U)*β^k) (pow_pos bp k))) he
  have fast : ∃ x, α x ≠ 0 := by by_contra! h'; exact nz (funext h')
  apply power_growth_lower σ a w hne hp hl occ hg (fun x => α x = 0)
    (fun q x => by simp only [eqc]; exact cap_children σ hne hb.le q x)
    (zero_growth_degree σ a hb α h) fast loglog_law (fun k j hk hj =>
      Real.log_le_log (by exact_mod_cast (show 0 < k by omega)) (by exact_mod_cast hj))
    (C := (C:ℝ)^2) (by positivity)
  filter_upwards [est, eventually_ge_atTop (1:ℕ)] with k hk hk1
  intro x y hx hy
  rw [Real.exp_log (by exact_mod_cast (show 0 < k by omega) : (0:ℝ) < k)]
  nlinarith only [mul_le_mul_of_nonneg_left ((hk x).1 hx) (Nat.cast_nonneg k : (0:ℝ) ≤ k),
    mul_le_mul_of_nonneg_left ((hk y).2 hy) cr.le]

private lemma log_law {d : ℝ} (hd : 0 < d) (hd1 : d ≤ 1) :
    ScaleLaw (fun k : ℕ => d*k) (fun n : ℕ => Real.log n) := by
  refine ⟨tendsto_atTop.2 (fun u => (tendsto_natCast_atTop_atTop.eventually_ge_atTop (u/d)).mono
    fun k hk => by change u ≤ d*(k:ℝ); rw [mul_comm]; exact (div_le_iff₀ hd).mp hk),
    .of_forall (fun k => by simpa only [one_mul] using
      mul_le_mul_of_nonneg_right hd1 (Nat.cast_nonneg k)),
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop 0, ?_⟩
  intro H hH
  exact ⟨H/d, div_pos (by linarith) hd, .of_forall fun k n _ hn => by
    simpa only [← mul_assoc, div_mul_cancel₀ H hd.ne'] using hn⟩

private lemma nlogn_lower_ordered {A : Type} [Finite A] (σ : A → List A) (a : A) (w : ℕ → A)
    (hne : ∀ x, σ x ≠ [])
    (hp : ∀ k, tile σ k a = List.ofFn (fun j : Fin (tile σ k a).length => w j))
    (hl : Tendsto (fun k => (tile σ k a).length) atTop atTop) (occ : ∀ x, ∃ i, w i = x)
    (hg : ∀ x, ¬BoundedTile σ x) {u v : ℝ} (hu : 1 < u) (huv : u < v) (x y : A) (i j : ℕ)
    (hx : (fun k => ((tile σ k x).length : ℝ)) =Θ[atTop] (fun k => (k:ℝ)^i * u^k))
    (hy : (fun k => ((tile σ k y).length : ℝ)) =Θ[atTop] (fun k => (k:ℝ)^j * v^k)) :
    (fun n : ℕ => (n:ℝ)*Real.log n) =O[atTop] (fun n => (wordFactorComplexity w n:ℝ)) := by
  classical
  let _ := Fintype.ofFinite A
  obtain ⟨b, c, hb, hbc, hc, eqc⟩ := threshold_gap σ hu huv
  have b1 := hu.trans hb
  have bpos := zero_lt_one.trans b1
  have c1 := b1.trans hbc
  obtain ⟨U, hU, up⟩ := cap_constants σ b1.le
  have alt z : ∃ D : ℕ, ¬ExponentialCap σ b z → ∀ k > 0, c^k ≤ D*(tile σ k z).length := by
    by_cases h : ExponentialCap σ b z
    · exact ⟨1, fun hn => (hn h).elim⟩
    · obtain ⟨D, _, hd⟩ := exponential_alternative σ hne c1.le z (fun h' => h ((eqc z).mpr h'))
      exact ⟨D, fun _ => hd⟩
  choose D lower using alt
  let V := Finset.univ.sup D + 1
  have vp : (0:ℝ) < V := by exact_mod_cast (Nat.succ_pos (Finset.univ.sup D))
  let d := min 1 (Real.log (c/b))
  have dp : 0 < d := lt_min (by norm_num) (Real.log_pos ((one_lt_div bpos).mpr hbc))
  apply power_growth_lower σ a w hne hp hl occ hg (ExponentialCap σ b) (cap_children σ hne b1.le)
    ⟨x, theta_slow σ x i hu hb hx⟩ ⟨y, fun h => theta_fast σ y j c1 hc hy ((eqc y).mp h)⟩
    (log_law dp (min_le_left ..))
    (fun k l _ he => mul_le_mul_of_nonneg_left (by exact_mod_cast he) dp.le)
    (C := (U:ℝ)*V) (mul_pos (by exact_mod_cast hU) vp)
  filter_upwards [eventually_ge_atTop (1:ℕ)] with k hk
  intro z z' hz hz'
  have hV : (D z':ℝ) ≤ V := by
    exact_mod_cast (Finset.le_sup (f := D) (Finset.mem_univ z')).trans (Nat.le_succ _)
  have hf := (lower z' hz' k hk).trans (mul_le_mul_of_nonneg_right hV (Nat.cast_nonneg _))
  have expb : Real.exp (d*k) ≤ (c/b)^k := by
    rw [← Real.exp_log (pow_pos (div_pos (bpos.trans hbc) bpos) k), Real.log_pow, mul_comm (k:ℝ)]
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (min_le_right ..) (Nat.cast_nonneg _))
  have h := mul_le_mul expb (up z hz k) (Nat.cast_nonneg _) (pow_nonneg (by positivity) _)
  rw [div_pow] at h
  have he : c^k / b^k * ((U:ℝ)*b^k) = U*c^k := by field_simp
  rw [he] at h
  exact h.trans (by simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hf (Nat.cast_nonneg U))

set_option linter.unusedFintypeInType false in
/--
**Pansiot's classification of the factor complexity of pure morphic words.** Let $A$ be a
finite alphabet, let $\sigma$ be a morphism of the free monoid on $A$ that is non-erasing
(no $\sigma(x)$ is empty), let $a \in A$, and let $w = w_0 w_1 w_2 \cdots$ be an infinite word
over $A$ that is a pure fixed point of $\sigma$ from $a$: $\sigma^n(a)$ is a prefix of $w$ for
every $n \ge 0$, and the length $|\sigma^n(a)|$ tends to infinity. Assume that every letter of
$A$ occurs in $w$ and that $w$ is not eventually periodic, and let $p_w$ be the factor
complexity of $w$. A letter $x$ is bounded if $|\sigma^n(x)|$ is bounded in $n$, and $\sigma$
is everywhere growing if no letter is bounded. Call $\sigma$ quasi-uniform if for some real
$\beta \ge 1$ every letter $x$ has $|\sigma^n(x)| = \Theta(\beta^n)$; polynomially diverging if
for some real $\beta > 1$ and some $\alpha : A \to \mathbb{N}$ that is not identically zero,
every letter $x$ has $|\sigma^n(x)| = \Theta(n^{\alpha(x)} \beta^n)$; and exponentially
diverging if there are letters $x_1, x_2$, natural numbers $\alpha_1, \alpha_2$ and reals
$\beta_1 \ne \beta_2$, both greater than $1$, with
$|\sigma^n(x_i)| = \Theta(n^{\alpha_i} \beta_i^n)$ for $i = 1, 2$. All asymptotics are as
$n \to \infty$. Then:
(i) if $\sigma$ is everywhere growing and quasi-uniform, then $p_w(n) = O(n)$;
(ii) if $\sigma$ is everywhere growing and polynomially diverging, then
$p_w(n) = \Theta(n \log \log n)$;
(iii) if $\sigma$ is everywhere growing and exponentially diverging, then
$p_w(n) = \Theta(n \log n)$;
(iv) if $\sigma$ is not everywhere growing and infinitely many factors of $w$ consist of
bounded letters only, then $p_w(n) = \Theta(n^2)$;
(v) if $\sigma$ is not everywhere growing and only finitely many factors of $w$ consist of
bounded letters only, then there are a finite alphabet $B$, a letter $b \in B$, an everywhere
growing morphism $\tau$ of the free monoid on $B$, an infinite word $v$ over $B$ that is a
pure fixed point of $\tau$ from $b$, and a non-erasing morphism $\varphi$ from the free monoid
on $B$ to the free monoid on $A$, such that $w$ is the image of $v$ under $\varphi$ (for every
$n$ the word $\varphi(v_0 \cdots v_{n-1})$ is a prefix of $w$, and its length tends to
infinity) and $p_w(n) = \Theta(p_v(n))$, where $p_v$ is the factor complexity of $v$.

The quoted statement omits the hypotheses that $w$ is not eventually periodic and that every
letter of $A$ occurs in $w$, which the $\Theta$ lower bounds need. Without the first, the
morphism $a \mapsto ab$, $b \mapsto b$ fails case (iv), since its fixed point $abbb\cdots$ has
only two factors of each positive length. Without the second, letters absent from $w$ can
change the growth class of $\sigma$ without changing $w$.

Source: Fabien Durand, Julien Leroy, and Gwenaël Richomme, "Do the Properties of an
S-adic Representation Determine Factor Complexity?", Journal of Integer Sequences 16
(2013), Article 13.2.6, Theorem [Pansiot] (label `thm: pansiot`), lines 267–283,
quoting J.-J. Pansiot,
<https://cs.uwaterloo.ca/journals/JIS/VOL16/Durand/durand2.tex>.
-/
public theorem pansiot_factor_complexity_classification
    {A : Type} [Fintype A]
    (σ : A → List A) (a : A) (w : ℕ → A) :
    let wordPrefix {X : Type} (u : ℕ → X) (n : ℕ) : List X :=
      List.ofFn fun i : Fin n => u i
    let iterWord {X : Type} (μ : X → List X) (n : ℕ) (x : X) : List X :=
      Nat.iterate (fun u : List X => u.flatMap μ) n [x]
    let nonErasing {X Y : Type} (μ : X → List Y) : Prop :=
      ∀ x, μ x ≠ []
    let pureFixedPoint {X : Type} (μ : X → List X) (x : X) (u : ℕ → X) : Prop :=
      (∀ n, iterWord μ n x = wordPrefix u (iterWord μ n x).length) ∧
        Filter.Tendsto (fun n => (iterWord μ n x).length) Filter.atTop Filter.atTop
    let boundedLetter {X : Type} (μ : X → List X) (x : X) : Prop :=
      ∃ C, ∀ n, (iterWord μ n x).length ≤ C
    let everywhereGrowing {X : Type} (μ : X → List X) : Prop :=
      ∀ x, ¬boundedLetter μ x
    let factor {X : Type} (u : ℕ → X) (v : List X) : Prop :=
      ∃ i : ℕ, v = List.ofFn fun j : Fin v.length => u (i + j)
    let factorComplexity {X : Type} [Finite X] (u : ℕ → X) (n : ℕ) : ℕ :=
      wordFactorComplexity u n
    let growthTheta {X : Type} (μ : X → List X) (x : X) (g : ℕ → ℝ) : Prop :=
      Asymptotics.IsTheta Filter.atTop
        (fun n => ((iterWord μ n x).length : ℝ)) g
    let quasiUniform {X : Type} (μ : X → List X) : Prop :=
      ∃ β : ℝ, 1 ≤ β ∧ ∀ x, growthTheta μ x (fun n => β ^ n)
    let polynomiallyDiverging {X : Type} (μ : X → List X) : Prop :=
      ∃ (β : ℝ) (α : X → ℕ), 1 < β ∧ α ≠ 0 ∧
        ∀ x, growthTheta μ x (fun n => (n : ℝ) ^ α x * β ^ n)
    let exponentiallyDiverging {X : Type} (μ : X → List X) : Prop :=
      ∃ (x₁ x₂ : X) (α₁ α₂ : ℕ) (β₁ β₂ : ℝ),
        1 < β₁ ∧ 1 < β₂ ∧ β₁ ≠ β₂ ∧
          growthTheta μ x₁ (fun n => (n : ℝ) ^ α₁ * β₁ ^ n) ∧
          growthTheta μ x₂ (fun n => (n : ℝ) ^ α₂ * β₂ ^ n)
    let morphicImage {X Y : Type} (coding : X → List Y) (u : ℕ → X)
        (v : ℕ → Y) : Prop :=
      Filter.Tendsto (fun n => ((wordPrefix u n).flatMap coding).length)
          Filter.atTop Filter.atTop ∧
        ∀ n, (wordPrefix u n).flatMap coding =
          wordPrefix v ((wordPrefix u n).flatMap coding).length
    nonErasing σ →
      pureFixedPoint σ a w →
      (∀ x : A, ∃ i, w i = x) →
      ¬IsEventuallyPeriodic w →
        ((everywhereGrowing σ ∧ quasiUniform σ) →
            Asymptotics.IsBigO Filter.atTop
              (fun n => (factorComplexity w n : ℝ)) (fun n => (n : ℝ))) ∧
        ((everywhereGrowing σ ∧ polynomiallyDiverging σ) →
            Asymptotics.IsTheta Filter.atTop
              (fun n => (factorComplexity w n : ℝ))
              (fun n => (n : ℝ) * Real.log (Real.log (n : ℝ)))) ∧
        ((everywhereGrowing σ ∧ exponentiallyDiverging σ) →
            Asymptotics.IsTheta Filter.atTop
              (fun n => (factorComplexity w n : ℝ))
              (fun n => (n : ℝ) * Real.log (n : ℝ))) ∧
        ((¬everywhereGrowing σ ∧
            Set.Infinite {v : List A | factor w v ∧ ∀ x ∈ v, boundedLetter σ x}) →
            Asymptotics.IsTheta Filter.atTop
              (fun n => (factorComplexity w n : ℝ)) (fun n => (n : ℝ) ^ 2)) ∧
        ((¬everywhereGrowing σ ∧
            Set.Finite {v : List A | factor w v ∧ ∀ x ∈ v, boundedLetter σ x}) →
          ∃ (B : Type) (_ : Fintype B) (b : B) (τ : B → List B) (v : ℕ → B)
              (coding : B → List A),
            everywhereGrowing τ ∧ nonErasing coding ∧ pureFixedPoint τ b v ∧
              morphicImage coding v w ∧
              Asymptotics.IsTheta Filter.atTop
                (fun n => (factorComplexity w n : ℝ))
                (fun n => (factorComplexity (X := B) v n : ℝ))) := by
  dsimp only
  intro hne ⟨hp, hl⟩ occ aper
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rintro ⟨hg, β, _, h⟩
    exact quasi_linear σ a w hne hp hl hg h
  · rintro ⟨hg, β, α, hb, nz, h⟩
    exact ⟨nloglog_upper σ a w hne hp hl hg hb α h, nloglog_lower σ a w hne hp hl occ hg hb α nz h⟩
  · rintro ⟨hg, x, y, i, j, u, v, hu, hv, huv, hx, hy⟩
    refine ⟨nlogn_upper σ a w hne hp hl hg, ?_⟩
    rcases lt_or_gt_of_ne huv with h | h
    · exact nlogn_lower_ordered σ a w hne hp hl occ hg hu h x y i j hx hy
    · exact nlogn_lower_ordered σ a w hne hp hl occ hg hv h y x j i hy hx
  · rintro ⟨_, inf⟩
    exact ⟨quadratic_upper σ a w hne hp hl, quadratic_lower σ a w hne hp hl aper inf⟩
  · rintro ⟨_, fin⟩
    exact finite_coding σ a w hne hp hl fin

end MetaMathlibExt
