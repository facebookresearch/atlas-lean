/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.BraidRoots.Internal.Outer
public import MathlibExt.GroupTheory.BraidRoots.Internal.PeriodicWords
public import Mathlib.GroupTheory.Perm.Cycle.Type
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Roots of the half twist and their permutations

Positive roots of the half twist, their permutations, and the conjugations that remove a descent of
the permutation.
-/

@[expose] public section

namespace MathlibExt.GroupTheory.BraidRoots.Internal.Periodic

open MathlibExt.GroupTheory.BraidGroupShared (BraidGroup)
open CoxeterMatrix.ArtinGroup CoxeterMatrix.ArtinGroup.Internal

noncomputable section

local notation "Br" n:arg =>
  PresentedGroup (CoxeterMatrix.artinRelationsSet (CoxeterMatrix.A (n - 1)))
local notation "W" n:arg => List (Fin (n - 1))

local infix:50 " ≪ᵦ " => Below
local notation "hop" k:arg i:arg => Equiv.swap k (k + 1) i

private theorem minor_symmetry {n : ℕ} (z : Br n) (hz : NormalizesPositive z)
    (hz₂ : ∀ x, Commute (z ^ 2) x) (S : ℕ → Br n) (hs : ∀ i, Commute z (S i))
    (g : Br n) (hg : Minor S g) (hmax : ∀ x, Minor S x → x ≪ᵦ g) : Commute z g := by
  let F (x : Br n) := z * x * z⁻¹
  have mono (x y : Br n) (he : x ≪ᵦ y) : F x ≪ᵦ F y := by
    unfold Below F
    rw [mul_inv_rev, inv_inv, mul_inv_rev, mul_assoc, mul_assoc, mul_assoc,
      inv_mul_cancel_left]
    simpa only [mul_assoc] using hz _ he
  have h₁ : F g ≪ᵦ g := by
    apply hmax
    intro i
    have hi := mono _ _ (hg i)
    have hfi : F (S i) = S i := by unfold F; rw [(hs i).eq, mul_inv_cancel_right]
    rwa [hfi] at hi
  have h₂ := mono _ _ h₁
  have hh : F (F g) = g := by
    have he : z ^ 2 * g * (z ^ 2)⁻¹ = g := by rw [(hz₂ g).eq, mul_inv_cancel_right]
    simpa only [F, pow_two, mul_inv_rev, mul_assoc] using he
  rw [hh] at h₂
  exact mul_inv_eq_iff_eq_mul.mp (bAnti h₁ h₂)

/-- Suppose `q > 0`, `a ^ q = delta n * d ^ q`, and `d` commutes with the half twist. If `d` and
`a ^ q` normalize the positive braids and have central squares, then `a` is conjugate to a positive
braid times `d` with the same `q`-th power. -/
theorem normalize_packet {n q : ℕ} (hq : 0 < q) (a d : Br n)
    (hd : NormalizesPositive d) (hd₂ : ∀ x, Commute (d ^ 2) x) (hc : Commute (delta n) d)
    (hz : NormalizesPositive (a ^ q)) (hz₂ : ∀ x, Commute ((a ^ q) ^ 2) x)
    (ha : a ^ q = delta n * d ^ q) :
    ∃ u : W n, IsConj a (wordValue u * d) ∧ (wordValue u * d) ^ q = delta n * d ^ q := by
  let R (i : ℕ) := a ^ i * (d ^ i)⁻¹
  let S (i : ℕ) := R (i%q)
  have hper (i : ℕ) : S (q + i) = S i := by simp [S]
  obtain ⟨g, hg, hmax⟩ := periodicMinor S hq hper
  have comm (i : ℕ) : Commute (a ^ q) (S i) := by
    apply Commute.mul_right (Commute.pow_pow_self _ _ _)
    apply Commute.inv_right_iff.mpr
    rw [ha]
    exact (hc.pow_right _).mul_left (Commute.pow_pow_self _ _ _)
  have hzg := minor_symmetry _ hz hz₂ S comm g hg hmax
  have hr (i : ℕ) (hi : i ≤ q) : g ≪ᵦ R i := by
    rcases hi.eq_or_lt with rfl | hl
    · have hh := hg 0
      simp only [S, R, Nat.zero_mod, pow_zero, inv_one, mul_one] at hh
      unfold R
      rw [ha, mul_inv_cancel_right]
      apply bTrans hh
      rw [Below, inv_one, one_mul]
      exact positive_halfTwist n _
    · simpa only [S, Nat.mod_eq_of_lt hl] using hg i
  have mono (x y : Br n) (he : x ≪ᵦ y) : a * x * d⁻¹ ≪ᵦ a * y * d⁻¹ := by
    unfold Below
    rw [mul_inv_rev, inv_inv, mul_inv_rev, mul_assoc, mul_assoc, mul_assoc,
      inv_mul_cancel_left]
    simpa only [mul_assoc] using hd _ he
  have lower : g ≪ᵦ a * g * d⁻¹ := by
    have hmax' : Minor S (a⁻¹ * g * d) := by
      intro j
      have hj := hr (j % q + 1) (Nat.mod_lt j hq)
      have hrj : R (j % q + 1) = a * S j * d⁻¹ := by
        unfold R S
        rw [pow_succ', pow_succ', mul_inv_rev]
        simp only [R, mul_assoc]
      rw [hrj] at hj
      have hd' : ∀ u, PositiveBraid u → PositiveBraid (d⁻¹ * u * d) := by
        intro u hu
        have hdv : d⁻¹ * u * d = d * u * d⁻¹ := by
          apply mul_left_cancel (a := d)
          rw [← mul_assoc, ← mul_assoc, mul_inv_cancel, one_mul, ← mul_assoc, ← mul_assoc,
            ← pow_two, eq_mul_inv_iff_mul_eq, mul_assoc, ← pow_two]
          exact (hd₂ u).symm.eq
        rw [hdv]
        exact hd _ hu
      rw [Below, mul_inv_rev, mul_inv_rev, inv_inv]
      have hpos := hd' _ hj
      simp only [mul_assoc, inv_mul_cancel, mul_one] at hpos ⊢
      exact hpos
    have h₂ := mono _ _ (hmax _ hmax')
    simpa only [← mul_assoc, mul_inv_cancel, one_mul, mul_inv_cancel_right] using h₂
  obtain ⟨u, hu⟩ := lower
  have hu' : wordValue u * d = g⁻¹ * a * g := by
    rw [hu, ← mul_assoc, inv_mul_cancel_right, mul_assoc]
  refine ⟨u, isConj_iff.mpr ⟨g⁻¹, by rw [inv_inv, hu']⟩, ?_⟩
  have he := @conj_pow (Br n) _ q g⁻¹ a
  rw [inv_inv] at he
  rw [hu', he, mul_assoc, hzg.eq, inv_mul_cancel_left, ha]

/-- If `q > 0`, `d` normalizes the positive braids and `(wordValue v * d) ^ q = delta n * d ^ q`,
then the positive word `v` left-divides the half twist. -/
theorem divides_delta {n q : ℕ} (hq : 0 < q) (d : Br n) (hd : NormalizesPositive d)
    (v : W n) (hv : (wordValue v * d) ^ q = delta n * d ^ q) : wordValue v ≪ᵦ delta n := by
  let R (m : ℕ) := (wordValue v * d) ^ m * (d ^ m)⁻¹
  have stepR (m : ℕ) : R (m + 1) = wordValue v * (d * R m * d⁻¹) := by
    unfold R
    rw [pow_succ', pow_succ' d, mul_inv_rev]
    simp only [mul_assoc]
  have pos (m : ℕ) : PositiveBraid (R m) := by
    induction m with
    | zero => simpa [R] using positive_one n
    | succ m ih =>
      rw [stepR]
      exact PositiveBraid.mul ⟨v, rfl⟩ (hd _ ih)
  have eq : R q = delta n := by unfold R; rw [hv, mul_inv_cancel_right]
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hq.ne'
  rw [← eq, stepR, Below, inv_mul_cancel_left]
  exact hd _ (pos m)

/-- The word divides the half twist and is a twisted root of it. -/
def Layer {n : ℕ} (d : Br n) (q : ℕ) (v : W n) : Prop :=
  wordValue v ≪ᵦ delta n ∧ (wordValue v * d) ^ q = delta n * d ^ q

private theorem route_append {n : ℕ} (v w : W n) (i : ℕ) :
    route (v ++ w) i = route v (route w i) := by
  simp only [route, List.map_append, List.prod_append]; rfl

private theorem route_snoc {n : ℕ} (v : W n) (j : Fin (n - 1)) (i : ℕ) :
    route (v ++ [j]) i = route v (hop j.val i) := by
  rw [route_append]; rfl

private theorem route_congr {n : ℕ} {v w : W n} (h : wordValue v = wordValue w) :
    route v = route w := by
  funext i
  obtain ⟨a, ha⟩ := track_route v i 0
  obtain ⟨b, hb⟩ := track_route w i 0
  have he := ha 0
  rw [track_congr h, hb] at he
  exact congrArg Prod.fst he.symm

private theorem hop_order (k i j : ℕ) (h : i < j) (hne : ¬(i = k ∧ j = k + 1)) :
    hop k i < hop k j := by simp only [Equiv.swap_apply_def]; split_ifs <;> omega

private theorem track_no_flip {n : ℕ} (v : W n) (i j c : ℕ) (h : i < j)
    (hz : (track v (i, j, c)).2.2 = 0) : route v i < route v j := by
  induction v with
  | nil => exact h
  | cons k v ih =>
    obtain ⟨a, ha⟩ := track_route v i j
    change (step k.val (track v (i, j, c))).2.2 = 0 at hz
    rw [ha] at hz
    simp only [step, Nat.add_eq_zero_iff] at hz
    change hop k.val (route v i) < hop k.val (route v j)
    apply hop_order
    · apply ih
      rw [ha]; exact Nat.add_eq_zero_iff.mpr hz.1
    · intro he
      have hx := hz.2
      simp [tick, he] at hx

private theorem simple_end {n : ℕ} (v : W n) (j : Fin (n - 1))
    (hs : wordValue (v ++ [j]) ≪ᵦ delta n) : route v j.val < route v (j.val + 1) := by
  obtain ⟨u, hu⟩ := bWord hs
  obtain ⟨t, ht⟩ := delta_normalizes n _ (show PositiveBraid (wordValue u) from ⟨u, rfl⟩)
  have he : wordValue (t ++ (v ++ [j])) = delta n := by
    rw [wordValue_append, ht]
    apply mul_right_cancel (b := wordValue u)
    rw [mul_assoc, ← hu, inv_mul_cancel_right]
  obtain ⟨z, hz, htr⟩ := track_half n (n - 1) le_rfl
  have hh := track_congr (he.trans hz.symm)
  have h₀ : (track z (j.val + 1, j.val, 0)).2.2 = 0 := by rw [htr]; simp
  rw [← hh, track_mul, track_mul] at h₀
  change (track t (track v (step j.val (j.val + 1, j.val, 0)))).2.2 = 0 at h₀
  have hstep : step j.val (j.val + 1, j.val, 0) = (j.val, j.val + 1, 0) := by simp [step, tick]
  obtain ⟨b, hb⟩ := track_route v j.val (j.val + 1)
  obtain ⟨a, ha⟩ := track_route t (route v j.val) (route v (j.val + 1))
  rw [hstep, hb, ha] at h₀
  apply track_no_flip v _ _ 0 (by omega)
  rw [hb]
  exact (Nat.add_eq_zero_iff.mp h₀).1

private theorem snoc_value {n : ℕ} (v : W n) (i : Fin (n - 1)) :
    wordValue (v ++ [i]) = wordValue v * atom i := by
  rw [wordValue_append, wordValue_cons, wordValue_nil, mul_one]

private theorem snoc_below {n : ℕ} (v : W n) (i : Fin (n - 1))
    (h : wordValue (v ++ [i]) ≪ᵦ delta n) : wordValue v ≪ᵦ delta n := by
  rw [snoc_value] at h
  exact bTrans (bStep _ i) h

private theorem hop_descent (f : ℕ → ℕ) (j k : ℕ) (hne : k ≠ j)
    (hj : f j < f (j + 1)) (hk : f (Equiv.swap j (j + 1) (k + 1)) < f (hop j k)) :
    f (k + 1) < f k ∧ ((j + 1 = k ∨ k + 1 = j) → f (hop k (j + 1)) < f (hop k j)) := by
  by_cases h : j + 1 = k
  · subst k
    simp [Equiv.swap_apply_def, show j + 1 + 1 ≠ j by omega, show j ≠ j + 1 + 1 by omega] at hk ⊢
    omega
  by_cases h' : k + 1 = j
  · subst j
    simp [Equiv.swap_apply_def, show k + 1 + 1 ≠ k by omega, show k ≠ k + 1 + 1 by omega] at hk ⊢
    omega
  have h₁ : hop j (k + 1) = k + 1 := by simp only [Equiv.swap_apply_def]; split_ifs <;> omega
  have h₂ : hop j k = k := by simp only [Equiv.swap_apply_def]; split_ifs <;> omega
  rw [h₁, h₂] at hk
  exact ⟨hk, by intro; omega⟩

private theorem simple_descent {n : ℕ} (v : W n) (hs : wordValue v ≪ᵦ delta n)
    (k : Fin (n - 1)) (hk : route v (k.val + 1) < route v k.val) :
    ∃ u : W n, wordValue v = wordValue (u ++ [k]) := by
  induction hl : v.length using Nat.strong_induction_on generalizing v k with
  | ind l ih =>
    rcases v.eq_nil_or_concat' with rfl | ⟨w, j, rfl⟩
    · change k.val + 1 < k.val at hk
      omega
    by_cases hkj : k = j
    · subst k; exact ⟨w, rfl⟩
    rw [route_snoc, route_snoc] at hk
    obtain ⟨he, hf⟩ := hop_descent (route w) j.val k.val (fun e => hkj (Fin.ext e))
      (simple_end w j hs) hk
    have hws := snoc_below w j hs
    simp only [List.length_append, List.length_cons, List.length_nil] at hl
    obtain ⟨u, hu⟩ := ih w.length (by omega) w hws k he rfl
    by_cases had : j.val + 1 = k.val ∨ k.val + 1 = j.val
    · have hj := hf had
      rw [route_congr hu, route_snoc, route_snoc, Equiv.swap_apply_self,
        Equiv.swap_apply_self] at hj
      have hul := (word_rel _ _ hu).length
      rw [hu] at hws
      simp only [List.length_append, List.length_cons, List.length_nil] at hul
      obtain ⟨t, ht⟩ := ih u.length (by omega) u (snoc_below _ _ hws) j hj rfl
      have hr : atom j * atom k * atom j = atom k * atom j * atom k := by
        rcases had with h | h
        · exact braid_adjacent _ _ h
        · exact (braid_adjacent _ _ h).symm
      refine ⟨(t ++ [k]) ++ [j], ?_⟩
      rw [snoc_value, hu, snoc_value, ht]
      simp only [snoc_value, mul_assoc]
      simpa only [mul_assoc] using congrArg (wordValue t * ·) hr
    · have hr : atom k * atom j = atom j * atom k := by
        rcases lt_or_gt_of_ne hkj with h | h
        · exact braid_far k j (by omega)
        · exact (braid_far j k (by omega)).symm
      exact ⟨u ++ [j], by rw [snoc_value, hu, snoc_value, snoc_value, snoc_value,
        mul_assoc, hr, mul_assoc]⟩

/-- Positive left divisors of the half twist with the same permutation are equal as braids. -/
theorem simple_unique {n : ℕ} (v w : W n) (hv : wordValue v ≪ᵦ delta n)
    (hw : wordValue w ≪ᵦ delta n) (h : route v = route w) : wordValue v = wordValue w := by
  induction hl : v.length using Nat.strong_induction_on generalizing v w with
  | ind l ih =>
    have descent (z : W n) (k : Fin (n - 1)) (hz : wordValue (z ++ [k]) ≪ᵦ delta n) :
        route (z ++ [k]) (k.val + 1) < route (z ++ [k]) k.val := by
      rw [route_snoc, route_snoc]
      simpa using simple_end z k hz
    rcases v.eq_nil_or_concat' with rfl | ⟨t, k, rfl⟩
    · rcases w.eq_nil_or_concat' with rfl | ⟨u, k, rfl⟩
      · rfl
      have he := descent u k hw
      rw [← h] at he
      change k.val + 1 < k.val at he
      omega
    have he := descent t k hv
    rw [h] at he
    obtain ⟨u, hu⟩ := simple_descent _ hw k he
    rw [hu] at hw ⊢
    rw [route_congr hu] at h
    have hr : route t = route u := by
      funext i
      have h₀ := congrArg (fun f : Function.End ℕ => f (hop k.val i)) h
      simpa only [route_snoc, Equiv.swap_apply_self] using h₀
    rw [snoc_value, snoc_value, ih t.length (by simp at hl; omega) t u (snoc_below t k hv)
      (snoc_below u k hw) hr rfl]

section SimplePermutations

/-- The transposition of the two strands of a generator. -/
def transposition {n : ℕ} (j : Fin (n - 1)) : Equiv.Perm (Fin n) :=
  Equiv.swap (lo j) (up j)

/-- The permutation of the strands given by a word. -/
def strands {n : ℕ} (v : W n) : Equiv.Perm (Fin n) := (v.map transposition).prod

/-- The transposition of a generator, on natural numbers. -/
private theorem transposition_val {n : ℕ} (k : Fin (n - 1)) (i : Fin n) :
    (transposition k i).val = hop k.val i.val := by
  simp only [transposition, lo, up, Equiv.swap_apply_def, ← Fin.val_inj]
  split_ifs <;> rfl

private theorem strands_val {n : ℕ} (v : W n) (i : Fin n) :
    (strands v i).val = route v i.val := by
  induction v with
  | nil => rfl
  | cons j v ih =>
    change (transposition j (strands v i)).val = _
    rw [transposition_val, ih]
    rfl

/-- The permutation of a concatenated word is the product. -/
theorem strands_mul {n : ℕ} (v w : W n) : strands (v ++ w) = strands v * strands w := by
  simp only [strands, List.map_append, List.prod_append]

/-- The permutation of the strands of a braid. -/
abbrev strandMap (n : ℕ) : Br n →* Equiv.Perm (Fin n) := fp n

private theorem strandMap_atom {n : ℕ} (i : Fin (n - 1)) :
    strandMap n (atom i) = transposition i := by
  have h : (atom i : BraidGroup n) = sg n i.val := (standardGenerator_of i).symm
  ext j
  rw [transposition_val, ← pmn_sg i.isLt, ← h]
  rfl

/-- The permutation of a braid is that of any word for it. -/
theorem strand_word {n : ℕ} (v : W n) : strandMap n (wordValue v) = strands v := by
  induction v with
  | nil => rw [wordValue_nil, map_one]; rfl
  | cons i v ih =>
    rw [wordValue_cons, map_mul, ih]
    rw [strandMap_atom]; rfl

/-- Two braids are conjugate by a braid with the given permutation. -/
def Lifts {n : ℕ} (p : Equiv.Perm (Fin n)) (x y : Br n) : Prop :=
  ∃ g : Br n, strandMap n g = p ∧ g * x * g⁻¹ = y

/-- Conjugations with prescribed permutations compose. -/
theorem Lifts.trans {n : ℕ} {p r : Equiv.Perm (Fin n)} {x y z : Br n}
    (h : Lifts p x y) (h' : Lifts r y z) : Lifts (r * p) x z := by
  obtain ⟨g, rfl, hg⟩ := h
  obtain ⟨c, rfl, hc⟩ := h'
  refine ⟨c * g, map_mul _ _ _, ?_⟩
  rw [← hc, ← hg, mul_inv_rev]
  simp only [mul_assoc]

/-- Every braid is conjugate to itself by a pure braid. -/
theorem Lifts.refl {n : ℕ} (x : Br n) : Lifts 1 x x :=
  ⟨1, map_one _, by simp⟩

/-- A braid conjugating `x` to `y` and inducing `p` witnesses that `x` and `y` are conjugate. -/
theorem Lifts.isConj {n : ℕ} {p : Equiv.Perm (Fin n)} {x y : Br n}
    (h : Lifts p x y) : IsConj x y := by
  obtain ⟨g, _, hg⟩ := h
  exact isConj_iff.mpr ⟨g, hg⟩

/-- If a braid inducing `p` conjugates `x` to `y`, then `p` conjugates their strand permutations. -/
theorem Lifts.equiv {n : ℕ} {p : Equiv.Perm (Fin n)} {x y : Br n}
    (h : Lifts p x y) : p * strandMap n x * p⁻¹ = strandMap n y := by
  obtain ⟨g, rfl, rfl⟩ := h
  rw [map_mul, map_mul, map_inv]

private theorem strands_snoc {n : ℕ} (v : W n) (k : Fin (n - 1)) :
    strands (v ++ [k]) = strands v * transposition k := by
  rw [strands_mul]; simp [strands]

private theorem strands_outside {n : ℕ} (v : W n) (i : ℕ) (hi : n ≤ i) : route v i = i := by
  induction v with
  | nil => rfl
  | cons j v ih =>
    change hop j.val (route v i) = i
    have := j.isLt
    rw [ih]
    simp only [Equiv.swap_apply_def]
    split_ifs <;> omega

/-- Words with the same strand permutation move all positions alike. -/
theorem route_of_strands {n : ℕ} {v w : W n} (h : strands v = strands w) :
    route v = route w := by
  funext i
  rcases lt_or_ge i n with hi | hi
  · exact (strands_val v ⟨i, hi⟩).symm.trans (by rw [h, strands_val])
  · rw [strands_outside _ _ hi, strands_outside _ _ hi]

/-- The strand permutation depends only on the braid. -/
theorem strands_congr {n : ℕ} {v w : W n} (h : wordValue v = wordValue w) :
    strands v = strands w := by
  ext i
  rw [strands_val, strands_val, route_congr h]

/-- The reversal of the strands. -/
abbrev rho (n : ℕ) : Equiv.Perm (Fin n) := Fin.revPerm

/-- The half twist reverses the strands. -/
theorem strands_delta {n : ℕ} (v : W n) (h : wordValue v = delta n) :
    strands v = rho n := by
  obtain ⟨z, hz, ht⟩ := track_half n (n - 1) le_rfl
  rw [strands_congr (h.trans hz.symm)]
  ext i
  obtain ⟨b, hb⟩ := track_route z i.val i.val
  have he := hb 0
  rw [ht] at he
  rw [strands_val, ← show flipN (n - 1) i.val = route z i.val from congrArg Prod.fst he]
  change flipN (n - 1) i.val = n - (i.val + 1)
  unfold flipN
  split_ifs <;> omega

/-- The reversed word has the inverse permutation. -/
theorem strands_rev {n : ℕ} (v : W n) : strands v.reverse = (strands v)⁻¹ := by
  unfold strands transposition
  simp [List.map_reverse, List.prod_reverse_noncomm, List.map_map, Function.comp_def]

private theorem reverse_rel {n : ℕ} {v w : W n} (h : wordValue v = wordValue w) :
    wordValue v.reverse = wordValue w.reverse := by
  have he := word_rel _ _ h (MulOpposite (Br n)) (fun i => MulOpposite.op (atom i))
    (fun i j hij => by
      apply MulOpposite.unop_injective
      simp only [MulOpposite.unop_mul, MulOpposite.unop_op, ← mul_assoc]
      exact braid_adjacent _ _ hij)
    (fun i j hij => by
      apply MulOpposite.unop_injective
      simp only [MulOpposite.unop_mul, MulOpposite.unop_op]
      exact (braid_far _ _ hij).symm)
  have aux (u : W n) : MulOpposite.unop (u.map fun i => MulOpposite.op (atom i)).prod =
      wordValue u.reverse := by
    induction u with
    | nil => rfl
    | cons i u ih =>
      rw [List.map_cons, List.prod_cons, MulOpposite.unop_mul, MulOpposite.unop_op,
        List.reverse_cons, snoc_value, ih]
  rw [← aux, ← aux, he]

private theorem delta_rev {n : ℕ} (v : W n) (h : wordValue v = delta n) :
    wordValue v.reverse = delta n := by
  have desc (m : ℕ) (hm : m ≤ n - 1) : ∃ u : W n, wordValue u = descending n m ∧
      wordValue u.reverse = ascending n m := by
    induction m with
    | zero => exact ⟨[], rfl, rfl⟩
    | succ m ih =>
      let i : Fin (n - 1) := ⟨m, hm⟩
      obtain ⟨u, hu, hu'⟩ := ih (by omega)
      exact ⟨i :: u, by rw [wordValue_cons, hu, descending, standardGenerator_of i],
        by rw [List.reverse_cons, snoc_value, hu', ascending, standardGenerator_of i]⟩
  have half (m : ℕ) (hm : m ≤ n - 1) : ∃ u : W n, wordValue u = halfTwist n m ∧
      wordValue u.reverse = halfTwist n m := by
    induction m with
    | zero => exact ⟨[], rfl, rfl⟩
    | succ m ih =>
      obtain ⟨u, hu, hu'⟩ := ih (by omega)
      obtain ⟨t, ht, ht'⟩ := desc (m + 1) hm
      exact ⟨u ++ t, by rw [wordValue_append, hu, ht, halfTwist], by
        rw [List.reverse_append, wordValue_append, ht', hu', halfTwist_ascending n m hm]⟩
  obtain ⟨u, hu, hu'⟩ := half (n - 1) le_rfl
  exact (reverse_rel (h.trans hu.symm)).trans hu'

/-- Reversing the strands twice does nothing. -/
theorem rho_mul (n : ℕ) : rho n * rho n = 1 := by
  ext i : 1
  change Fin.rev (Fin.rev i) = i
  exact Fin.rev_rev i

/-- The permutation of the half twist is the reversal. -/
theorem strand_delta (n : ℕ) : strandMap n (delta n) = rho n := by
  obtain ⟨v, hv⟩ := positive_halfTwist n (n - 1)
  change wordValue v = delta n at hv
  rw [← hv, strand_word, strands_delta _ hv]

/-- The full twist is a pure braid. -/
theorem strand_full (n : ℕ) : strandMap n (centralTwist n) = 1 := by
  change strandMap n ((delta n) ^ 2) = _
  rw [map_pow, strand_delta, pow_two, rho_mul]

private theorem rho_fix_unique {n : ℕ} (i j : Fin n) (hi : rho n i = i) (hj : rho n j = j) :
    i = j := by
  have hi' : n - (i.val + 1) = i.val := congrArg Fin.val hi
  have hj' : n - (j.val + 1) = j.val := congrArg Fin.val hj
  omega

private theorem square_support {n : ℕ} (x : Equiv.Perm (Fin n)) (h : x ^ 2 = rho n) :
    x.support = (rho n).support := by
  ext i
  rw [Equiv.Perm.mem_support, Equiv.Perm.mem_support, not_iff_not]
  constructor
  · intro hi
    rw [← h, pow_two, Equiv.Perm.mul_apply, hi, hi]
  · intro hi
    apply rho_fix_unique _ _ _ hi
    change (rho n * x) i = _
    rw [← h, pow_mul_comm', h, Equiv.Perm.mul_apply, hi]

private theorem square_type {n : ℕ} (x : Equiv.Perm (Fin n)) (h : x ^ 2 = rho n) :
    x.cycleType = Multiset.replicate x.cycleType.card 4 := by
  have h₄ : x ^ 4 = 1 := by
    rw [show 4 = 2 * 2 from rfl, pow_mul, h, pow_two, rho_mul]
  apply Multiset.eq_replicate.mpr
  refine ⟨rfl, ?_⟩
  intro m hm
  have hm' := Equiv.Perm.two_le_of_mem_cycleType hm
  have hd := (Equiv.Perm.dvd_of_mem_cycleType hm).trans (orderOf_dvd_of_pow_eq_one h₄)
  have hle := Nat.le_of_dvd (by decide : 0 < 4) hd
  have hne : m ≠ 2 := by
    intro h₂
    obtain ⟨c, t, he, hct, hc, hcard⟩ := Equiv.Perm.mem_cycleType_iff.mp hm
    have hc₂ : c ^ 2 = 1 := by rw [← h₂, ← hcard, ← hc.orderOf, pow_orderOf_eq_one]
    obtain ⟨i, hi, _⟩ := hc
    have ht : t i = i := (hct i).resolve_left hi
    have hxi : x i ≠ i := by rwa [he, Equiv.Perm.mul_apply, ht]
    have hx' : i ∈ x.support := Equiv.Perm.mem_support.mpr hxi
    rw [square_support x h, Equiv.Perm.mem_support, ← h, he, hct.commute.mul_pow,
      hc₂, one_mul, pow_two, Equiv.Perm.mul_apply, ht, ht] at hx'
    contradiction
  interval_cases m <;> first | rfl | contradiction

private theorem square_perm_conj {n : ℕ} (x y : Equiv.Perm (Fin n))
    (hx : x ^ 2 = rho n) (hy : y ^ 2 = rho n) : IsConj x y := by
  have hs : x.cycleType.sum = y.cycleType.sum := by
    rw [Equiv.Perm.sum_cycleType, Equiv.Perm.sum_cycleType, square_support x hx,
      square_support y hy]
  rw [Equiv.Perm.isConj_iff_cycleType_eq, square_type x hx, square_type y hy]
  rw [square_type x hx, square_type y hy, Multiset.sum_replicate, Multiset.sum_replicate,
    smul_eq_mul, smul_eq_mul] at hs
  rw [Nat.eq_of_mul_eq_mul_right (by decide : 0 < 4) hs]

/-- The permutation reverses the order of the two strands of a generator. -/
def Falls {n : ℕ} (x : Equiv.Perm (Fin n)) (i : Fin (n - 1)) :=
  x (up i) < x (lo i)

/-- Descents of a permutation of `Fin n` commuting with reversal are closed under reflection. -/
theorem falls_mirror {n : ℕ} {x : Equiv.Perm (Fin n)} (hc : Commute x (rho n))
    (i : Fin (n - 1)) (hi : Falls x i) : Falls x (mirror i) := by
  have hlo : lo (mirror i) = rho n (up i) := by
    apply Fin.ext
    change n - 1 - (i.val + 1) = n - (i.val + 1 + 1)
    omega
  have hup : up (mirror i) = rho n (lo i) := by
    apply Fin.ext
    change n - 1 - (i.val + 1) + 1 = n - (i.val + 1)
    omega
  unfold Falls
  rw [hlo, hup, ← Equiv.Perm.mul_apply, ← Equiv.Perm.mul_apply, hc.eq,
    Equiv.Perm.mul_apply, Equiv.Perm.mul_apply]
  change n - ((x (lo i)).val + 1) < n - ((x (up i)).val + 1)
  unfold Falls at hi
  omega

/-- Every nonidentity permutation of the finite ordered set `Fin n` has a descent. -/
theorem falls_exists {n : ℕ} (x : Equiv.Perm (Fin n)) (hx : x ≠ 1) :
    ∃ i : Fin (n - 1), Falls x i := by
  by_contra! h
  apply hx
  apply (Equiv.Perm.monotone_iff x).mp
  cases n with
  | zero => intro i; exact Fin.elim0 i
  | succ m =>
    apply Fin.monotone_iff_le_succ.mpr
    intro j
    exact le_of_not_gt (h j)

/-- A weight that drops when a descent is removed. -/
def energy {n : ℕ} (x : Equiv.Perm (Fin n)) :=
  ∑ i : Fin n, (n - i.val) * (x i).val

private theorem energy_swap {n : ℕ} (x : Equiv.Perm (Fin n)) (i j : Fin n)
    (hij : i < j) (h : x j < x i) : energy (x * Equiv.swap i j) < energy x := by
  have hi : i ∈ Finset.univ := Finset.mem_univ _
  have hj : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hij.ne', Finset.mem_univ _⟩
  unfold energy
  rw [← Finset.add_sum_erase _ _ hi, ← Finset.add_sum_erase _ _ hi,
    ← Finset.add_sum_erase _ _ hj, ← Finset.add_sum_erase _ _ hj]
  have he : ∀ k ∈ (Finset.univ.erase i).erase j, (n - k.val) * ((x * Equiv.swap i j) k).val =
      (n - k.val) * (x k).val := by
    intro k hk
    obtain ⟨hj', hi'⟩ := Finset.mem_erase.mp hk
    rw [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne (Finset.mem_erase.mp hi').1 hj']
  rw [Finset.sum_congr rfl he, ← add_assoc, ← add_assoc, add_lt_add_iff_right,
    Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, Equiv.swap_apply_left, Equiv.swap_apply_right]
  have h₁ : n - j.val < n - i.val := by omega
  have h₂ : (x j).val < (x i).val := h
  nlinarith

/-- For `i ≤ j`, a word for the least common multiple of the two generators. -/
def foldWord {n : ℕ} (i j : Fin (n - 1)) : W n :=
  if i = j then [i] else if i.val + 1 = j.val then [i, j, i] else [i, j]

private theorem fold_prefix {n : ℕ} (i j : Fin (n - 1)) (hle : i ≤ j) (x : Br n)
    (hi : atom i ≪ᵦ x) (hj : atom j ≪ᵦ x) : wordValue (foldWord i j) ≪ᵦ x := by
  unfold foldWord
  split_ifs with he h
  · simpa only [wordValue_cons, wordValue_nil, mul_one, atom] using hi
  · obtain ⟨v, hv, he'⟩ := bTwo i j (by omega) x hi hj
    rw [hv]
    simp only [wordValue_cons, wordValue_nil, mul_one, mul_assoc]
    exact (bLeft _).mpr ((bLeft _).mpr (he' h))
  · obtain ⟨v, hv, _⟩ := bTwo i j (by omega) x hi hj
    rw [hv]
    simp only [wordValue_cons, wordValue_nil, mul_one]
    rw [Below, inv_mul_cancel_left]
    exact ⟨v, rfl⟩

/-- For `i ≤ j`, the common-multiple word spells the same braid when reversed. -/
theorem fold_rev {n : ℕ} (i j : Fin (n - 1)) (hle : i ≤ j) :
    wordValue (foldWord i j).reverse = wordValue (foldWord i j) := by
  unfold foldWord
  split_ifs with he h
  · rfl
  · rfl
  · exact (positiveEq_far i j (by omega) []).value.symm

/-- For `i ≤ j = mirror i`, the braid of `foldWord i j` commutes with the half twist. -/
theorem fold_comm {n : ℕ} (i j : Fin (n - 1)) (hle : i ≤ j) (hj : j = mirror i) :
    Commute (wordValue (foldWord i j)) (delta n) := by
  have hi : i = mirror j := by rw [hj]; exact (Fin.rev_rev i).symm
  have h₁ := delta_atom i
  have h₂ := delta_atom j
  rw [← hj] at h₁
  rw [← hi] at h₂
  unfold foldWord
  split_ifs with he h
  · subst j
    change atom i * 1 * delta n = delta n * (atom i * 1)
    rw [mul_one, h₁, ← he]
  · have hr : atom i * (atom j * atom i) = atom j * (atom i * atom j) := by
      rw [← mul_assoc, ← mul_assoc, braid_adjacent i j h]
    change atom i * (atom j * (atom i * 1)) * delta n = _
    simp only [wordValue_cons, wordValue_nil, mul_one]
    unfold atom at *
    rw [← mul_assoc (delta n), h₁, mul_assoc _ (delta n), ← mul_assoc (delta n), h₂,
      mul_assoc _ (delta n), h₁, hr]
    simp only [mul_assoc]
  · have hr : atom i * atom j = atom j * atom i := braid_far _ _ (by omega)
    change atom i * (atom j * 1) * delta n = delta n * (atom i * (atom j * 1))
    rw [mul_one, ← mul_assoc (delta n), h₁, mul_assoc _ (delta n), h₂, hr, mul_assoc]

/-- Removing a descent lowers the weight. -/
theorem energy_step {n : ℕ} (x : Equiv.Perm (Fin n)) (i : Fin (n - 1)) (h : Falls x i) :
    energy (x * transposition i) < energy x :=
  energy_swap x (lo i) (up i) (Nat.lt_succ_self _) h

/-- Removing two descents `i ≤ j` with the word `foldWord i j` lowers the weight. -/
theorem energy_fold {n : ℕ} (x : Equiv.Perm (Fin n)) (i j : Fin (n - 1)) (hle : i ≤ j)
    (hi : Falls x i) (hj : Falls x j) : energy (x * strands (foldWord i j)) < energy x := by
  have ii := energy_step x i hi
  have aux (k : Fin (n - 1)) (u : W n) : strands (k :: u) = transposition k * strands u := rfl
  unfold foldWord
  split_ifs with he h
  · exact ii
  · have e : up i = lo j := Fin.ext h
    have lt : lo i < up j := by change i.val < j.val + 1; omega
    have le : up i < up j := by change i.val + 1 < j.val + 1; omega
    have lt' : lo i < up i := Nat.lt_succ_self _
    have se : strands (n := n) [i, j, i] = Equiv.swap (lo i) (up j) := by
      change Equiv.swap (lo i) (up i) * (Equiv.swap (lo j) (up j) *
        (Equiv.swap (lo i) (up i) * 1)) = _
      rw [mul_one, ← e]
      ext t : 1
      simp only [Equiv.Perm.mul_apply, Equiv.swap_apply_def]
      split_ifs <;> grind
    rw [se]
    unfold Falls at hi hj
    rw [← e] at hj
    exact energy_swap _ _ _ lt (lt_trans hj hi)
  · have h₀ : i.val + 1 < j.val := by omega
    have hh : Falls (x * transposition i) j := by
      change (x * Equiv.swap (lo i) (up i)) (up j) < (x * Equiv.swap (lo i) (up i)) (lo j)
      have h₁ : lo i < lo j := by change i.val < j.val; omega
      have h₂ : up i < lo j := h₀
      have h₃ : lo j < up j := Nat.lt_succ_self _
      rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply,
        Equiv.swap_apply_of_ne_of_ne (h₁.trans h₃).ne' (h₂.trans h₃).ne',
        Equiv.swap_apply_of_ne_of_ne h₁.ne' h₂.ne']
      exact hj
    rw [aux, ← mul_assoc]
    exact lt_trans (energy_step _ j hh) ii

private theorem square_properties {n : ℕ} (v : W n) (hv : wordValue v ^ 2 = delta n) :
    wordValue v ≪ᵦ delta n ∧ wordValue v.reverse ^ 2 = delta n ∧ strands v ^ 2 = rho n := by
  have he : wordValue (v ++ v) = delta n := by rw [wordValue_append, ← pow_two, hv]
  refine ⟨?_, ?_, ?_⟩
  · rw [Below, ← hv, pow_two, inv_mul_cancel_left]
    exact ⟨v, rfl⟩
  · have h := delta_rev _ he
    rwa [List.reverse_append, wordValue_append, ← pow_two] at h
  · rw [pow_two, ← strands_mul]; exact strands_delta _ he

/-- If `q > 0` and `v` spells a `q`-th root of the half twist, its braid left-divides the half
twist, its reversal also spells such a root, and its permutation raised to `q` reverses the
strands. -/
theorem layer_properties {n q : ℕ} (hq : 0 < q) (v : W n) (hv : wordValue v ^ q = delta n) :
    wordValue v ≪ᵦ delta n ∧ wordValue v.reverse ^ q = delta n ∧ strands v ^ q = rho n := by
  have he : wordValue (reps v q) = delta n := by rw [reps_value, hv]
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hq.ne'
    rw [Below, ← hv, pow_succ', inv_mul_cancel_left]
    exact ⟨reps v k, reps_value _ _⟩
  · have hr (m : ℕ) : wordValue (reps v m).reverse = wordValue v.reverse ^ m := by
      induction m with
      | zero => simp [reps, wordValue_nil]
      | succ m ih =>
        change wordValue (v ++ reps v m).reverse = _
        rw [List.reverse_append, wordValue_append, ih, pow_succ]
    rw [← hr q]; exact delta_rev _ he
  · have h₀ (m : ℕ) : strands (reps v m) = strands v ^ m := by
      induction m with
      | zero => simp [strands, reps]
      | succ m ih =>
        change strands (v ++ reps v m) = _
        rw [strands_mul, ih, pow_succ']
    rw [← h₀ q]; exact strands_delta _ he

private theorem fold_suffix {n q : ℕ} (hq : 0 < q) (v : W n) (hv : wordValue v ^ q = delta n)
    (i j : Fin (n - 1)) (hle : i ≤ j) (hj : j = mirror i) (hi : Falls (strands v) i) :
    ∃ u : W n, wordValue v = wordValue (u ++ foldWord i j) := by
  obtain ⟨hs, _, hσ⟩ := layer_properties hq v hv
  have hc : Commute (strands v) (rho n) := by rw [← hσ]; exact Commute.self_pow _ _
  have aux (k : Fin (n - 1)) (h : Falls (strands v) k) : atom k ≪ᵦ wordValue v.reverse := by
    change (strands v (up k)).val < (strands v (lo k)).val at h
    rw [strands_val, strands_val] at h
    obtain ⟨w, hw⟩ := simple_descent _ hs k h
    rw [reverse_rel hw, List.reverse_append, wordValue_append, Below]
    change PositiveBraid ((atom k)⁻¹ * (atom k * 1 * wordValue w.reverse))
    rw [mul_one, inv_mul_cancel_left]
    exact ⟨_, rfl⟩
  have hj' : Falls (strands v) j := hj.symm ▸ falls_mirror hc i hi
  obtain ⟨u, hu⟩ := bWord (fold_prefix i j hle _ (aux i hi) (aux j hj'))
  have he := reverse_rel (hu.trans (wordValue_append _ _).symm)
  rw [List.reverse_reverse, List.reverse_append, wordValue_append, fold_rev i j hle,
    ← wordValue_append] at he
  exact ⟨_, he⟩

/-- If `v` spells a `q`-th root of the half twist with `q > 0`, `i ≤ j = mirror i` and the
permutation of `v` or its inverse falls at `i`, then `v` is conjugate to another such positive root
by a braid with permutation `strands (foldWord i j)`, which intertwines their permutations in
reverse order too. -/
theorem folded_flip {n q : ℕ} (hq : 0 < q) (v : W n) (hv : wordValue v ^ q = delta n)
    (i j : Fin (n - 1)) (hle : i ≤ j) (hj : j = mirror i)
    (hstep : Falls (strands v) i ∨ Falls (strands v)⁻¹ i) :
    ∃ w : W n, wordValue w ^ q = delta n ∧
    Lifts (strands (foldWord i j)) (wordValue v) (wordValue w) ∧
      strands (foldWord i j) * strands w = strands v * strands (foldWord i j) := by
  let t := foldWord i j
  have hcomm : Commute (wordValue t) (delta n) := fold_comm i j hle hj
  have hinv : (strands t)⁻¹ = strands t := by
    rw [← strands_rev]
    exact strands_congr (fold_rev i j hle)
  have ends : (∃ u : W n, wordValue v = wordValue (u ++ t)) ∨
      (∃ u : W n, wordValue v = wordValue (t ++ u)) := by
    rcases hstep with hf | hf
    · exact Or.inl (fold_suffix hq v hv i j hle hj hf)
    obtain ⟨_, hr, _⟩ := layer_properties hq v hv
    have hrev : Falls (strands v.reverse) i := by rw [strands_rev]; exact hf
    obtain ⟨u, hu⟩ := fold_suffix hq _ hr i j hle hj hrev
    have he := reverse_rel hu
    rw [List.reverse_reverse, List.reverse_append, wordValue_append, fold_rev i j hle,
      ← wordValue_append] at he
    exact Or.inr ⟨_, he⟩
  rcases ends with ⟨u, hu⟩ | ⟨u, hu⟩
  · refine ⟨t ++ u, ?_, ?_, ?_⟩
    · have hh : wordValue (t ++ u) = wordValue t * wordValue v * (wordValue t)⁻¹ := by
        rw [hu, wordValue_append, wordValue_append, ← mul_assoc, mul_inv_cancel_right]
      rw [hh, conj_pow, hv, hcomm.eq, mul_inv_cancel_right]
    · refine ⟨wordValue t, strand_word t, ?_⟩
      rw [hu, wordValue_append, wordValue_append, ← mul_assoc, mul_inv_cancel_right]
    · rw [strands_congr hu, strands_mul, strands_mul]
      change strands t * (strands t * strands u) = strands u * strands t * strands t
      have h₀ : strands t * strands t = 1 := by
        calc
          _ = (strands t)⁻¹ * strands t := by rw [hinv]
          _ = 1 := inv_mul_cancel _
      rw [← mul_assoc, mul_assoc (strands u), h₀, one_mul, mul_one]
  · refine ⟨u ++ t, ?_, ?_, ?_⟩
    · have hh : wordValue (u ++ t) = (wordValue t)⁻¹ * wordValue v * ((wordValue t)⁻¹)⁻¹ := by
        rw [hu, wordValue_append, wordValue_append, inv_inv, inv_mul_cancel_left]
      rw [hh, conj_pow, hv, (Commute.inv_left_iff.mpr hcomm).eq, mul_inv_cancel_right]
    · refine ⟨(wordValue t)⁻¹, ?_, ?_⟩
      · rw [map_inv, strand_word, hinv]
      · rw [hu, wordValue_append, wordValue_append, inv_inv, inv_mul_cancel_left]
    · rw [strands_congr hu, strands_mul, strands_mul, mul_assoc]

/-- Positive square roots of the half twist are conjugate. -/
theorem square_lift {n : ℕ} (v w : W n) (hv : wordValue v ^ 2 = delta n)
    (hw : wordValue w ^ 2 = delta n) : IsConj (wordValue v) (wordValue w) := by
  have hσ := (square_properties v hv).2.2
  have hτ := (square_properties w hw).2.2
  obtain ⟨x, hx⟩ := isConj_iff.mp (square_perm_conj _ _ hσ hτ)
  rw [mul_inv_eq_iff_eq_mul] at hx
  clear hσ
  induction he : energy x using Nat.strong_induction_on generalizing v x with
  | ind e ih =>
    by_cases h₀ : x = 1
    · rw [h₀, one_mul, mul_one] at hx
      rw [simple_unique _ _ (square_properties v hv).1 (square_properties w hw).1
        (route_of_strands hx)]
    have hc : Commute x (rho n) := by
      have h' := (square_properties v hv).2.2
      change x * rho n = rho n * x
      calc
        _ = x * strands v ^ 2 := by rw [h']
        _ = strands w ^ 2 * x := by
          rw [pow_two, pow_two, ← mul_assoc, hx, mul_assoc, hx, mul_assoc]
        _ = _ := by rw [hτ]
    obtain ⟨i, hi⟩ := falls_exists x h₀
    have aux (a b : Fin (n - 1)) (hab : a ≤ b) (hb : b = mirror a)
        (fa : Falls x a) (fb : Falls x b) : IsConj (wordValue v) (wordValue w) := by
      have hstep : Falls (strands v) a ∨ Falls (strands v)⁻¹ a := by
        by_cases hf : Falls (strands v) a
        · exact Or.inl hf
        right
        have hin : (strands v)⁻¹ = rho n * strands v := by
          apply mul_right_cancel (b := strands v)
          rw [inv_mul_cancel, mul_assoc, ← pow_two, (square_properties v hv).2.2, rho_mul]
        have hlt : strands v (lo a) < strands v (up a) :=
          lt_of_le_of_ne (le_of_not_gt hf) ((strands v).injective.ne
            (show lo a < up a from Nat.lt_succ_self _).ne)
        unfold Falls
        rw [hin, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply]
        change n - ((strands v (up a)).val + 1) < n - ((strands v (lo a)).val + 1)
        omega
      obtain ⟨z, hz, hvz, ht⟩ := folded_flip (by decide) v hv a b hab hb hstep
      have ht' : (x * strands (foldWord a b)) * strands z =
          strands w * (x * strands (foldWord a b)) := by
        rw [mul_assoc, ht, ← mul_assoc, hx, mul_assoc]
      exact hvz.isConj.trans (ih _ ((energy_fold _ _ _ hab fa fb).trans_eq he) z hz _ ht' rfl)
    have hm := falls_mirror hc i hi
    rcases le_total i (mirror i) with h | h
    · exact aux i (mirror i) h rfl hi hm
    · exact aux (mirror i) i h (by simp [mirror]) hm hi

private theorem strands_reps {n : ℕ} (v : W n) (k : ℕ) : strands (reps v k) = strands v ^ k := by
  induction k with
  | zero => simp [strands, reps]
  | succ k ih =>
    change strands (v ++ reps v k) = _
    rw [strands_mul, ih, pow_succ']

private theorem strands_pow_val {n : ℕ} (v : W n) (k : ℕ) (i : Fin n) :
    ((strands v ^ k) i).val = (route v ^ k) i.val := by
  rw [← strands_reps, strands_val, route_pow]

/-- The `k`-th power is trivial, and `k` divides every exponent whose power fixes two points. -/
def PairOrder {α : Type} (k : ℕ) (x : Equiv.Perm α) : Prop :=
  x ^ k = 1 ∧ ∀ i j : α, i ≠ j → ∀ m : ℕ, (x ^ m) i = i → (x ^ m) j = j → k ∣ m

/-- The permutation of a positive `k`-th root of the full twist satisfies `PairOrder k`. -/
theorem strands_pair {n k : ℕ} (v : W n)
    (hv : wordValue v ^ k = centralTwist n) : PairOrder k (strands v) := by
  constructor
  · have he := congrArg (strandMap n) hv
    rwa [map_pow, strand_word, strand_full] at he
  · intro i j hij m hi hj
    exact pair_period v hv i.val j.val i.isLt j.isLt (fun he => hij (Fin.ext he)) m
      ((strands_pow_val v m i).symm.trans (congrArg Fin.val hi))
      ((strands_pow_val v m j).symm.trans (congrArg Fin.val hj))

private theorem pair_type {α : Type} [Fintype α] [DecidableEq α] {k : ℕ} (hk : 1 < k)
    (x : Equiv.Perm α) (h : PairOrder k x) :
    x.cycleType = Multiset.replicate (Fintype.card α / k) k := by
  have hx := h.1
  have ht (m : ℕ) (hm : m ∈ x.cycleType) : m = k := by
    have hd := (Equiv.Perm.dvd_of_mem_cycleType hm).trans (orderOf_dvd_of_pow_eq_one hx)
    have hm' := Equiv.Perm.two_le_of_mem_cycleType hm
    obtain ⟨c, t, he, hct, hc, hcard⟩ := Equiv.Perm.mem_cycleType_iff.mp hm
    have hcm : c ^ m = 1 := by rw [← hcard, ← hc.orderOf, pow_orderOf_eq_one]
    obtain ⟨i, hi, _⟩ := hc
    have ht : t i = i := (hct i).resolve_left hi
    have hti (l : ℕ) : (t ^ l) i = i := by
      induction l with
      | zero => simp
      | succ l ih => rw [pow_succ', Equiv.Perm.mul_apply, ih, ht]
    have hx₁ : x i ≠ i := by rwa [he, Equiv.Perm.mul_apply, ht]
    have hx₂ : (x ^ m) i = i := by rw [he, hct.commute.mul_pow, hcm, one_mul, hti]
    have hx₃ : (x ^ m) (x i) = x i := by
      rw [← Equiv.Perm.mul_apply, pow_mul_comm', Equiv.Perm.mul_apply, hx₂]
    have hmk := h.2 i (x i) hx₁.symm m hx₂ hx₃
    exact Nat.dvd_antisymm hd hmk
  have he : x.cycleType = Multiset.replicate x.cycleType.card k :=
    Multiset.eq_replicate.mpr ⟨rfl, ht⟩
  have hs : x.cycleType.card * k = x.support.card := by
    have hh := Equiv.Perm.sum_cycleType x
    rw [he, Multiset.sum_replicate, smul_eq_mul] at hh
    exact hh
  have hfix : x.supportᶜ.card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro i hi j hj
    simp only [Finset.mem_compl, Equiv.Perm.mem_support, not_not] at hi hj
    by_contra hne
    have hh := h.2 i j hne 1 (by rw [pow_one, hi]) (by rw [pow_one, hj])
    exact (not_le.mpr hk) (Nat.le_of_dvd (by decide : 0 < 1) hh)
  have hcard := Finset.card_add_card_compl x.support
  rw [← hs] at hcard
  have hq : Fintype.card α / k = x.cycleType.card := by
    apply Nat.div_eq_of_lt_le (by omega : x.cycleType.card * k ≤ Fintype.card α)
    rw [Nat.succ_mul]; omega
  rw [hq]
  exact he

private theorem strands_type {n k : ℕ} (hk : 1 < k) (v : W n)
    (hv : wordValue v ^ k = centralTwist n) :
    (strands v).cycleType = Multiset.replicate (n / k) k := by
  simpa only [Fintype.card_fin] using pair_type hk _ (strands_pair v hv)

private theorem pair_fiber {α : Type} {k : ℕ} (x : Equiv.Perm α) (hx : PairOrder k x)
    (P : α → Prop) (hp : ∀ i, P (x i) ↔ P i) : PairOrder k (x.subtypePerm hp) := by
  constructor
  · rw [Equiv.Perm.subtypePerm_pow]
    ext i : 1
    apply Subtype.ext
    change (x ^ k) i.val = i.val
    rw [hx.1]; rfl
  · intro i j hij m hi hj
    rw [Equiv.Perm.subtypePerm_pow] at hi hj
    exact hx.2 _ _ (fun h => hij (Subtype.ext h)) m (congrArg Subtype.val hi)
      (congrArg Subtype.val hj)

/-- The permutation respects the colours. -/
def Preserves {n : ℕ} (c : Fin n → ℕ) (x : Equiv.Perm (Fin n)) :=
  ∀ i, c (x i) = c i

/-- For `1 < k`, two permutations of `Fin n` satisfying `PairOrder k` and preserving the same
colouring are conjugate by a permutation preserving that colouring. -/
theorem colored_perm {n k : ℕ} (hk : 1 < k) (x y : Equiv.Perm (Fin n))
    (hx : PairOrder k x) (hy : PairOrder k y) (c : Fin n → ℕ)
    (cx : Preserves c x) (cy : Preserves c y) :
    ∃ p : Equiv.Perm (Fin n), Preserves c p ∧ p * x = y * p := by
  classical
  let I (a : ℕ) := {i : Fin n // c i = a}
  have aux (a : ℕ) : ∃ g : Equiv.Perm (I a), ∀ i : I a,
      (g ⟨x i, (cx i).trans i.property⟩).val = y (g i).val := by
    have ex (i : Fin n) : c (x i) = a ↔ c i = a := by rw [cx i]
    have ey (i : Fin n) : c (y i) = a ↔ c i = a := by rw [cy i]
    have h₁ := pair_type hk _ (pair_fiber x hx (fun i => c i = a) ex)
    have h₂ := pair_type hk _ (pair_fiber y hy (fun i => c i = a) ey)
    obtain ⟨g, hg⟩ := isConj_iff.mp (Equiv.Perm.isConj_iff_cycleType_eq.mpr (h₁.trans h₂.symm))
    rw [mul_inv_eq_iff_eq_mul] at hg
    exact ⟨g, fun i => congrArg Subtype.val (Equiv.congr_fun hg i)⟩
  choose G hG using aux
  let f (i : Fin n) := (G (c i) ⟨i, rfl⟩).val
  have he (a : ℕ) (i : I a) : f i.val = (G a i).val := by
    obtain ⟨i, hi⟩ := i
    subst a; rfl
  have hf : Function.Surjective f := by
    intro i
    obtain ⟨j, hj⟩ := (G (c i)).surjective ⟨i, rfl⟩
    exact ⟨j.val, by rw [he _ j, hj]⟩
  let g : Equiv.Perm (Fin n) := Equiv.ofBijective f
    ((Fintype.bijective_iff_surjective_and_card _).mpr ⟨hf, rfl⟩)
  refine ⟨g, fun i => (G (c i) ⟨i, rfl⟩).property, ?_⟩
  ext i : 1
  change f (x i) = y (f i)
  exact (he (c i) ⟨x i, cx i⟩).trans (hG (c i) ⟨i, rfl⟩)

private theorem mirror_eval {n : ℕ} (v : W n) :
    wordValue (v.map mirror) = delta n * wordValue v * (delta n)⁻¹ := by
  rw [eq_mul_inv_iff_mul_eq]
  induction v with
  | nil => rw [List.map_nil, wordValue_nil, one_mul, mul_one]
  | cons i v ih =>
    have he := delta_atom i
    rw [List.map_cons, wordValue_cons, wordValue_cons, mul_assoc, ih,
      ← mul_assoc (delta n), he, mul_assoc]

/-- For odd `q` and `Layer (delta n) q v`, the permutation `strands v * rho n` has trivial `q`-th
power and its square is the permutation of a positive `q`-th root of the full twist. -/
theorem odd_strands {n q : ℕ} (ho : Odd q) (v : W n) (hv : Layer (delta n) q v) :
    (strands v * rho n) ^ q = 1 ∧
    ∃ w : W n, wordValue w ^ q = centralTwist n ∧ strands w = (strands v * rho n) ^ 2 := by
  obtain ⟨t, ht⟩ := positive_halfTwist n (n - 1)
  change wordValue t = delta n at ht
  let a := wordValue v * delta n
  have ha : a ^ q = delta n ^ (q + 1) := by rw [pow_succ']; exact hv.2
  have ha' : wordValue (v ++ t) = a := by rw [wordValue_append, ht]
  have hσ : strands (v ++ t) = strands v * rho n := by rw [strands_mul, strands_delta t ht]
  constructor
  · have h := strands_congr (v := reps (v ++ t) q) (w := reps t (q + 1))
      (by rw [reps_value, reps_value, ha', ha, ht])
    rw [strands_reps, strands_reps, hσ, strands_delta t ht] at h
    obtain ⟨m, rfl⟩ := ho
    rw [h, show 2 * m + 1 + 1 = 2 * (m + 1) by omega, pow_mul, pow_two, rho_mul, one_pow]
  · let w := v ++ v.map mirror
    have he : wordValue w * centralTwist n = a ^ 2 := by
      unfold w a
      change wordValue (v ++ v.map mirror) * delta n ^ 2 = _
      rw [wordValue_append, mirror_eval, pow_two, pow_two]
      simp only [mul_assoc, inv_mul_cancel_left]
    refine ⟨w, ?_, ?_⟩
    · apply mul_right_cancel (b := (centralTwist n) ^ q)
      rw [← (centralTwist_commutes n (wordValue w)).symm.mul_pow, he, ← pow_mul,
        Nat.mul_comm, pow_mul, ha, ← pow_mul, Nat.mul_comm, pow_mul, pow_succ']
      rfl
    · have hh := strands_congr (v := w ++ (t ++ t)) (w := reps (v ++ t) 2) (by
        rw [wordValue_append, wordValue_append t t, ht, reps_value, ha', ← pow_two]; exact he)
      rwa [strands_mul, strands_mul t t, strands_reps, hσ, strands_delta t ht, rho_mul,
        mul_one] at hh

/-- For odd `q ≥ 2` and two words satisfying `Layer (delta n) q`, their permutations composed on
the right with reversal are conjugate. -/
theorem odd_perm_conj {n q : ℕ} (hq : 2 ≤ q) (ho : Odd q)
    (v w : W n) (hv : Layer (delta n) q v) (hw : Layer (delta n) q w) :
    IsConj (strands v * rho n) (strands w * rho n) := by
  obtain ⟨hvq, a, ha, ha'⟩ := odd_strands ho v hv
  obtain ⟨hwq, b, hb, hb'⟩ := odd_strands ho w hw
  have he := Equiv.Perm.isConj_iff_cycleType_eq.mpr
    ((strands_type (by omega) a ha).trans (strands_type (by omega) b hb).symm)
  have hh := he.pow (q / 2 + 1)
  have eq : 2 * (q / 2 + 1) = q + 1 := by obtain ⟨m, rfl⟩ := ho; omega
  rwa [ha', hb', ← pow_mul, ← pow_mul, eq, pow_succ, pow_succ, hvq, hwq, one_mul, one_mul] at hh

/-- For `2 ≤ q`, the permutations of two words satisfying `Layer 1 q` are conjugate. -/
theorem even_perm_conj {n q : ℕ} (hq : 2 ≤ q)
    (v w : W n) (hv : Layer 1 q v) (hw : Layer 1 q w) : IsConj (strands v) (strands w) := by
  have aux (u : W n) (hu : Layer 1 q u) : wordValue u ^ (2 * q) = centralTwist n := by
    have he : wordValue u ^ q = delta n := by simpa using hu.2
    rw [Nat.mul_comm, pow_mul, he]; rfl
  exact Equiv.Perm.isConj_iff_cycleType_eq.mpr
    ((strands_type (by omega) v (aux v hv)).trans (strands_type (by omega) w (aux w hw)).symm)

private theorem reverse_simple {n : ℕ} (v : W n) (hv : wordValue v ≪ᵦ delta n) :
    wordValue v.reverse ≪ᵦ delta n := by
  obtain ⟨u, hu⟩ := bWord hv
  obtain ⟨t, ht⟩ := delta_normalizes n _ (show PositiveBraid (wordValue u) from ⟨u, rfl⟩)
  have he : wordValue (t ++ v) = delta n := by
    rw [wordValue_append, ht]
    apply mul_right_cancel (b := wordValue u)
    rw [mul_assoc, ← hu, inv_mul_cancel_right]
  have hh := delta_rev _ he
  rw [List.reverse_append, wordValue_append] at hh
  rw [Below, ← hh, inv_mul_cancel_left]
  exact ⟨_, rfl⟩

private theorem twist_pair {n : ℕ} (i : Fin (n - 1)) (u : W n) :
    wordValue (i :: u) * delta n * atom i = atom i * (wordValue (u ++ [mirror i]) * delta n) := by
  rw [wordValue_cons, snoc_value, mul_assoc _ (delta n), delta_atom]
  simp only [atom, mul_assoc]

private theorem twist_motion {n q : ℕ} (hq : 0 < q) (ho : Odd q) (v w : W n)
    (hv : Layer (delta n) q v) (i : Fin (n - 1))
    (he : (wordValue v * delta n) * atom i = atom i * (wordValue w * delta n) ∨
      (wordValue w * delta n) * atom i = atom i * (wordValue v * delta n)) :
    Layer (delta n) q w ∧ Lifts (transposition i) (wordValue v * delta n) (wordValue w * delta n) ∧
      transposition i * (strands w * rho n) = (strands v * rho n) * transposition i := by
  have hs : strandMap n (atom i) = transposition i := strandMap_atom i
  have hc : Lifts (transposition i) (wordValue v * delta n) (wordValue w * delta n) := by
    rcases he with h | h
    · exact ⟨(atom i)⁻¹, by rw [map_inv, hs]; exact Equiv.symm_swap _ _,
        by rw [inv_inv, mul_assoc, h, inv_mul_cancel_left]⟩
    · exact ⟨atom i, hs, by rw [← h, mul_inv_cancel_right]⟩
  have hz (g : Br n) : Commute (delta n * delta n ^ q) g := by
    obtain ⟨m, hm⟩ := ho
    rw [← pow_succ', hm, show 2 * m + 1 + 1 = 2 * (m + 1) by omega, pow_mul]
    exact (centralTwist_commutes n g).pow_left _
  have hw : (wordValue w * delta n) ^ q = delta n * delta n ^ q := by
    obtain ⟨c, h⟩ := isConj_iff.mp hc.isConj
    rw [← h, conj_pow, hv.2, (hz c).symm.eq, mul_inv_cancel_right]
  refine ⟨⟨divides_delta hq _ (delta_normalizes n) w hw, hw⟩, hc, ?_⟩
  obtain ⟨t, ht⟩ := positive_halfTwist n (n - 1)
  change wordValue t = delta n at ht
  have move (a b : W n) (h : wordValue a * delta n * atom i = atom i * (wordValue b * delta n)) :
      (strands a * rho n) * transposition i = transposition i * (strands b * rho n) := by
    have hh : wordValue ((a ++ t) ++ [i]) = wordValue (i :: (b ++ t)) := by
      rw [snoc_value, wordValue_cons, wordValue_append, wordValue_append, ht]; exact h
    have hh' := strands_congr hh
    rw [strands_snoc, strands_mul, strands_delta t ht] at hh'
    change _ = transposition i * strands (b ++ t) at hh'
    rwa [strands_mul, strands_delta t ht] at hh'
  rcases he with h | h
  · exact (move _ _ h).symm
  · have hh := move _ _ h
    have hi : transposition i * transposition i = 1 := Equiv.swap_mul_self _ _
    rw [← mul_one (strands w * rho n), ← hi, ← mul_assoc (strands w * rho n),
      hh, ← mul_assoc, ← mul_assoc, hi, one_mul]

/-- Suppose `q` is positive and odd, `Layer (delta n) q v` holds, and `strands v * rho n` or its
inverse has no descent at `i`. Then `wordValue v * delta n` is conjugate to the analogous braid of
another such layer by a braid inducing the transposition at `i`, which intertwines their
permutations in reverse order too. -/
theorem twist_flip {n q : ℕ} (hq : 0 < q) (ho : Odd q) (v : W n)
    (hv : Layer (delta n) q v) (i : Fin (n - 1))
    (hi : ¬Falls (strands v * rho n) i ∨ ¬Falls (strands v * rho n)⁻¹ i) :
    ∃ w : W n, Layer (delta n) q w ∧
    Lifts (transposition i) (wordValue v * delta n) (wordValue w * delta n) ∧
      transposition i * (strands w * rho n) = (strands v * rho n) * transposition i := by
  have lt (x : Equiv.Perm (Fin n)) (h : ¬ Falls x i) : x (lo i) < x (up i) :=
    lt_of_le_of_ne (le_of_not_gt h) (x.injective.ne (show lo i < up i from Nat.lt_succ_self _).ne)
  rcases hi with hi | hi
  · have h := lt _ hi
    rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply] at h
    have hlo : lo (mirror i) = rho n (up i) := by
      apply Fin.ext; change n - 1 - (i.val + 1) = n - (i.val + 1 + 1); omega
    have hup : up (mirror i) = rho n (lo i) := by
      apply Fin.ext; change n - 1 - (i.val + 1) + 1 = n - (i.val + 1); omega
    rw [← hlo, ← hup] at h
    change (strands v _).val < (strands v _).val at h
    rw [strands_val, strands_val] at h
    obtain ⟨u, hu⟩ := simple_descent v hv.1 (mirror i) h
    refine ⟨i :: u, twist_motion hq ho _ _ hv i (.inr ?_)⟩
    rw [hu]; exact twist_pair i u
  · have h := lt _ hi
    have hρ : (rho n)⁻¹ = rho n := inv_eq_of_mul_eq_one_right (rho_mul n)
    rw [mul_inv_rev, hρ, ← strands_rev, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply] at h
    change n - ((strands v.reverse (lo i)).val + 1) < n - ((strands v.reverse (up i)).val + 1) at h
    have hi' : (strands v.reverse (up i)).val < (strands v.reverse (lo i)).val := by omega
    rw [strands_val, strands_val] at hi'
    obtain ⟨u, hu⟩ := simple_descent _ (reverse_simple _ hv.1) i hi'
    have hh := reverse_rel hu
    rw [List.reverse_reverse, List.reverse_append] at hh
    refine ⟨u.reverse ++ [mirror i], twist_motion hq ho _ _ hv i (.inl ?_)⟩
    rw [hh]; exact twist_pair i u.reverse

end SimplePermutations

section PeriodicOrders

private def charge {n : ℕ} (v : W n) (i j : Fin n) : ℕ :=
  (track v (i.val, j.val, 0)).2.2 + (track v (j.val, i.val, 0)).2.2

private theorem charge_congr {n : ℕ} {v w : W n} (h : wordValue v = wordValue w) :
    charge v = charge w := by unfold charge; rw [track_congr h]

private theorem charge_append {n : ℕ} (u v : W n) (i j : Fin n) :
    charge (u ++ v) i j = charge v i j + charge u (strands v i) (strands v j) := by
  obtain ⟨a, ha⟩ := track_route v i.val j.val
  obtain ⟨b, hb⟩ := track_route v j.val i.val
  obtain ⟨c, hc⟩ := track_route u (route v i.val) (route v j.val)
  obtain ⟨d, hd⟩ := track_route u (route v j.val) (route v i.val)
  have hu (s : TraceState) : (track u * track v) s = track u (track v s) := rfl
  simp only [charge, track_mul, hu, strands_val, ha, hb, hc, hd]
  omega

private theorem charge_delta {n : ℕ} (t : W n) (ht : wordValue t = delta n)
    (i j : Fin n) (hij : i ≠ j) : charge t i j = 1 := by
  obtain ⟨u, hu, he⟩ := track_half n (n - 1) le_rfl
  rw [charge_congr (ht.trans hu.symm)]
  simp only [charge, he]
  split_ifs <;> omega

private theorem charge_zero {n : ℕ} (v : W n) (i j : Fin n) (h : charge v i j = 0) :
    strands v i < strands v j ↔ i < j := by
  obtain ⟨ha, hb⟩ := Nat.add_eq_zero_iff.mp h
  change (strands v i).val < (strands v j).val ↔ i.val < j.val
  rw [strands_val, strands_val]
  refine ⟨fun hlt => ?_, fun hlt => track_no_flip _ _ _ _ hlt ha⟩
  rcases lt_trichotomy i.val j.val with he | he | he
  · exact he
  · rw [he] at hlt; omega
  · exact False.elim ((track_no_flip _ _ _ _ he hb).not_ge hlt.le)

/-- The permutation keeps the order of two strands if `flip` is true, and changes it otherwise. -/
def Turn {n : ℕ} (flip : Bool) (x : Equiv.Perm (Fin n)) (i j : Fin n) : Prop :=
  (x i < x j ↔ i < j) ↔ flip = true

/-- How often the order of two strands is changed or kept along the powers. -/
noncomputable def turns {n : ℕ} (flip : Bool) (x : Equiv.Perm (Fin n))
    (i j : Fin n) (q : ℕ) : ℕ := by
  classical
  exact ∑ r ∈ Finset.range q, if Turn flip x ((x ^ r) i) ((x ^ r) j) then 1 else 0

private theorem charge_reps {n : ℕ} (v : W n) (b : Bool) (l : ℕ)
    (hc : ∀ i j : Fin n, i ≠ j → l ≤ charge v i j)
    (ht : ∀ i j : Fin n, i ≠ j → charge v i j = l → ¬Turn b (strands v) i j)
    (i j : Fin n) (hij : i ≠ j) (q : ℕ) :
    q * l + turns b (strands v) i j q ≤ charge (reps v q) i j := by
  classical
  unfold turns
  induction q with
  | zero => simp
  | succ q ih =>
    change _ ≤ charge (v ++ reps v q) i j
    rw [Finset.sum_range_succ, charge_append, strands_reps, Nat.succ_mul]
    have hn := (strands v ^ q).injective.ne hij
    have h₁ := hc _ _ hn
    have h₂ := ht _ _ hn
    split_ifs with he
    · have := mt h₂ (not_not.mpr he); omega
    · omega

private theorem delta_charge_pow {n : ℕ} (z : W n) (hz : wordValue z = delta n)
    (i j : Fin n) (hij : i ≠ j) (k : ℕ) : charge (reps z k) i j = k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change charge (z ++ reps z k) i j = _
    rw [charge_append, ih, charge_delta z hz _ _ ((strands (reps z k)).injective.ne hij)]

/-- For `Layer 1 q v`, two distinct strands change order at most once in `q` steps of `strands v`.
-/
theorem layer_turns {n q : ℕ} (v : W n) (hv : Layer 1 q v) :
    ∀ i j : Fin n, i ≠ j → turns false (strands v) i j q ≤ 1 := by
  intro i j hij
  have he : wordValue (reps v q) = delta n := by rw [reps_value]; simpa using hv.2
  have ht (x y : Fin n) (_ : x ≠ y) (h : charge v x y = 0) : ¬Turn false (strands v) x y := by
    exact fun hh => Bool.false_ne_true (hh.mp (charge_zero v x y h))
  have h := charge_reps v false 0 (by intros; omega) ht i j hij q
  simpa only [Nat.mul_zero, zero_add, charge_delta _ he _ _ hij] using h

/-- For `Layer (delta n) q v`, two distinct strands keep their order at most once in `q` steps of
`strands v * rho n`. -/
theorem twisted_turns {n q : ℕ} (v : W n) (hv : Layer (delta n) q v) :
    ∀ i j : Fin n, i ≠ j → turns true (strands v * rho n) i j q ≤ 1 := by
  intro i j hij
  obtain ⟨z, hz⟩ := positive_halfTwist n (n - 1)
  change wordValue z = delta n at hz
  have he : wordValue (reps (v ++ z) q) = wordValue (reps z (q + 1)) := by
    rw [reps_value, reps_value, wordValue_append, hz, hv.2, pow_succ']
  have hc (x y : Fin n) (hxy : x ≠ y) : 1 ≤ charge (v ++ z) x y := by
    rw [charge_append, charge_delta _ hz _ _ hxy]; omega
  have ht (x y : Fin n) (hxy : x ≠ y) (h : charge (v ++ z) x y = 1) :
      ¬Turn true (strands (v ++ z)) x y := by
    rw [charge_append, charge_delta _ hz _ _ hxy] at h
    have hh := charge_zero v (strands z x) (strands z y) (by omega)
    intro ht
    have h₀ := ht.mpr rfl
    rw [strands_mul, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, hh, strands_delta _ hz] at h₀
    change (n - (x.val + 1) < n - (y.val + 1) ↔ x.val < y.val) at h₀
    omega
  have h := charge_reps (v ++ z) true 1 hc ht i j hij q
  rw [charge_congr he, delta_charge_pow _ hz _ _ hij, strands_mul, strands_delta _ hz] at h
  omega

end PeriodicOrders

end

end MathlibExt.GroupTheory.BraidRoots.Internal.Periodic
