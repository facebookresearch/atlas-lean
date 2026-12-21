/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.DucciSequence
import Mathlib.Dynamics.PeriodicPts.Defs
import Mathlib.Tactic.FinCases

open MathlibExt.NumberTheory.DucciWanted

-- The range starts at zero even for the smallest exponent.
example : (Nat.choose 4 0 : ZMod 5) = 1 :=
  (choose_prime_pow_sub_one_mod 5 1 0 (by decide) (by decide) (by decide)).trans (pow_zero _)

-- An odd interior index can itself be divisible by the modulus.
example : (Nat.choose 8 3 : ZMod 3) = -1 :=
  (choose_prime_pow_sub_one_mod 3 2 3 (by decide) (by decide) (by decide)).trans (by decide)

-- At the upper endpoint for p = 2 the odd power of -1 has residue one.
example : (Nat.choose 7 7 : ZMod 2) = 1 :=
  (choose_prime_pow_sub_one_mod 2 3 7 (by decide) (by decide) (by decide)).trans (by decide)

-- The endpoints of the first admissible row both have residue one.
example : (Nat.choose 6 0 : ZMod 3) = 1 :=
  (choose_prime_pow_sub_mod 3 2 0 (by decide) (by decide) (by decide) (by decide)).trans (by decide)

example : (Nat.choose 6 6 : ZMod 3) = 1 :=
  (choose_prime_pow_sub_mod 3 2 6 (by decide) (by decide) (by decide) (by decide)).trans (by decide)

-- With k = 3, divisibility by p alone does not give a nonzero residue.
example : (Nat.choose 18 3 : ZMod 3) = 0 :=
  (choose_prime_pow_sub_mod 3 3 3 (by decide) (by decide) (by decide) (by decide)).trans (by decide)

example : (Nat.choose 18 9 : ZMod 3) = -1 :=
  (choose_prime_pow_sub_mod 3 3 9 (by decide) (by decide) (by decide) (by decide)).trans (by decide)

-- Three different indices contribute to the same cyclic coefficient.
example : ducciCoeff 2 4 1 = 1 + 6 + 1 := by
  rw [ducciCoeff_eq_sum]
  decide

-- The alternating sum 4 - 0 + 2 - 0 vanishes modulo six.
example : ∃ y : Fin 4 → ZMod 6, ducciMap 6 4 y = ![4, 0, 2, 0] := by
  obtain ⟨y, hy⟩ := (ducci_pred_iff 6 4 (by decide) ![4, 0, 2, 0]).2 (by decide)
  exact ⟨y, funext fun i => (ducciMap_apply 6 4 y i).trans (hy i)⟩

-- At modulus zero the alternating sum is an integer, even at the smallest admissible length.
example : ¬ ∃ y : Fin 2 → ZMod 0, ducciMap 0 2 y = ![1, -1] := by
  rintro ⟨y, hy⟩
  have h := (ducci_pred_iff 0 2 (by decide) ![1, -1]).1
    ⟨y, fun i => (ducciMap_apply 0 2 y i).symm.trans (congrFun hy i)⟩
  exact (by decide : ¬ ∑ i : Fin 2, (-1 : ZMod 0) ^ i.val * ![1, -1] i = 0) h

private theorem ducciMap_two_vec {m : ℕ} (a b : ZMod m) :
    ducciMap m 2 ![a, b] = ![a + b, a + b] := by
  funext i
  fin_cases i
  · rw [ducciMap_apply]
    rfl
  · rw [ducciMap_apply]
    exact add_comm b a

-- The orbit starts with (0,1), (1,1), then alternates between (2,2) and (4,4).
example : ducciMaxLength 6 2 = 2 := by
  let f := ducciMap 6 2
  let u := ducciBasic 6 2
  have h₀ : u = ![0, 1] := by
    funext i
    fin_cases i <;> rw [show u _ = ducciBasic 6 2 _ from rfl, ducciBasic_apply] <;> decide
  have h₁ : f^[1] u = ![1, 1] := by
    rw [Function.iterate_one, h₀]
    exact (ducciMap_two_vec 0 1).trans (by decide)
  have hadd (r : ℕ) (a b : ZMod 6) (hr : f^[r] u = ![a, b]) :
      f^[r + 1] u = ![a + b, a + b] := by
    rw [Function.iterate_succ_apply', hr]
    exact ducciMap_two_vec a b
  have h₂ : f^[2] u = ![2, 2] := (hadd 1 1 1 h₁).trans (by decide)
  have h₃ : f^[3] u = ![4, 4] := (hadd 2 2 2 h₂).trans (by decide)
  have h₄ : f^[4] u = ![2, 2] := (hadd 3 4 4 h₃).trans (by decide)
  have htail (t : ℕ) : f^[t + 2] u = ![2, 2] ∨ f^[t + 2] u = ![4, 4] := by
    induction t with
    | zero => exact Or.inl h₂
    | succ t ih =>
      rw [show t + 1 + 2 = (t + 2) + 1 by omega]
      rcases ih with h | h
      · exact Or.inr ((hadd (t + 2) 2 2 h).trans (by decide))
      · exact Or.inl ((hadd (t + 2) 4 4 h).trans (by decide))
  refine ducciMaxLength_eq_of_first_return (β := 2) (by decide) (h₄.trans h₂.symm) ?_
  intro r s hs hrs
  change f^[r + s] u = f^[r] u at hrs
  by_contra! hsmall
  have hr : r = 0 ∨ r = 1 := by omega
  by_cases htotal : 2 ≤ r + s
  · have h := htail (r + s - 2)
    rw [Nat.sub_add_cancel htotal, hrs] at h
    rcases hr with rfl | rfl
    · rw [Function.iterate_zero_apply, h₀] at h
      exact (by decide : ¬(![0, (1 : ZMod 6)] = ![2, 2] ∨ ![0, (1 : ZMod 6)] = ![4, 4])) h
    · rw [h₁] at h
      exact (by decide : ¬(![1, (1 : ZMod 6)] = ![2, 2] ∨ ![1, (1 : ZMod 6)] = ![4, 4])) h
  · have hr₀ : r = 0 := by omega
    have hsum : r + s = 1 := by omega
    rw [hsum, hr₀, Function.iterate_zero_apply, h₁, h₀] at hrs
    exact (by decide : ![1, 1] ≠ (![0, 1] : Fin 2 → ZMod 6)) hrs

example : ducciMaxLength 6 2 = 2 := by
  exact ducciMaxLength_eq_prime_pow 6 2 2 1 1 3 (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)

-- An odd prime with trivial second Chinese remainder coordinate.
example : ducciMaxLength 3 6 = 3 := by
  exact ducciMaxLength_eq_prime_pow 3 6 3 1 2 1 (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem ducciBasic_two_vec (m : ℕ) : ducciBasic m 2 = ![0, 1] := by
  funext i
  fin_cases i <;> rw [ducciBasic_apply] <;> rfl

-- Modulo two the first two states are (0,1), (1,1), and the rest are zero.
private theorem ducciMaxLength_two_two : ducciMaxLength 2 2 = 2 := by
  let f := ducciMap 2 2
  let u := ducciBasic 2 2
  have h₀ : u = ![0, 1] := ducciBasic_two_vec 2
  have h₁ : f^[1] u = ![1, 1] := by
    rw [Function.iterate_one, h₀]
    exact (ducciMap_two_vec 0 1).trans (by decide)
  have h₂ : f^[2] u = ![0, 0] := by
    change f^[1 + 1] u = ![0, 0]
    rw [Function.iterate_succ_apply', h₁]
    exact (ducciMap_two_vec 1 1).trans (by decide)
  have htail (r : ℕ) : f^[r + 2] u = ![0, 0] := by
    induction r with
    | zero => exact h₂
    | succ r ih =>
      rw [show r + 1 + 2 = r + 2 + 1 by omega, Function.iterate_succ_apply', ih]
      exact (ducciMap_two_vec 0 0).trans (by decide)
  refine ducciMaxLength_eq_of_first_return (β := 1) (by decide)
    ((htail 1).trans h₂.symm) ?_
  intro r s hs hr
  change f^[r + s] u = f^[r] u at hr
  by_contra! h
  have hr' : r = 0 ∨ r = 1 := by omega
  by_cases htotal : 2 ≤ r + s
  · have hz := htail (r + s - 2)
    rw [Nat.sub_add_cancel htotal, hr] at hz
    rcases hr' with rfl | rfl
    · rw [Function.iterate_zero_apply, h₀] at hz
      exact (by decide : (![0, 1] : Fin 2 → ZMod 2) ≠ ![0, 0]) hz
    · rw [h₁] at hz
      exact (by decide : (![1, 1] : Fin 2 → ZMod 2) ≠ ![0, 0]) hz
  · rw [show r + s = 1 by omega, show r = 0 by omega, Function.iterate_zero_apply, h₁, h₀] at hr
    exact (by decide : (![1, 1] : Fin 2 → ZMod 2) ≠ ![0, 1]) hr

-- The coprime coordinate modulo three enters its cycle at (1,1), returning after two steps.
example : ducciMaxLength 3 2 = 1 := by
  let f := ducciMap 3 2
  let u := ducciBasic 3 2
  have h₀ : u = ![0, 1] := ducciBasic_two_vec 3
  have h₁ : f^[1] u = ![1, 1] := by
    rw [Function.iterate_one, h₀]
    exact (ducciMap_two_vec 0 1).trans (by decide)
  have h₂ : f^[2] u = ![2, 2] := by
    change f^[1 + 1] u = ![2, 2]
    rw [Function.iterate_succ_apply', h₁]
    exact (ducciMap_two_vec 1 1).trans (by decide)
  have h₃ : f^[3] u = ![1, 1] := by
    change f^[2 + 1] u = ![1, 1]
    rw [Function.iterate_succ_apply', h₂]
    exact (ducciMap_two_vec 2 2).trans (by decide)
  refine ducciMaxLength_eq_of_first_return (β := 2) (by decide) (h₃.trans h₁.symm) ?_
  intro r s hs h
  by_contra! hr
  have hs' : s - 1 + 1 = s := by omega
  change f^[r + s] u = f^[r] u at h
  rw [show r = 0 by omega, Nat.zero_add, Function.iterate_zero_apply, ← hs',
    Function.iterate_succ_apply'] at h
  let x := f^[s - 1] u
  have hx : f x = ![0, 1] := h.trans h₀
  have ha := congrFun hx 0
  have hb := congrFun hx 1
  dsimp only [f] at ha hb
  rw [ducciMap_apply] at ha hb
  change x 0 + x 1 = 0 at ha
  change x 1 + x 0 = 1 at hb
  exact (by decide : (0 : ZMod 3) ≠ 1) (ha.symm.trans ((add_comm _ _).trans hb))

-- Here the sole prime-power factor is two, so the maximum is the independently checked length 2.
example : ducciMaxLength 6 2 = 2 := by
  have h := ducciMaxLength_eq_sup 6 2 1 1 3 (by decide) (by decide)
    (fun _ => 2) (fun _ => 1) (fun _ => 1) (fun _ => by decide)
    (by intro i j hij; exact ((Subsingleton.elim i j).not_lt hij).elim)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  simpa [Finset.univ_unique, ducciMaxLength_two_two] using h

-- A small evaluator for the six-coordinate example, validated against the public equations.
private def sixOrbit (m : ℕ) : ℕ → Fin 6 → ZMod m
  | 0 => ![0, 0, 0, 0, 0, 1]
  | r + 1 =>
    let x := sixOrbit m r
    ![x 0 + x 1, x 1 + x 2, x 2 + x 3, x 3 + x 4, x 4 + x 5, x 5 + x 0]

private theorem ducci_iterate_eq_sixOrbit (m r : ℕ) :
    (ducciMap m 6)^[r] (ducciBasic m 6) = sixOrbit m r := by
  induction r with
  | zero =>
    rw [Function.iterate_zero_apply]
    funext i
    fin_cases i <;> rw [ducciBasic_apply] <;> rfl
  | succ r ih =>
    rw [Function.iterate_succ_apply', ih]
    funext i
    fin_cases i <;> rw [ducciMap_apply] <;> rfl

-- If time r+1 has period six but time r does not, no time up through r is periodic:
-- on periodic points with a common positive period, the next step is injective.
private theorem ducciMaxLength_eq_of_sixOrbit {m r : ℕ} [NeZero m]
    (hreturn : sixOrbit m (r + 1 + 6) = sixOrbit m (r + 1))
    (hprev : sixOrbit m (r + 6) ≠ sixOrbit m r) : ducciMaxLength m 6 = r + 1 := by
  rw [← ducci_iterate_eq_sixOrbit, ← ducci_iterate_eq_sixOrbit] at hreturn hprev
  refine ducciMaxLength_eq_of_first_return (by decide : 1 ≤ 6) hreturn ?_
  intro a b hb h
  by_contra! hlt
  have har : a ≤ r := by omega
  rw [Nat.add_comm a b, Function.iterate_add_apply] at h
  have hp : Function.IsPeriodicPt (ducciMap m 6) b
      ((ducciMap m 6)^[a] (ducciBasic m 6)) := h
  have hr := hp.apply_iterate (r - a)
  rw [← Function.iterate_add_apply, Nat.sub_add_cancel har] at hr
  let f := ducciMap m 6
  let u := ducciBasic m 6
  have hafter : f^[r + 1 + 6] u = f (f^[6] (f^[r] u)) := by
    rw [Nat.add_right_comm r 1 6, Function.iterate_succ_apply', Nat.add_comm r 6,
      Function.iterate_add_apply]
  have hnext : f^[r + 1] u = f (f^[r] u) := Function.iterate_succ_apply' f r u
  have heq := hafter.symm.trans (hreturn.trans hnext)
  rw [Nat.add_comm r 6, Function.iterate_add_apply] at hprev
  exact hprev ((hr.apply_iterate 6).eq_of_apply_eq_same hr (by omega) heq)

-- Direct computations: each modulus returns after six steps from its indicated time,
-- but six steps do not return to the preceding state. Neither the minimum nor the sum
-- of the two prime-coordinate lengths equals the full length.
private theorem ducciMaxLength_two_six : ducciMaxLength 2 6 = 2 :=
  ducciMaxLength_eq_of_sixOrbit (r := 1) (by decide) (by decide)

private theorem ducciMaxLength_three_six : ducciMaxLength 3 6 = 3 :=
  ducciMaxLength_eq_of_sixOrbit (r := 2) (by decide) (by decide)

example : ducciMaxLength 6 6 = 3 :=
  ducciMaxLength_eq_of_sixOrbit (r := 2) (by decide) (by decide)

-- The public formula gives the same answer for these two distinct prime factors.
example : ducciMaxLength 6 6 = 3 := by
  have h := ducciMaxLength_eq_sup 6 6 2 1 1 (by decide) (by decide)
    ![2, 3] (fun _ => 1) (fun _ => 1) (by decide)
    (by intro i j; fin_cases i <;> fin_cases j <;> decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have huniv : (Finset.univ : Finset (Fin 2)) = {0, 1} := by decide
  rw [huniv, Finset.sup_insert, Finset.sup_singleton] at h
  change ducciMaxLength 6 6 = max (ducciMaxLength 2 6) (ducciMaxLength 3 6) at h
  rw [ducciMaxLength_two_six, ducciMaxLength_three_six] at h
  exact h

-- The cyclic shift reads each coordinate from the next one, wrapping around at the end.
example : ducciShift 5 3 ![1, 2, 3] = ![2, 3, 1] := by
  decide

-- Its square reads two places ahead.
example : (ducciShift 5 3 ^ 2) ![1, 2, 3] = ![3, 1, 2] := by
  funext i
  rw [ducciShift_pow_apply]
  fin_cases i <;> rfl

-- Every multiple of the length is the identity.
example (x : Fin 4 → ZMod 6) : (ducciShift 6 4 ^ 8) x = x := by
  rw [show 8 = 4 * 2 from rfl, pow_mul, ducciShift_pow_length, one_pow]
  rfl

-- Reducing the basic sequence modulo six to modulo two gives the basic sequence modulo two.
example (r : ℕ) (i : Fin 4) :
    ZMod.castHom (show 2 ∣ 6 by decide) (ZMod 2) ((ducciMap 6 4)^[r] (ducciBasic 6 4) i) =
      (ducciMap 2 4)^[r] (ducciBasic 2 4) i :=
  map_iterate_ducciBasic _ r i

-- Two iterates agree modulo six exactly when they agree modulo two and modulo three.
example (a b : ℕ) :
    (ducciMap 6 4)^[a] (ducciBasic 6 4) = (ducciMap 6 4)^[b] (ducciBasic 6 4) ↔
      (ducciMap 2 4)^[a] (ducciBasic 2 4) = (ducciMap 2 4)^[b] (ducciBasic 2 4) ∧
        (ducciMap 3 4)^[a] (ducciBasic 3 4) = (ducciMap 3 4)^[b] (ducciBasic 3 4) :=
  ducci_iterate_eq_mul_iff (p := 2) (d := 3) (by decide)
