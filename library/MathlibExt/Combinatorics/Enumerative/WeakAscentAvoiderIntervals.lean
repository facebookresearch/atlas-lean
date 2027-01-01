/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Enumerative.WeakAscentAvoiderProfile
import MathlibExt.Combinatorics.Enumerative.WeakAscentAvoiderDiagonal
import MathlibExt.Combinatorics.Enumerative.WeakAscentAvoiderRun
import Mathlib.Tactic.LinearCombination

/-!
# Weak ascent sequences that avoid `011`, `101`, `102` and `110`

* `paths_011_102_add_two`: the numbers `a n` of these sequences of length `n + 1` satisfy
  `a (n + 2) + a n = 3 * a (n + 1)`.
-/

namespace MetaMathlibExt.WeakAscentProfile

open List PowerSeries
open AscentProfile (Flags Sym anyUsed killAbove killBelow sweep)

local notation "F₀" => forbid [11, 101, 102, 110]

/-! ### Independent intervals -/

private theorem killAbove_eq (xu bl : Bool) : killAbove F₀ xu bl = fun u b _ => u || b := by
  funext u b c; simp [killAbove]

private theorem killBelow_eq (xu ab : Bool) : killBelow F₀ xu ab = fun _ _ _ => xu := by
  funext u b c; simp [killBelow]

private theorem sweep_append_deads {kill : Bool → Bool → Bool → Bool}
    (h : ∀ u b c c', kill u b c = kill u b c') (a : Bool) (e : ℕ) : ∀ (l : List Sym) (b : Bool),
      sweep kill a b (l ++ replicate e .dead) = sweep kill a b l ++ replicate e .dead
  | [], b => by simp [sweep_deads, sweep]
  | .dead :: l, b => congrArg _ (sweep_append_deads h a e l true)
  | .site u a' :: l, b => by
    have ih := sweep_append_deads h a e l
    simp only [cons_append, sweep, ih, h u b (anyUsed (l ++ replicate e .dead)) (anyUsed l)]
    split_ifs <;> rfl

private theorem sweep_append_dead (kill : Bool → Bool → Bool → Bool) (a : Bool) (t : List Sym) :
    ∀ (l : List Sym) (b : Bool), sweep kill a b (l ++ .dead :: t) =
      sweep kill a b (l ++ [.dead]) ++ sweep kill a true t
  | [], b => rfl
  | .dead :: l, b => congrArg _ (sweep_append_dead kill a t l true)
  | .site u a' :: l, b => by
    have ih := sweep_append_dead kill a t l
    have h : anyUsed (l ++ .dead :: t) = anyUsed (l ++ [.dead]) := by simp [anyUsed_append, anyUsed]
    simp only [cons_append, sweep, ih, h]
    split_ifs <;> rfl

-- The numbers do not change if letters that cannot be used again are added at the end.
private theorem paths_append_deads (e : ℕ) : ∀ (n : ℕ) (l : List Sym),
    paths F₀ n (false, l ++ replicate e .dead) = paths F₀ n (false, l)
  | 0, _ => rfl
  | n + 1, l => by
    rw [paths_succ, paths_succ, sum_kids_append, kids_deads, sum_kids_splits]
    simp only [nil_append, map_nil, sum_nil, Nat.add_zero]
    refine congrArg sum (map_congr_left fun s _ => ?_)
    refine .trans (congrArg (paths F₀ n) ?_)
      (paths_append_deads e n (upd F₀ false s.1 s.2.1.1 s.2.1.2 s.2.2).2)
    simp [upd, sweep_append_deads, killAbove_eq, killBelow_eq]

-- The numbers do not depend on the last letter if no larger letter can follow.
private theorem paths_mark (a : Bool) (n : ℕ) (l : List Sym) :
    paths F₀ n (false, l.map (mark a)) = paths F₀ n (false, l) := by
  cases n with
  | zero => rfl
  | succ n =>
    have h1 := anyUsed_mark a
    have h2 (kill : Bool → Bool → Bool → Bool) (b : Bool) : ∀ (l : List Sym) (c : Bool),
        sweep kill b c (l.map (mark a)) = sweep kill b c l := by
      intro l
      induction l with
      | nil => intro c; rfl
      | cons x l ih => intro c; rcases x with _ | ⟨u, b⟩ <;> simp [mark, sweep, ih, h1]
    have h3 : ∀ r l : List Sym, kids F₀ false (l.map (mark a)) (r.map (mark a)) =
        kids F₀ false l r := by
      intro r
      induction r with
      | nil => intro l; rfl
      | cons x r ih =>
        intro l
        rcases x with _ | ⟨u, b⟩
        · have h := ih (l ++ [.dead])
          rw [map_append] at h
          simpa [mark] using h
        · have h := ih (l ++ [.site u b])
          rw [map_append] at h
          simpa [mark, upd, h1, h2] using h
    exact congrArg (fun L => (L.map (paths F₀ n)).sum) (h3 l [])

-- A value of the list `l` that is followed by a letter `dead` removes the unused values above it.
private theorem upd_low (op : Bool) (l : List Sym) (u b : Bool) (r : List Sym) (g : ℕ) (a : Bool)
    (e : ℕ) : upd F₀ op l u b (r ++ .dead :: (replicate g (.site false a) ++ replicate e .dead)) =
      (false, (upd F₀ false l u b (r ++ [.dead])).2 ++ replicate e .dead) := by
  simp [upd, anyUsed_append, anyUsed, sweep_append_dead _ _ (replicate g _ ++ _), sweep_run,
    sweep_deads, killAbove_eq]

private noncomputable def P (l : List Sym) : ℚ⟦X⟧ := gf fun n => paths F₀ n (false, l)

private noncomputable def Q (l : List Sym) : ℚ⟦X⟧ := gf fun n => paths F₀ n (true, l)

private noncomputable def S (m : List Sym) : ℚ⟦X⟧ := gf fun n => ((splits m).map fun s =>
  paths F₀ n (false, (upd F₀ false s.1 s.2.1.1 s.2.1.2 (s.2.2 ++ [.dead])).2)).sum

private theorem P_dead (m : List Sym) : P (m ++ [.dead]) = 1 + X * S m := by
  refine gf_eq rfl fun n => ?_
  rw [paths_succ, sum_kids_append]
  simp [upd]

private theorem P_gap (m : List Sym) (g : ℕ) (a : Bool) (e : ℕ) :
    P (m ++ .dead :: (replicate g (.site false a) ++ replicate e .dead)) = 1 + X * (S m +
      ∑ i ∈ Finset.range g, P (m.map (mark false) ++ .dead :: (replicate i (.site false false) ++
        .dead :: (replicate (g - 1 - i) (.site false true) ++ replicate e .dead)))) := by
  simp only [P, S]
  rw [← gf_sum, ← gf_add]
  refine gf_eq rfl fun n => ?_
  have h (i : ℕ) : upd F₀ false (m ++ [.dead] ++ replicate i (.site false a)) false a
      (replicate (g - 1 - i) (.site false a) ++ replicate e .dead) =
      (false, m.map (mark false) ++ .dead :: (replicate i (.site false false) ++
        .dead :: (replicate (g - 1 - i) (.site false true) ++ replicate e .dead))) := by
    rw [upd, topUsable_eq, sweep_mark (kill := killBelow F₀ false _) (by simp [killBelow_eq])]
    simp [anyUsed_append, anyUsed, sweep_run, sweep_deads, killAbove_eq, letter_false, mark]
  rw [paths_succ, sum_kids_append, kids_dead, sum_kids_run, kids_deads]
  simp only [nil_append, upd_low, paths_append_deads, h]
  simp

private theorem Q_gap (m : List Sym) (j : ℕ) :
    Q (m ++ .dead :: replicate j (.site false true)) = 1 + X * (S m +
      ∑ k ∈ Finset.range j, Q (m.map (mark false) ++ .dead :: (replicate k (.site false false) ++
        .dead :: replicate (j - k) (.site false true)))) := by
  simp only [Q, S]
  rw [← gf_sum, ← gf_add]
  refine gf_eq rfl fun n => ?_
  have h (k : ℕ) (hk : k ∈ Finset.range j) : upd F₀ true (m ++ [.dead] ++
      replicate k (.site false true)) false true (replicate (j - 1 - k) (.site false true) ++ []) =
      (true, m.map (mark false) ++ .dead :: (replicate k (.site false false) ++
        .dead :: replicate (j - k) (.site false true))) := by
    have hj : j - k = j - 1 - k + 1 := by have := Finset.mem_range.mp hk; omega
    rw [upd, topUsable_eq, sweep_mark (kill := killBelow F₀ false _) (by simp [killBelow_eq])]
    simp [anyUsed_append, anyUsed, anyUsed_run_nil, sweep_run_nil, killAbove_eq, letter_false,
      mark, hj, replicate_succ' (n := j - 1 - k)]
  have h' := sum_kids_run F₀ true false true [] (paths F₀ n) j (m ++ [.dead])
  rw [append_nil] at h'
  have h'' (l : List Sym) (u b : Bool) (r : List Sym) := upd_low true l u b r j true 0
  simp only [replicate_zero, append_nil] at h''
  rw [paths_succ, sum_kids_append, kids_dead, nil_append, h',
    Finset.sum_congr rfl fun k hk => by rw [h k hk]]
  simp only [nil_append, h'']
  simp

/-! ### Generating functions -/

private noncomputable def K (g : ℕ) : ℚ⟦X⟧ :=
  P ([] ++ .dead :: (replicate g (.site false false) ++ replicate 0 .dead))

private theorem S_nil : S [] = 0 := by
  ext n; simp [S, splits, gf]

private theorem P_map (m : List Sym) : P (m.map (mark false) ++ [.dead]) = P (m ++ [.dead]) := by
  simp only [P]
  congr 1; funext n
  rw [← paths_mark false n (m ++ [Sym.dead]), List.map_append]; rfl

private theorem P_mul (m : List Sym) (g : ℕ) (a : Bool) (e : ℕ) :
    P (m ++ .dead :: (replicate g (.site false a) ++ replicate e .dead)) =
      P (m ++ [.dead]) * K g := by
  have h1 : P ([] ++ [.dead]) = 1 := by rw [P_dead, S_nil, mul_zero, add_zero]
  let d (i : List Sym × ℕ × Bool × ℕ) :=
    P (i.1 ++ .dead :: (replicate i.2.1 (.site false i.2.2.1) ++ replicate i.2.2.2 .dead)) -
      P (i.1 ++ [.dead]) * K i.2.1
  refine sub_eq_zero.mp (eq_zero_of_dvd (d := d) (fun n ih => ?_) (m, g, a, e))
  rintro ⟨m, g, a, e⟩
  have h2 (m : List Sym) (i h e : ℕ) :
      d (m ++ .dead :: replicate i (.site false false), h, true, e) + d (m, i, false, 1) * K h =
        P (m ++ .dead :: (replicate i (.site false false) ++ .dead ::
          (replicate h (.site false true) ++ replicate e .dead))) -
            P (m ++ [.dead]) * K i * K h := by
    have h3 : (m ++ Sym.dead :: replicate i (.site false false)) ++ .dead ::
        (replicate h (.site false true) ++ replicate e .dead) = m ++ .dead ::
          (replicate i (.site false false) ++ .dead ::
            (replicate h (.site false true) ++ replicate e .dead)) := by simp
    have h4 : (m ++ Sym.dead :: replicate i (.site false false)) ++ [.dead] =
        m ++ .dead :: (replicate i (.site false false) ++ replicate 1 .dead) := by simp
    simp only [d, h3, h4]
    ring
  have h : d (m, g, a, e) = X * ∑ i ∈ Finset.range g,
      (d (m.map (mark false) ++ .dead :: replicate i (.site false false), g - 1 - i, true, e) +
        d (m.map (mark false), i, false, 1) * K (g - 1 - i) - P (m ++ [.dead]) *
          (d ([] ++ .dead :: replicate i (.site false false), g - 1 - i, true, 0) +
            d ([], i, false, 1) * K (g - 1 - i))) := by
    have h3 := P_gap m g a e
    have h4 := P_gap [] g false 0
    have h5 := P_dead m
    simp only [h2, h1, P_map]
    have h6 (i : ℕ) (A B : ℚ⟦X⟧) : A - P (m ++ [.dead]) * K i * K (g - 1 - i) -
        P (m ++ [.dead]) * (B - 1 * K i * K (g - 1 - i)) = A - P (m ++ [.dead]) * B := by ring
    simp only [h6, Finset.sum_sub_distrib, ← Finset.mul_sum]
    simp only [S_nil, zero_add, List.map_nil] at h4
    change P _ - P _ * P _ = _
    rw [h3, h4]
    linear_combination -h5
  rw [h, pow_succ']
  exact mul_dvd_mul_left X (Finset.dvd_sum fun i _ => dvd_sub
    (dvd_add (ih _) ((ih _).mul_right _)) ((dvd_add (ih _) ((ih _).mul_right _)).mul_left _))

-- The same product formula with two consecutive intervals.
private theorem P_two (m : List Sym) (i h e : ℕ) :
    P (m ++ .dead :: (replicate i (.site false false) ++ .dead ::
      (replicate h (.site false true) ++ replicate e .dead))) = P (m ++ [.dead]) * K i * K h := by
  have h3 : m ++ Sym.dead :: (replicate i (.site false false) ++ .dead ::
      (replicate h (.site false true) ++ replicate e .dead)) =
        (m ++ .dead :: replicate i (.site false false)) ++ .dead ::
          (replicate h (.site false true) ++ replicate e .dead) := by simp
  have h4 : (m ++ Sym.dead :: replicate i (.site false false)) ++ [.dead] =
      m ++ .dead :: (replicate i (.site false false) ++ replicate 1 .dead) := by simp
  rw [h3, P_mul, h4, P_mul]

private theorem P_nil : P ([] ++ [.dead]) = 1 := by rw [P_dead, S_nil, mul_zero, add_zero]

private theorem K_eq (g : ℕ) : K g = 1 + X * ∑ i ∈ Finset.range g, K i * K (g - 1 - i) := by
  rw [K, P_gap, S_nil, zero_add]
  simp only [List.map_nil, P_two, P_nil, one_mul]

private noncomputable def Z (g : ℕ) : ℚ⟦X⟧ :=
  P ((.site true false :: replicate g (.site false false)) ++ [.dead])

private theorem Z_eq (g : ℕ) : Z g = 1 + X * (Z g + ∑ i ∈ Finset.range g, Z i * K (g - 1 - i)) := by
  have h1 (i : ℕ) : Z i * K (g - 1 - i) = P (.site true false :: (replicate i (.site false false) ++
      .dead :: (replicate (g - 1 - i) (.site false true) ++ replicate 1 .dead))) := by
    rw [Z, ← P_mul _ (g - 1 - i) true 1]; simp
  have h2 : Z g = P (.site true true :: (replicate g (.site false true) ++ [.dead])) := by
    simp only [P, Z]
    congr 1; funext n
    rw [← paths_mark true n]; simp [mark]
  simp only [h1]
  conv_rhs => rw [h2]
  simp only [P, Z]
  rw [← gf_sum, ← gf_add]
  refine gf_eq rfl fun n => ?_
  have h3 (i : ℕ) : upd F₀ false ([.site true false] ++ replicate i (.site false false)) false false
      (replicate (g - 1 - i) (.site false false) ++ [.dead]) =
      (false, .site true false :: (replicate i (.site false false) ++
        .dead :: (replicate (g - 1 - i) (.site false true) ++ replicate 1 .dead))) := by
    rw [upd, topUsable_eq, sweep_mark (kill := killBelow F₀ false _) (by simp [killBelow_eq])]
    simp [anyUsed, sweep_run, sweep, killAbove_eq, letter_false, mark]
  rw [paths_succ, cons_append, kids_site, map_cons, sum_cons, nil_append, sum_kids_run]
  simp only [h3]
  simp [upd, anyUsed, sweep_run, sweep, killAbove_eq, letter]

private noncomputable def R (j : ℕ) : ℚ⟦X⟧ := Q ([] ++ .dead :: replicate j (.site false true))

private theorem Q_mul (m : List Sym) (j : ℕ) :
    Q (m ++ .dead :: replicate j (.site false true)) = P (m ++ [.dead]) * R j := by
  let d (i : List Sym × ℕ) := Q (i.1 ++ .dead :: replicate i.2 (.site false true)) -
    P (i.1 ++ [.dead]) * R i.2
  refine sub_eq_zero.mp (eq_zero_of_dvd (d := d) (fun n ih => ?_) (m, j))
  rintro ⟨m, j⟩
  have h2 (m : List Sym) (k : ℕ) : Q (m ++ .dead :: (replicate k (.site false false) ++ .dead ::
      replicate (j - k) (.site false true))) =
        d (m ++ .dead :: replicate k (.site false false), j - k) +
          P (m ++ [.dead]) * K k * R (j - k) := by
    have h3 : m ++ Sym.dead :: (replicate k (.site false false) ++ .dead ::
        replicate (j - k) (.site false true)) =
          (m ++ .dead :: replicate k (.site false false)) ++ .dead ::
            replicate (j - k) (.site false true) := by simp
    have h4 : (m ++ Sym.dead :: replicate k (.site false false)) ++ [.dead] =
        m ++ .dead :: (replicate k (.site false false) ++ replicate 1 .dead) := by simp
    rw [h3]
    simp only [d]
    rw [h4, P_mul]
    ring
  have h : d (m, j) = X * ∑ k ∈ Finset.range j,
      (d (m.map (mark false) ++ .dead :: replicate k (.site false false), j - k) -
        P (m ++ [.dead]) * d ([] ++ .dead :: replicate k (.site false false), j - k)) := by
    have h3 := Q_gap m j
    have h4 := Q_gap [] j
    have h5 := P_dead m
    simp only [h2, P_map, P_nil, S_nil, zero_add, List.map_nil, one_mul, Finset.sum_add_distrib,
      mul_assoc, ← Finset.mul_sum] at h3 h4
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
    change Q _ - P _ * Q _ = _
    rw [h3, h4]
    linear_combination -h5
  rw [h, pow_succ']
  exact mul_dvd_mul_left X (Finset.dvd_sum fun i _ => dvd_sub (ih _) ((ih _).mul_left _))

private theorem R_eq (j : ℕ) : R j = 1 + X * ∑ k ∈ Finset.range j, K k * R (j - k) := by
  have h (k : ℕ) : K k = P (([] ++ .dead :: replicate k (.site false false)) ++ [.dead]) := by
    have := P_mul [] k false 1
    rw [P_nil, one_mul] at this
    rw [← this]; simp
  rw [R, Q_gap, S_nil, zero_add]
  simp only [h, ← Q_mul]
  simp

private noncomputable def E (j : ℕ) : ℚ⟦X⟧ := Q (.site true true :: replicate j (.site false true))

private theorem E_eq (j : ℕ) :
    E j = 1 + X * (E (j + 1) + ∑ k ∈ Finset.range j, Z k * R (j - k)) := by
  simp only [Z, ← Q_mul]
  simp only [E, Q]
  rw [← gf_sum, ← gf_add]
  refine gf_eq rfl fun n => ?_
  have e1 : upd F₀ true [] true true (replicate j (.site false true)) =
      (true, .site true true :: replicate (j + 1) (.site false true)) := by
    simp [upd, anyUsed, anyUsed_run_nil, sweep, sweep_run_nil, killAbove, letter,
      replicate_succ' (n := j)]
  have e2 (k : ℕ) (hk : k ∈ Finset.range j) : paths F₀ n (upd F₀ true ([.site true true] ++
      replicate k (.site false true)) false true (replicate (j - 1 - k) (.site false true) ++ [])) =
      paths F₀ n (true, (.site true false :: replicate k (.site false false)) ++ .dead ::
        replicate (j - k) (.site false true)) := by
    have hj : j - k = j - 1 - k + 1 := by have := Finset.mem_range.mp hk; omega
    simp [upd, anyUsed, anyUsed_run_nil, sweep, sweep_run_nil, killAbove, killBelow,
      letter_false, hj, replicate_succ' (n := j - 1 - k)]
  have h := sum_kids_run F₀ true false true [] (paths F₀ n) j [.site true true]
  rw [append_nil] at h
  rw [paths_succ, kids_site, map_cons, sum_cons, nil_append, h, Finset.sum_congr rfl e2, e1]
  simp

private theorem E_one : E 1 * (1 - 3 * X + X ^ 2) = 1 - X := by
  have hU := diag_succ (dvd_refl X) 1
  change diag X 1 = 1 + X * diag X 1 at hU
  have h1 : diag X K = K 0 + X * (diag X 1 + X * (diag X K * diag X K)) := by
    rw [← diag_conv dvd_rfl, ← diag_mul dvd_rfl, ← diag_add]
    refine (diag_succ dvd_rfl K).trans ?_
    congr 3; funext g; exact K_eq (g + 1)
  have h2 : diag X (fun g => Z (g + 1)) =
      diag X 1 + X * (diag X (fun g => Z (g + 1)) + diag X Z * diag X K) := by
    rw [← diag_conv dvd_rfl, ← diag_add, ← diag_mul dvd_rfl, ← diag_add]
    congr 1; funext g; exact Z_eq (g + 1)
  have h3 : diag X (fun j => R (j + 1)) =
      diag X 1 + X * (diag X K * diag X fun j => R (j + 1)) := by
    rw [← diag_conv dvd_rfl, ← diag_mul dvd_rfl, ← diag_add]
    congr 1; funext j
    rw [R_eq (j + 1)]
    exact congrArg (1 + X * ·) (Finset.sum_congr rfl fun k hk => by
      rw [Nat.sub_add_comm (Finset.mem_range_succ_iff.mp hk)])
  have h4 := eq_diag (e := fun j => E (j + 1)) (g := fun j => 1 + X *
    ∑ k ∈ Finset.range (j + 1), Z k * R (j - k + 1)) fun j => by
      rw [E_eq (j + 1), Finset.sum_congr rfl fun k hk => by
        rw [Nat.sub_add_comm (Finset.mem_range_succ_iff.mp hk)]]
      ring
  have h5 : E 1 = diag X 1 + X * (diag X Z * diag X fun j => R (j + 1)) := by
    rw [← diag_conv dvd_rfl, ← diag_mul dvd_rfl, ← diag_add]
    exact h4
  have h6 := diag_succ (dvd_refl X) Z
  have h7 := K_eq 0
  have h8 := Z_eq 0
  rw [Finset.sum_range_zero] at h7 h8
  generalize diag X 1 = U at *
  generalize diag X K = k at *
  generalize (diag X fun g => Z (g + 1)) = z' at *
  generalize diag X Z = z at *
  generalize (diag X fun j => R (j + 1)) = r at *
  have ha : z * (1 - X - X ^ 2 * k) = U := by linear_combination (1 - X) * h6 + h8 + X * h2 - hU
  have hd : z * r * (1 - 3 * X + X ^ 2) = U := by
    linear_combination (1 - X) * (r * (1 - X * k) * ha + U * h3) + (X * z * r + U) * hU +
      X * (1 - X) * z * r * (h1 + h7 - hU)
  linear_combination (1 - 3 * X + X ^ 2) * h5 + X * hd + (1 - X) * hU

public theorem paths_011_102_add_two (n : ℕ) : paths (forbid [11, 101, 102, 110]) (n + 2) start +
    paths (forbid [11, 101, 102, 110]) n start =
      3 * paths (forbid [11, 101, 102, 110]) (n + 1) start := by
  have h : E 1 - (X * E 1 + X * E 1 + X * E 1) + X * (X * E 1) = 1 - X := by
    linear_combination E_one
  have h' := congrArg (coeff (n + 1 + 1)) h
  simp only [map_add, map_sub, coeff_succ_X_mul, coeff_one, coeff_X, E, Q, gf, coeff_mk] at h'
  have h'' : (paths (forbid [11, 101, 102, 110]) (n + 2) start : ℚ) +
      paths (forbid [11, 101, 102, 110]) n start =
        3 * paths (forbid [11, 101, 102, 110]) (n + 1) start := by
    simp only [start]
    simp at h'
    linear_combination h'
  exact_mod_cast h''

end MetaMathlibExt.WeakAscentProfile
