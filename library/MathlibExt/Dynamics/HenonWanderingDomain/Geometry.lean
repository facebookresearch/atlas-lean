/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Dynamics.HenonWanderingDomain.Block
import Mathlib.Tactic.LinearCombination

/-!
# The position of the pseudo-orbits

The pseudo-orbits of the itineraries used in the construction stay in finitely many small pairwise
disjoint intervals, one for each branch. Hence they only depend on the values of the polynomial on
these intervals.
-/

@[expose] public noncomputable section

open Filter Topology

namespace MathlibExt.Dynamics.HenonWanderingDomain

/-- The names of the intervals on which the polynomials are prescribed. -/
inductive Cell
  /-- The cell of the digit `j`. -/
  | a (j : Fin 100)
  /-- The cell between two digits. -/
  | o
  /-- The cell leading from the digits to the letters. -/
  | x
  /-- The cell of the letter `e`. -/
  | b (e : Bool)
  /-- The cell of the critical point with index `i`. -/
  | c (i : Fin 16)
  deriving DecidableEq, Fintype

/-- The critical points: sixteen points from `54 / 10` to `57 / 10` with spacing `1 / 50`, repeated
with period sixteen. -/
def critPoint (k : ℕ) : ℝ := 54 / 10 + ((k % 16 : ℕ) : ℝ) / 50

/-- The critical points lie between `54 / 10` and `57 / 10`. -/
theorem critPoint_mem (k : ℕ) : critPoint k ∈ Set.Icc (54 / 10 : ℝ) (57 / 10) := by
  have h : k % 16 ≤ 15 := by omega
  have h1 : ((k % 16 : ℕ) : ℝ) ≤ 15 := by exact_mod_cast h
  have h2 : (0 : ℝ) ≤ ((k % 16 : ℕ) : ℝ) := Nat.cast_nonneg _
  rw [critPoint]
  constructor <;> linarith

/-- The centre of a cell. -/
def Cell.center : Cell → ℝ
  | .a j => digit j / multSq
  | .o => 3
  | .x => 1 + gapWidth / 2
  | .b e => if e then 49 / 10 else 43 / 10
  | .c i => critPoint i

/-- The radius of a cell. -/
def Cell.radius : Cell → ℝ
  | .a _ => (1 + gapWidth / 2 + 13 * jac ^ 2) / multSq
  | .o => 1 / 5
  | .x => gapWidth / 4
  | .b _ => 1 / 10
  | .c _ => 1 / 1000

/-- The offset of the affine branch on a cell; the value `0` on the cells of critical points is
irrelevant. -/
def Cell.offset : Cell → ℝ
  | .a j => offsetA j
  | .o => offsetO
  | .x => offsetX
  | .b e => offsetB e
  | .c _ => 0

variable {E E' : ℝ → ℝ}

-- The position at a letter.
private theorem letter_step (hE : IsPerturbation E E') {u₀ u₁ u₂ : ℝ} {e : Bool}
    (h : mult * u₁ + E u₁ = u₂ + jac * u₀ + offsetB e) (h0 : |u₀| ≤ 10)
    (h2 : u₂ ∈ Set.Icc (41 / 10 : ℝ) (58 / 10)) :
    |u₁ - (Cell.b e).center| ≤ 1 / 10 ∧ u₁ ∈ Set.Icc (41 / 10 : ℝ) (58 / 10) := by
  have h3 : |jac * u₀| ≤ 1 / 10 ^ 12 * 10 := by
    rw [abs_mul, abs_of_pos jac_pos]
    exact mul_le_mul jac_le h0 (abs_nonneg _) (by norm_num)
  have h4 := abs_le.mp h3
  have h5 := abs_le.mp (hE.bound u₁)
  have h6 := tiny_le
  have h7 := mult_pos
  have h8 := ten_le_mult
  have key : ∀ m : ℝ, offsetB e = m * mult - 99 / 20 → |u₁ - m| ≤ 9 / 100 := by
    intro m hm
    rw [hm] at h
    have h9 : mult * (u₁ - m) = u₂ - 99 / 20 + jac * u₀ - E u₁ := by linear_combination h
    have h10 : mult * |u₁ - m| ≤ 86 / 100 := by
      have e1 : mult * |u₁ - m| = |mult * (u₁ - m)| := by rw [abs_mul, abs_of_pos h7]
      rw [e1, h9, abs_le]
      constructor <;> linarith [h2.1, h2.2]
    nlinarith [abs_nonneg (u₁ - m)]
  cases e with
  | false =>
    have h9 := abs_le.mp (key (43 / 10) rfl)
    refine ⟨?_, ?_, ?_⟩
    · change |u₁ - 43 / 10| ≤ 1 / 10
      rw [abs_le]; constructor <;> linarith
    · linarith
    · linarith
  | true =>
    have h9 := abs_le.mp (key (49 / 10) rfl)
    refine ⟨?_, ?_, ?_⟩
    · change |u₁ - 49 / 10| ≤ 1 / 10
      rw [abs_le]; constructor <;> linarith
    · linarith
    · linarith

private theorem restPoint_eq : mult * restPoint = restPoint + jac * restPoint + offsetB false := by
  have h1 : mult - 1 - jac ≠ 0 := by
    have : (0 : ℝ) < mult - 1 - jac := by norm_num [mult, jac]
    exact this.ne'
  rw [restPoint]
  field_simp
  ring

private theorem rest_step (hE : IsPerturbation E E') {u₀ u₁ u₂ A B : ℝ}
    (h : mult * u₁ + E u₁ = u₂ + jac * u₀ + offsetB false) (h0 : |u₀ - restPoint| ≤ A)
    (h2 : |u₂ - restPoint| ≤ B) : 10 * |u₁ - restPoint| ≤ B + jac * A + tiny := by
  have h1 : mult * (u₁ - restPoint) = (u₂ - restPoint) + jac * (u₀ - restPoint) - E u₁ := by
    linear_combination h - restPoint_eq
  have h3 := mult_pos
  have h4 : 10 * |u₁ - restPoint| ≤ |mult * (u₁ - restPoint)| := by
    rw [abs_mul, abs_of_pos h3]
    gcongr
    exact ten_le_mult
  refine h4.trans ?_
  rw [h1]
  refine (abs_sub _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add h2 ?_)) (hE.bound _))
  rw [abs_mul, abs_of_pos jac_pos]
  have := jac_pos
  gcongr

-- The position at the exit from the digits.
private theorem exit_estimate (hE : IsPerturbation E E') {u : ℕ → ℝ} {y y' : ℝ}
    (hu : ∀ n, |u n| ≤ 10) (hy' : |y'| ≤ 10)
    (hrest : ∀ j, 1 ≤ j → j ≤ 30 →
      mult * u j + E (u j) = u (j + 1) + jac * u (j - 1) + offsetB false)
    (ho : mult * y + E y = u 0 + jac * y' + offsetO)
    (hx : mult * u 0 + E (u 0) = u 1 + jac * y + offsetX) :
    |u 0 - (1 + gapWidth / 2)| ≤ 2 * jac ^ 2 := by
  have hj := jac_pos
  have hj' := jac_le
  have ht := tiny_pos
  have ht' := tiny_le
  have hr := restPoint_bounds
  have hd : ∀ n, |u n - restPoint| ≤ 20 := by
    intro n
    have := abs_le.mp (hu n)
    rw [abs_le]; constructor <;> linarith
  have hA : ∀ i ≤ 30, |u (31 - i) - restPoint| ≤ 20 * (1 / 9 : ℝ) ^ i + 3 * jac := by
    intro i
    induction i with
    | zero =>
      intro _
      have := hd 31
      simp only [pow_zero, mul_one, Nat.sub_zero]
      linarith
    | succ i ih =>
      intro hi
      have h1 := hrest (31 - (i + 1)) (by omega) (by omega)
      rw [show 31 - (i + 1) + 1 = 31 - i by omega] at h1
      have h2 := rest_step hE h1 (hd _) (ih (by omega))
      have h3 : 20 * (1 / 9 : ℝ) ^ (i + 1) = 20 * (1 / 9 : ℝ) ^ i / 9 := by ring
      have h4 : (0 : ℝ) ≤ 20 * (1 / 9 : ℝ) ^ i := by positivity
      have h5 : tiny ≤ jac := by norm_num [tiny, jac]
      rw [h3]
      linarith
  have hB : ∀ i ≤ 29, |u (31 - i) - restPoint| ≤ 20 * (1 / 9 : ℝ) ^ i + jac ^ 2 := by
    intro i
    induction i with
    | zero =>
      intro _
      have := hd 31
      have := sq_nonneg jac
      simp only [pow_zero, mul_one, Nat.sub_zero]
      linarith
    | succ i ih =>
      intro hi
      have h1 := hrest (31 - (i + 1)) (by omega) (by omega)
      rw [show 31 - (i + 1) + 1 = 31 - i by omega,
        show 31 - (i + 1) - 1 = 31 - (i + 2) by omega] at h1
      have h2 := rest_step hE h1 (hA (i + 2) (by omega)) (ih (by omega))
      have h3 : 20 * (1 / 9 : ℝ) ^ (i + 1) = 20 * (1 / 9 : ℝ) ^ i / 9 := by ring
      have h3' : 20 * (1 / 9 : ℝ) ^ (i + 2) = 20 * (1 / 9 : ℝ) ^ i / 81 := by ring
      have h4 : (0 : ℝ) ≤ 20 * (1 / 9 : ℝ) ^ i := by positivity
      have h5 : tiny ≤ jac ^ 2 := by norm_num [tiny, jac]
      have h6 : jac * (20 * (1 / 9 : ℝ) ^ i / 81) ≤ 1 / 100 * (20 * (1 / 9 : ℝ) ^ i / 81) := by
        gcongr
        linarith
      have h7 : 0 ≤ jac ^ 2 := sq_nonneg _
      have h8 : jac * (3 * jac) = 3 * jac ^ 2 := by ring
      rw [mul_add, h3', h8] at h2
      rw [h3]
      linarith
  have h2 : |u 2 - restPoint| ≤ 2 * jac ^ 2 := by
    have h1 := hB 29 le_rfl
    have h3 : 20 * (1 / 9 : ℝ) ^ 29 ≤ jac ^ 2 := by norm_num [jac]
    rw [show 31 - 29 = 2 by norm_num] at h1
    linarith
  have h1 := hrest 1 le_rfl (by norm_num)
  rw [show 1 - 1 = 0 by norm_num, show 1 + 1 = 2 by norm_num] at h1
  -- the position before the exit
  have hm := mult_pos
  have hm' := ten_le_mult
  have hm'' := mult_le
  have hg := gapWidth_bounds
  set w := u 0 - (1 + gapWidth / 2) with hw
  -- error terms
  set θ₁ := (u 2 - restPoint) - E (u 1) with hθ₁
  set θ₂ := jac * y' - E y with hθ₂
  have b1 : |θ₁| ≤ 3 * jac ^ 2 := by
    refine (abs_sub _ _).trans ?_
    have := hE.bound (u 1)
    have h5 : tiny ≤ jac ^ 2 := by norm_num [tiny, jac]
    linarith
  have b2 : |θ₂| ≤ 11 * jac := by
    refine (abs_sub _ _).trans ?_
    have := hE.bound y
    have h5 : tiny ≤ jac := by norm_num [tiny, jac]
    have h6 : |jac * y'| ≤ jac * 10 := by
      rw [abs_mul, abs_of_pos hj]
      gcongr
    linarith
  have e1 : u 1 = restPoint + (jac * (u 0 - restPoint) + θ₁) / mult := by
    rw [← sub_eq_iff_eq_add', eq_div_iff hm.ne', hθ₁]
    linear_combination h1 - restPoint_eq
  have e2 : y = 3 + (u 0 + θ₂) / mult := by
    rw [← sub_eq_iff_eq_add', eq_div_iff hm.ne', hθ₂]
    rw [offsetO] at ho
    linear_combination ho
  have key : (mult ^ 2 - 2 * jac) * w = jac * gapWidth + θ₁ + jac * θ₂ - mult * E (u 0) := by
    have h3 : mult * (mult * u 0 + E (u 0)) = mult * u 1 + jac * (mult * y) + mult * offsetX := by
      rw [hx]; ring
    have h4 : mult * u 1 = mult * restPoint + (jac * (u 0 - restPoint) + θ₁) := by
      rw [e1, mul_add, mul_div_cancel₀ _ hm.ne']
    have h5 : mult * y = mult * 3 + (u 0 + θ₂) := by
      rw [e2, mul_add, mul_div_cancel₀ _ hm.ne']
    have h6 : mult * offsetX = mult ^ 2 * (1 + gapWidth / 2) - mult * restPoint -
        jac * (1 - restPoint) - jac * (3 * mult + 1) := by
      rw [offsetX]
      field_simp
    rw [h4, h5, h6] at h3
    rw [hw]
    linear_combination h3
  have hq : 99 ≤ mult ^ 2 - 2 * jac := by
    have := multSq_bounds.1
    rw [multSq] at this
    linarith
  have h5 : |(mult ^ 2 - 2 * jac) * w| ≤ 16 * jac ^ 2 := by
    rw [key]
    have h6 : |jac * θ₂| ≤ 11 * jac ^ 2 := by
      rw [abs_mul, abs_of_pos hj]
      calc jac * |θ₂| ≤ jac * (11 * jac) := by gcongr
        _ = _ := by ring
    have h7 : |mult * E (u 0)| ≤ jac ^ 2 := by
      rw [abs_mul, abs_of_pos hm]
      calc mult * |E (u 0)| ≤ 11 * (1 / 10 ^ 30) := by
            gcongr
            exact hE.bound _
        _ ≤ _ := by norm_num [jac]
    have h8 : |jac * gapWidth| ≤ jac ^ 2 := by
      rw [abs_mul, abs_of_pos hj, abs_of_pos (by linarith), sq]
      gcongr
      have : (3 : ℝ) / 10 ^ 20 ≤ jac := by norm_num [jac]
      linarith
    have h9 := abs_le.mp h6
    have h10 := abs_le.mp h7
    have h11 := abs_le.mp h8
    have h12 := abs_le.mp b1
    rw [abs_le]
    constructor <;> linarith
  rw [abs_mul, abs_of_pos (by linarith)] at h5
  have h6 : 99 * |w| ≤ (mult ^ 2 - 2 * jac) * |w| := by gcongr
  have h7 := abs_nonneg w
  have h8 : 0 ≤ jac ^ 2 := sq_nonneg _
  linarith

/-- If `E` is a perturbation with derivative `E'`, the position of a pseudo-orbit at the time of a
critical point `p` differs from `p` by at most `1 / 1000`. -/
theorem IsChain.abs_sub_crit_le (hE : IsPerturbation E E') {ι : ℤ → Site} {z s r : ℤ → ℝ}
    (hz : IsChain E E' ι z s r) {n : ℤ} {p : ℝ} (hn : ι n = .crit p) :
    |z n - p| ≤ 1 / 1000 := by
  have h1 := hz.pos_crit n p hn
  have h2 := abs_le.mp (hE.abs_deriv_le (z n))
  have h3 := abs_le.mp (hz.stable_le (n + 1))
  have h4 : |jac * r n| ≤ jac * 1 := by
    rw [abs_mul, abs_of_pos jac_pos]
    have := jac_pos
    gcongr
    exact (hz.unstable_le n).trans (by norm_num)
  have h5 := abs_le.mp h4
  have h6 := jac_le
  have h7 := tiny_le
  rw [abs_le]
  constructor <;> linarith

/-- Between the critical times `n₀` and `n₀ + N` the itinerary `ι` follows two blocks: from `n₀`
until `L'` steps before `n₀ + N` it agrees with the block with critical point `c` and words `χ`,
`ω` of length `L`, counted from `n₀`, and from there until `n₀ + N` with the block with critical
point `c'` and words `χ'`, `ω'` of length `L'`, counted from `n₀ + N`. The itinerary outside these
times is not restricted. -/
structure IsSegment (ι : ℤ → Site) (n₀ : ℤ) (N L L' : ℕ) (c c' : ℝ) (χ χ' : ℕ → Bool)
    (ω ω' : ℕ → ℕ) : Prop where
  /-- The first critical point lies between `54 / 10` and `57 / 10`. -/
  crit_left : c ∈ Set.Icc (54 / 10 : ℝ) (57 / 10)
  /-- The second critical point lies between `54 / 10` and `57 / 10`. -/
  crit_right : c' ∈ Set.Icc (54 / 10 : ℝ) (57 / 10)
  /-- The digits of the first block are at most `99`. -/
  digits : ∀ i, ω i ≤ 99
  /-- From the first critical time until the start of the second block the itinerary is the first
  block. -/
  left : ∀ d : ℤ, 0 ≤ d → d < N - L' → ι (n₀ + d) = block c χ ω L d
  /-- From the start of the second block until the second critical time the itinerary is the second
  block. -/
  right : ∀ d : ℤ, -L' ≤ d → d ≤ 0 → ι (n₀ + N + d) = block c' χ' ω' L' d
  /-- The distance of the two critical times is at least `2 * L + 33 + L'`. -/
  length : 2 * L + 33 + L' ≤ N

namespace IsSegment

variable {ι : ℤ → Site} {n₀ : ℤ} {N L L' : ℕ} {c c' : ℝ} {χ χ' : ℕ → Bool} {ω ω' : ℕ → ℕ}
  {z s r : ℤ → ℝ}

-- After the digits all branches are those of the two letters.
private theorem exists_letter (h : IsSegment ι n₀ N L L' c c' χ χ' ω ω') {j : ℕ}
    (hj : j + 1 + (2 * L + 3) ≤ N) : ∃ e, ι (n₀ + N - (j + 1)) = .reg (offsetB e) := by
  rcases le_or_gt (j + 1) L' with h1 | h1
  · have h2 := h.right (-(j + 1)) (by omega) (by omega)
    rw [block_neg (by omega)] at h2
    refine ⟨cut L' χ' false (- -((j : ℤ) + 1) - 1).toNat, ?_⟩
    rw [show n₀ + N - ((j : ℤ) + 1) = n₀ + N + -(j + 1) by ring, h2]
    rfl
  · have h2 := h.left (N - (j + 1)) (by omega) (by omega)
    rw [block_rest (by omega)] at h2
    refine ⟨false, ?_⟩
    rw [show n₀ + N - ((j : ℤ) + 1) = n₀ + (N - (j + 1)) by ring, h2]

private theorem letters (hE : IsPerturbation E E') (hz : IsChain E E' ι z s r)
    (h : IsSegment ι n₀ N L L' c c' χ χ' ω ω') (j : ℕ) (hj : j + (2 * L + 3) ≤ N) :
    z (n₀ + N - j) ∈ Set.Icc (41 / 10 : ℝ) (58 / 10) ∧ (1 ≤ j → ∃ e,
      ι (n₀ + N - j) = .reg (offsetB e) ∧ |z (n₀ + N - j) - (Cell.b e).center| ≤ 1 / 10) := by
  induction j with
  | zero =>
    refine ⟨?_, fun h => absurd h (by norm_num)⟩
    have h1 := h.right 0 (by omega) le_rfl
    rw [block_zero, add_zero] at h1
    have h2 := abs_le.mp (hz.abs_sub_crit_le hE h1)
    have h3 := h.crit_right
    rw [Nat.cast_zero, sub_zero]
    constructor <;> linarith [h3.1, h3.2]
  | succ j ih =>
    obtain ⟨h1, -⟩ := ih (by omega)
    obtain ⟨e, he⟩ := h.exists_letter (j := j) (by omega)
    have h2 := hz.pos_reg _ _ he
    rw [show n₀ + N - ((j : ℤ) + 1) + 1 = n₀ + N - j by ring] at h2
    have h3 := letter_step hE h2 (hz.pos_le _) h1
    push_cast
    exact ⟨h3.2, fun _ => ⟨e, he, h3.1⟩⟩

private theorem exit (hE : IsPerturbation E E') (hz : IsChain E E' ι z s r)
    (h : IsSegment ι n₀ N L L' c c' χ χ' ω ω') :
    |z (n₀ + 2 * L + 2) - (1 + gapWidth / 2)| ≤ 2 * jac ^ 2 := by
  have hlen := h.length
  have h1 : ∀ j : ℕ, 1 ≤ j → j ≤ 30 →
      ι (n₀ + 2 * L + 2 + j) = .reg (offsetB false) := by
    intro j hj hj'
    have := h.left (2 * L + 2 + j) (by omega) (by omega)
    rw [block_rest (by omega)] at this
    rw [show n₀ + 2 * (L : ℤ) + 2 + j = n₀ + (2 * L + 2 + j) by ring, this]
  have h2 : ι (n₀ + 2 * L + 2) = .reg offsetX := by
    have := h.left (2 * L + 2) (by omega) (by omega)
    rw [block_exit] at this
    rw [show n₀ + 2 * (L : ℤ) + 2 = n₀ + (2 * L + 2) by ring, this]
  have h3 : ι (n₀ + 2 * L + 1) = .reg offsetO := by
    have := h.left (2 * L + 1) (by omega) (by omega)
    rw [block_right (by omega) le_rfl, show (2 * (L : ℤ) + 1 - 1).toNat = 2 * L by omega,
      rightForcing_even] at this
    rw [show n₀ + 2 * (L : ℤ) + 1 = n₀ + (2 * L + 1) by ring, this]
  have h4 := exit_estimate hE (u := fun j => z (n₀ + 2 * L + 2 + j)) (y := z (n₀ + 2 * L + 1))
    (y' := z (n₀ + 2 * L)) (fun n => hz.pos_le _) (hz.pos_le _) ?_ ?_ ?_
  · simpa using h4
  · intro j hj hj'
    have := hz.pos_reg _ _ (h1 j hj hj')
    push_cast [Nat.cast_sub hj]
    rw [show n₀ + 2 * (L : ℤ) + 2 + j + 1 = n₀ + 2 * L + 2 + (j + 1) by ring,
      show n₀ + 2 * (L : ℤ) + 2 + j - 1 = n₀ + 2 * L + 2 + (j - 1) by ring] at this
    exact this
  · have := hz.pos_reg _ _ h3
    rw [show n₀ + 2 * (L : ℤ) + 1 + 1 = n₀ + 2 * L + 2 by ring, add_sub_cancel_right] at this
    simpa using this
  · have := hz.pos_reg _ _ h2
    rw [show n₀ + 2 * (L : ℤ) + 2 - 1 = n₀ + 2 * L + 1 by ring] at this
    simpa using this

private theorem site_odd (h : IsSegment ι n₀ N L L' c c' χ χ' ω ω') {i : ℕ} (hi : i ≤ L) :
    ι (n₀ + (2 * i + 1)) = .reg offsetO := by
  have hlen := h.length
  rw [h.left (2 * i + 1) (by omega) (by omega), block_right (by omega) (by omega),
    show (2 * (i : ℤ) + 1 - 1).toNat = 2 * i by omega, rightForcing_even]

private theorem site_even (h : IsSegment ι n₀ N L L' c c' χ χ' ω ω') {i : ℕ} (hi : i < L) :
    ι (n₀ + (2 * i + 2)) = .reg (offsetA (ω i)) := by
  have hlen := h.length
  rw [h.left (2 * i + 2) (by omega) (by omega), block_right (by omega) (by omega),
    show (2 * (i : ℤ) + 2 - 1).toNat = 2 * i + 1 by omega, rightForcing_odd]

private theorem digit_eq (hE : IsPerturbation E E') (hz : IsChain E E' ι z s r)
    (h : IsSegment ι n₀ N L L' c c' χ χ' ω ω') {i : ℕ} (hi : i < L) :
    |multSq * z (n₀ + (2 * i + 2)) - (z (n₀ + (2 * i + 4)) + jac ^ 2 * z (n₀ + 2 * i) +
      digit (ω i))| ≤ 13 * tiny := by
  have h1 := hz.pos_reg _ _ (h.site_odd (i := i) (by omega))
  have h2 := hz.pos_reg _ _ (h.site_even hi)
  have h3 := hz.pos_reg _ _ (h.site_odd (i := i + 1) (by omega))
  push_cast at h3
  rw [show n₀ + (2 * (i : ℤ) + 1) + 1 = n₀ + (2 * i + 2) by ring,
    show n₀ + (2 * (i : ℤ) + 1) - 1 = n₀ + 2 * i by ring] at h1
  rw [show n₀ + (2 * (i : ℤ) + 2) + 1 = n₀ + (2 * i + 3) by ring,
    show n₀ + (2 * (i : ℤ) + 2) - 1 = n₀ + (2 * i + 1) by ring] at h2
  rw [show n₀ + (2 * ((i : ℤ) + 1) + 1) + 1 = n₀ + (2 * i + 4) by ring,
    show n₀ + (2 * ((i : ℤ) + 1) + 1) - 1 = n₀ + (2 * i + 2) by ring,
    show n₀ + (2 * ((i : ℤ) + 1) + 1) = n₀ + (2 * i + 3) by ring] at h3
  exact two_step hE (by rw [one_mul]; exact h1) (by rw [one_mul]; exact h2)
    (by rw [one_mul]; exact h3)

private theorem digits_le (hE : IsPerturbation E E') (hz : IsChain E E' ι z s r)
    (h : IsSegment ι n₀ N L L' c c' χ χ' ω ω') (j : ℕ) (hj : j ≤ L) :
    |z (n₀ + (2 * (L - j : ℕ) + 2))| ≤ 1 + gapWidth / 2 + 2 * jac ^ 2 := by
  induction j with
  | zero =>
    have h1 := abs_le.mp (h.exit hE hz)
    have h2 := gapWidth_bounds
    have h3 := sq_nonneg jac
    rw [Nat.sub_zero, show n₀ + (2 * (L : ℤ) + 2) = n₀ + 2 * L + 2 by ring, abs_le]
    constructor <;> linarith
  | succ j ih =>
    have h1 := abs_le.mp (ih (by omega))
    have h2 := abs_le.mp (h.digit_eq hE hz (i := L - (j + 1)) (by omega))
    have h3 := abs_le.mp (abs_digit_le (h.digits (L - (j + 1))))
    have h4 := abs_le.mp (hz.pos_le (n₀ + 2 * (L - (j + 1) : ℕ)))
    have h5 := multSq_bounds
    have h6 := gapWidth_bounds
    have h7 := tiny_le
    rw [show n₀ + (2 * ((L - j : ℕ) : ℤ) + 2) = n₀ + (2 * ((L - (j + 1) : ℕ) : ℤ) + 4) by
      omega] at h1
    rw [jac_sq] at *
    generalize z (n₀ + (2 * ((L - (j + 1) : ℕ) : ℤ) + 2)) = y at *
    generalize z (n₀ + (2 * ((L - (j + 1) : ℕ) : ℤ) + 4)) = y₄ at *
    generalize z (n₀ + 2 * ((L - (j + 1) : ℕ) : ℤ)) = y₀ at *
    have h8 : (0 : ℝ) < multSq := multSq_pos
    rw [abs_le]
    constructor
    · by_contra hcon
      push Not at hcon
      have h9 : multSq * y < multSq * -(1 + gapWidth / 2 + 2 * (1 / 10 ^ 24)) := by gcongr
      have h10 : 100 * (gapWidth / 2 + 2 * (1 / 10 ^ 24)) ≤
        multSq * (gapWidth / 2 + 2 * (1 / 10 ^ 24)) := by gcongr <;> linarith
      linarith
    · by_contra hcon
      push Not at hcon
      have h9 : multSq * (1 + gapWidth / 2 + 2 * (1 / 10 ^ 24)) < multSq * y := by gcongr
      have h10 : 100 * (gapWidth / 2 + 2 * (1 / 10 ^ 24)) ≤
        multSq * (gapWidth / 2 + 2 * (1 / 10 ^ 24)) := by gcongr <;> linarith
      linarith

private theorem digits_le' (hE : IsPerturbation E E') (hz : IsChain E E' ι z s r)
    (h : IsSegment ι n₀ N L L' c c' χ χ' ω ω') {i : ℕ} (hi : i ≤ L) :
    |z (n₀ + (2 * i + 2))| ≤ 1 + gapWidth / 2 + 2 * jac ^ 2 := by
  have := h.digits_le hE hz (L - i) (by omega)
  rwa [show L - (L - i) = i by omega] at this

/-- Let `E` be a perturbation with derivative `E'`, and let `z` be a pseudo-orbit whose itinerary
`ι` satisfies `IsSegment` for the critical times `n₀` and `n₀ + N`. At every time strictly between
them the site of `ι` is the affine branch of a cell which is not that of a critical point, and `z`
lies in this cell. -/
theorem exists_cell (hE : IsPerturbation E E') (hz : IsChain E E' ι z s r)
    (h : IsSegment ι n₀ N L L' c c' χ χ' ω ω') {d : ℕ} (hd : 0 < d) (hd' : d < N) :
    ∃ κ : Cell, (∀ i, κ ≠ .c i) ∧ ι (n₀ + d) = .reg κ.offset ∧
      |z (n₀ + d) - κ.center| ≤ κ.radius := by
  have hlen := h.length
  have hg := gapWidth_bounds
  have hq := multSq_pos
  rcases lt_trichotomy d (2 * L + 2) with h1 | rfl | h1
  · rcases Nat.even_or_odd' d with ⟨i, rfl | rfl⟩
    · obtain ⟨i, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
      have hi : i < L := by omega
      have h2 := h.site_even hi
      have h3 := abs_le.mp (h.digit_eq hE hz hi)
      have h4 := abs_le.mp (h.digits_le' hE hz (i := i + 1) (by omega))
      have h5 := abs_le.mp (hz.pos_le (n₀ + 2 * i))
      have h7 := tiny_le
      have h8 := h.digits i
      push_cast at h4 ⊢
      rw [show n₀ + 2 * ((i : ℤ) + 1) = n₀ + (2 * i + 2) by ring]
      rw [show n₀ + (2 * ((i : ℤ) + 1) + 2) = n₀ + (2 * i + 4) by ring] at h4
      refine ⟨.a ⟨ω i, by omega⟩, by simp, h2, ?_⟩
      change |z (n₀ + (2 * i + 2)) - digit (ω i) / multSq| ≤
        (1 + gapWidth / 2 + 13 * jac ^ 2) / multSq
      rw [jac_sq] at *
      have e1 : z (n₀ + (2 * i + 2)) - digit (ω i) / multSq =
          (multSq * z (n₀ + (2 * i + 2)) - digit (ω i)) / multSq := by
        field_simp
      rw [e1, abs_div, abs_of_pos hq]
      gcongr
      rw [abs_le]
      constructor <;> linarith
    · have hi : i ≤ L := by omega
      have h2 := h.site_odd hi
      have h3 := hz.pos_reg _ _ h2
      have h4 := abs_le.mp (h.digits_le' hE hz hi)
      have h5 := abs_le.mp (hz.pos_le (n₀ + 2 * i))
      have h6 := abs_le.mp (hE.bound (z (n₀ + (2 * i + 1))))
      have h7 := tiny_le
      have h8 := jac_le
      have h9 := jac_pos
      have h10 := mult_pos
      have h11 := ten_le_mult
      push_cast
      rw [show n₀ + (2 * (i : ℤ) + 1) + 1 = n₀ + (2 * i + 2) by ring,
        show n₀ + (2 * (i : ℤ) + 1) - 1 = n₀ + 2 * i by ring, offsetO] at h3
      refine ⟨.o, by simp, h2, ?_⟩
      change |z (n₀ + (2 * i + 1)) - 3| ≤ 1 / 5
      have e1 : mult * (z (n₀ + (2 * i + 1)) - 3) =
          z (n₀ + (2 * i + 2)) + jac * z (n₀ + 2 * i) - E (z (n₀ + (2 * i + 1))) := by
        linear_combination h3
      have h12 : |jac * z (n₀ + 2 * i)| ≤ 1 / 10 ^ 12 * 10 := by
        rw [abs_mul, abs_of_pos h9]
        exact mul_le_mul h8 (hz.pos_le _) (abs_nonneg _) (by norm_num)
      have h13 := abs_le.mp h12
      have h14 : |mult * (z (n₀ + (2 * i + 1)) - 3)| ≤ 11 / 10 := by
        rw [e1, abs_le]
        rw [jac_sq] at h4
        constructor <;> linarith
      rw [abs_mul, abs_of_pos h10] at h14
      nlinarith [abs_nonneg (z (n₀ + (2 * i + 1)) - 3)]
  · have h2 := h.left (2 * L + 2) (by omega) (by omega)
    rw [block_exit] at h2
    push_cast
    refine ⟨.x, by simp, h2, ?_⟩
    have h3 := h.exit hE hz
    change |z (n₀ + (2 * L + 2)) - (1 + gapWidth / 2)| ≤ gapWidth / 4
    rw [show n₀ + (2 * (L : ℤ) + 2) = n₀ + 2 * L + 2 by ring]
    rw [jac_sq] at h3
    refine h3.trans ?_
    linarith
  · obtain ⟨-, h2⟩ := h.letters hE hz (N - d) (by omega)
    obtain ⟨e, he, he'⟩ := h2 (by omega)
    rw [show n₀ + N - ((N - d : ℕ) : ℤ) = n₀ + d by omega] at he he'
    exact ⟨.b e, by simp, he, he'⟩

end IsSegment

end MathlibExt.Dynamics.HenonWanderingDomain
