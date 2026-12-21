/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.Polytope.LiftedPairs
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# An unbounded family of projectively unique polytopes

Use two copies of the points `(1, t, t²)` for successive powers of two in complementary
coordinate planes of projective space. We force the copies to agree both at matching
indices and, after a diagonal change of scale, at consecutive indices. This determines
the whole sequence from its first point. The auxiliary coordinates and lifted pairs
needed to enforce both comparisons are independent of the length of the sequence.

Each of three blocks has coordinates `P, Q, T`. Comparisons between single coordinates
fix their relative scales. One more comparison, `P + T` against `Q`, then allows a row
to encode doubling by tying `P` with `T` and `P + T` with `Q`. The two comparisons of
the polygons use respectively equal and doubled coefficients. More precisely, for
`s = 1, 2` the restrictions of a suitable row to the two parabolas are
`(x - s*t)(x - s*w)` and `s*(x - t)(x - w)`. Use first `w = t` and then a neighbour
`w` of `t` among the sample parameters. Both rows are nonnegative and the second also
vanishes at the neighbour. This extra zero witnesses independence after transfer.

Thus, after normalizing the first coordinate, the remaining coordinates at `s*t` in
the first polygon equal those at `t` in the second multiplied by `s` and `s²`. Taking
`s = 1` identifies the two copies. Taking `s = 2` now gives a recurrence within a single
copy. The free scale of each block lets us prescribe the initial values at `t = 1`.
-/

noncomputable section

namespace MathlibExt.Geometry.Polytope.ProjectiveRigidity

open MathlibExt.Geometry.ProjectivelyUniquePolytopesOWR11136Problem019Wanted

private abbrev Coord := Fin 3 × Fin 3
private abbrev PairIdx := Fin 3 × Fin 7
private abbrev Vec := Coord → ℝ
private abbrev Pairs := PairIdx → Bool → Vec

private def unit (k i : Fin 3) : Vec := Pi.single (k, i) 1

private def pairs : Pairs := fun (k, j) b =>
  if b then ![unit k 0, unit k 1, unit k 2, unit k 0, unit k 0, unit k 2, unit k 0 + unit k 2] j
  else ![0, 0, 0, unit k 1, unit k 2, unit k 1, unit k 1] j

private lemma unit_dot (p : Vec) (k i : Fin 3) : p ⬝ᵥ unit k i = p (k, i) :=
  dotProduct_single_one _ _

private lemma dot_nn {p v : Vec} (hp : ∀ i, 0 ≤ p i) (hv : ∀ i, 0 ≤ v i) : 0 ≤ p ⬝ᵥ v :=
  Finset.sum_nonneg fun i _ => mul_nonneg (hp i) (hv i)

private lemma unit_nn (k i : Fin 3) (l : Coord) : 0 ≤ unit k i l := by
  unfold unit; rw [Pi.single_apply]; split <;> simp

private lemma pairs_nn (j : PairIdx) (b : Bool) (i : Coord) : 0 ≤ pairs j b i := by
  obtain ⟨k, j⟩ := j
  cases b <;> fin_cases j <;> simp [pairs, unit_nn, add_nonneg (unit_nn k 0 i) (unit_nn k 2 i)]

private lemma tracks_unit {v : Vec} {k i : Fin 3} (h : ∀ l, Tracks (unit k i l) (v l)) :
    ∃ t : ℝ, 0 < t ∧ v = t • unit k i := by
  refine ⟨v (k, i), (h _).2 (by simp [unit]), ?_⟩
  funext l
  by_cases e : l = (k, i)
  · simp [unit, e]
  have hz : unit k i l = 0 := by simp [unit, e]
  simp [hz, (h l).1 hz]

private lemma tracks_sum {v : Vec} {k : Fin 3}
    (h : ∀ l, Tracks ((unit k 0 + unit k 2) l) (v l)) :
    ∃ u w : ℝ, v = u • unit k 0 + w • unit k 2 := by
  refine ⟨v (k, 0), v (k, 2), ?_⟩
  funext l
  by_cases e : l = (k, 0)
  · simp [unit, e]
  by_cases f : l = (k, 2)
  · simp [unit, f]
  have hz := (h l).1 (by simp [unit, e, f])
  simp [hz, unit, e, f]

variable {A : Type} {a a' : A → Vec} {q : Pairs}

private lemma rescale (h : PreservesRows a a' pairs q) (d : Vec) (hd : ∀ i, 0 < d i) :
    PreservesRows a (fun x => d * a' x) pairs (fun j b => d * q j b) := by
  have mul {x y : ℝ} (i) (h : Tracks x y) : Tracks x (d i * y) :=
    ⟨fun hx => by rw [h.1 hx, mul_zero], fun hx => mul_pos (hd i) (h.2 hx)⟩
  refine ⟨fun x i => mul i (h.1 x i), fun j b i => mul i (h.2.1 j b i), fun p hp => ?_⟩
  obtain ⟨r, hr, ha, hq⟩ := h.2.2 p hp
  have eq (v : Vec) : (r / d) ⬝ᵥ (d * v) = r ⬝ᵥ v := by
    apply Finset.sum_congr rfl
    intro i _
    simp only [Pi.div_apply, Pi.mul_apply, ← mul_assoc, div_mul_cancel₀ _ (hd i).ne']
  refine ⟨r / d, fun i => ?_, fun x => by rw [eq]; exact ha x, fun j hj => ?_⟩
  · exact ⟨fun hi => by simp [((hr i).1 hi)], fun hi => div_pos ((hr i).2 hi) (hd i)⟩
  · rw [eq, eq]; exact hq j hj

private def Fixed (q : Pairs) (j : PairIdx) : Prop :=
  ∃ t : ℝ, 0 < t ∧ ∀ b, q j b = t • pairs j b

private lemma fixed_tie {j : PairIdx} (h : Fixed q j) {r : Vec}
    (he : r ⬝ᵥ q j true = r ⬝ᵥ q j false) : r ⬝ᵥ pairs j true = r ⬝ᵥ pairs j false := by
  obtain ⟨t, ht, h⟩ := h
  rw [h, h, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul] at he
  exact mul_left_cancel₀ ht.ne' he

private lemma fix_single (hq : ∀ j b i, Tracks (pairs j b i) (q j b i)) (j : PairIdx)
    {k i : Fin 3} (h : pairs j true = unit k i) (hz : pairs j false = 0) : Fixed q j := by
  obtain ⟨t, ht, he⟩ := tracks_unit (k := k) (i := i) (v := q j true) (h ▸ hq j true)
  refine ⟨t, ht, ?_⟩
  rintro (_ | _)
  · rw [hz, smul_zero]; exact funext fun l => (hq j false l).1 (by rw [hz]; rfl)
  · rwa [h]

private lemma fix_edge (hq : ∀ j b i, Tracks (pairs j b i) (q j b i)) (j : PairIdx)
    {k i l : Fin 3} (h : pairs j true = unit k i) (h' : pairs j false = unit k l)
    (htie : (1 : Vec) ⬝ᵥ q j true = (1 : Vec) ⬝ᵥ q j false) : Fixed q j := by
  obtain ⟨t, ht, he⟩ := tracks_unit (k := k) (i := i) (v := q j true) (h ▸ hq j true)
  obtain ⟨s, _, he'⟩ := tracks_unit (k := k) (i := l) (v := q j false) (h' ▸ hq j false)
  have : t = s := by simpa [he, he', dotProduct_smul, unit_dot] using htie
  subst s
  refine ⟨t, ht, ?_⟩
  rintro (_ | _)
  · rwa [h']
  · rwa [h]

/-- Fix the three comparisons of single coordinates first. For the last pair use
rows of type `(1,1,0)` and `(0,1,1)` to isolate the two summands. -/
private lemma fix_pairs (h : PreservesRows a a' pairs q) (ha : ∀ x i, 0 ≤ a x i)
    (ones : ∀ j, (1 : Vec) ⬝ᵥ pairs j true = (1 : Vec) ⬝ᵥ pairs j false →
      (1 : Vec) ⬝ᵥ q j true = (1 : Vec) ⬝ᵥ q j false) : ∀ j, Fixed q j := by
  rintro ⟨k, j⟩
  have e₀ : Fixed q (k, 3) := fix_edge h.2.1 _ (k := k) (i := 0) (l := 1) rfl rfl
    (ones _ (by simp [pairs, unit_dot]))
  have e₁ : Fixed q (k, 4) := fix_edge h.2.1 _ (k := k) (i := 0) (l := 2) rfl rfl
    (ones _ (by simp [pairs, unit_dot]))
  have e₂ : Fixed q (k, 5) := fix_edge h.2.1 _ (k := k) (i := 2) (l := 1) rfl rfl
    (ones _ (by simp [pairs, unit_dot]))
  fin_cases j
  · exact fix_single h.2.1 (k, 0) (k := k) (i := 0) rfl rfl
  · exact fix_single h.2.1 (k, 1) (k := k) (i := 1) rfl rfl
  · exact fix_single h.2.1 (k, 2) (k := k) (i := 2) rfl rfl
  · exact e₀
  · exact e₁
  · exact e₂
  change Fixed q (k, 6)
  obtain ⟨u, w, hu⟩ := tracks_sum (k := k) (v := q (k, 6) true) (h.2.1 (k, 6) true)
  obtain ⟨t, ht, he⟩ := tracks_unit (k := k) (i := 1) (v := q (k, 6) false) (h.2.1 (k, 6) false)
  have aux (p : Vec) (hp : ∀ i, 0 ≤ p i) (hs : p (k, 0) + p (k, 2) = p (k, 1)) :
      ∃ r : Vec, (∀ i, Tracks (p i) (r i)) ∧
        (p (k, 0) = p (k, 1) → r (k, 0) = r (k, 1)) ∧
        (p (k, 2) = p (k, 1) → r (k, 2) = r (k, 1)) ∧
        u * r (k, 0) + w * r (k, 2) = t * r (k, 1) := by
    obtain ⟨r, hr, _, hq⟩ := h.2.2 p fun x => dot_nn hp (ha x)
    refine ⟨r, hr, fun h₀ => ?_, fun h₂ => ?_, ?_⟩
    · simpa [pairs, unit_dot] using fixed_tie e₀ (hq _ (by simpa [pairs, unit_dot] using h₀))
    · simpa [pairs, unit_dot] using fixed_tie e₂ (hq _ (by simpa [pairs, unit_dot] using h₂))
    · simpa [hu, he, dotProduct_add, dotProduct_smul, unit_dot] using
        hq (k, 6) (by simpa [pairs, dotProduct_add, unit_dot] using hs)
  have hut : u = t := by
    obtain ⟨r, hr, h₀, _, eq⟩ := aux (fun i => if i.2 = 2 then 0 else 1)
      (by intro; split <;> simp) (by simp)
    rw [(hr (k, 2)).1 rfl, h₀ rfl, mul_zero, add_zero] at eq
    exact mul_right_cancel₀ ((hr (k, 1)).2 one_pos).ne' eq
  have hwt : w = t := by
    obtain ⟨r, hr, _, h₂, eq⟩ := aux (fun i => if i.2 = 0 then 0 else 1)
      (by intro; split <;> simp) (by simp)
    rw [(hr (k, 0)).1 rfl, h₂ rfl, mul_zero, zero_add] at eq
    exact mul_right_cancel₀ ((hr (k, 1)).2 one_pos).ne' eq
  subst u w
  refine ⟨t, ht, ?_⟩
  rintro (_ | _)
  · exact he
  · exact hu.trans (smul_add t (unit k 0) (unit k 2)).symm

private abbrev Index (n : ℕ) := Bool × Fin (n + 3)

-- The first and last blocks use opposite orders, so doubling acts in opposite directions.
private def slot (b : Bool) (k : Fin 3) : Fin 3 :=
  if b then ![0, 1, 1] k else ![1, 0, 0] k

private def coeff (p : Vec) (b : Bool) (k : Fin 3) := p (k, slot b k)

private def core (n : ℕ) (x : Index n) (i : Coord) : ℝ :=
  if i.2 = slot x.1 i.1 then ((2 : ℝ) ^ x.2.val) ^ i.1.val else 0

variable {n : ℕ} {v : Index n → Vec}

private lemma core_nn (n : ℕ) (x : Index n) (i : Coord) : 0 ≤ core n x i := by
  unfold core; split <;> positivity

private lemma core_coeff (x : Index n) (k : Fin 3) :
    coeff (core n x) x.1 k = ((2 : ℝ) ^ x.2.val) ^ k.val := by simp [coeff, core]

private lemma core_dot (x : Index n) (p : Vec) :
    p ⬝ᵥ core n x = coeff p x.1 0 + coeff p x.1 1 * 2 ^ x.2.val +
      coeff p x.1 2 * (2 ^ x.2.val) ^ 2 := by
  have sum (k : Fin 3) : (∑ i, p (k, i) * core n x (k, i)) =
      coeff p x.1 k * ((2 : ℝ) ^ x.2.val) ^ k.val := by
    rw [Finset.sum_eq_single (slot x.1 k)]
    · simp [core, coeff]
    · intro i _ hi; simp [core, hi]
    · simp
  rw [dotProduct, Fintype.sum_prod_type, Fin.sum_univ_three, sum, sum, sum]
  simp

private lemma off_block (k : Fin 3) (x : Index n) :
    0 < (fun i : Coord => if i.1 = k then (0 : ℝ) else 1) ⬝ᵥ core n x := by
  rw [core_dot]
  fin_cases k <;> norm_num [coeff] <;> positivity

private lemma realize_order (n : ℕ) (j : PairIdx) (b : Bool) :
    ∃ p : Vec, (∀ x, 0 < p ⬝ᵥ core n x) ∧ p ⬝ᵥ pairs j b < p ⬝ᵥ pairs j (!b) := by
  obtain ⟨k, j⟩ := j
  let r : Vec := fun i => ![1, 2, 3] i.2
  have ne : r ⬝ᵥ pairs (k, j) b ≠ r ⬝ᵥ pairs (k, j) (!b) := by
    cases b <;> fin_cases j <;> norm_num [pairs, dotProduct_add, unit_dot, r]
  obtain ⟨p, hp⟩ : ∃ p : Vec, p ⬝ᵥ pairs (k, j) b < p ⬝ᵥ pairs (k, j) (!b) := by
    rcases ne.lt_or_gt with h | h
    · exact ⟨r, h⟩
    · exact ⟨-r, by simpa using h⟩
  let u : Vec := fun i => if i.1 = k then 0 else 1
  have hu (c : Bool) : u ⬝ᵥ pairs (k, j) c = 0 := by
    cases c <;> fin_cases j <;> simp [pairs, dotProduct_add, unit_dot, u]
  let f := fun x => -(p ⬝ᵥ core n x) / (u ⬝ᵥ core n x)
  obtain ⟨y, _, hy⟩ := Finset.univ.exists_max_image f Finset.univ_nonempty
  refine ⟨p + (f y + 1) • u, fun x => ?_, by simpa [add_dotProduct, smul_dotProduct, hu]⟩
  have h : f x < f y + 1 := (hy x (Finset.mem_univ _)).trans_lt (lt_add_one _)
  have hh : -(p ⬝ᵥ core n x) < (f y + 1) * (u ⬝ᵥ core n x) :=
    (div_lt_iff₀ (off_block k x)).mp h
  rw [add_dotProduct, smul_dotProduct, smul_eq_mul]
  linarith

private lemma expose_core (x : Index n) :
    ∃ p : Vec, p ⬝ᵥ core n x = 0 ∧ ∀ y, y ≠ x → 0 < p ⬝ᵥ core n y := by
  let t := (2 : ℝ) ^ x.2.val
  let p : Vec := fun i => if i.2 = slot x.1 i.1 then ![t ^ 2, -(2 * t), 1] i.1 else 1
  have eval (y : Index n) (h : y.1 = x.1) : p ⬝ᵥ core n y = (2 ^ y.2.val - t) ^ 2 := by
    rw [core_dot]
    simp [coeff, p, h]; ring
  refine ⟨p, by simp [eval x rfl, t], fun y hy => ?_⟩
  by_cases h : y.1 = x.1
  · rw [eval y h]
    apply sq_pos_of_ne_zero
    intro he
    exact hy (Prod.ext h (Fin.ext (Nat.pow_right_injective (by norm_num : 2 ≤ 2)
      (by exact_mod_cast (sub_eq_zero.mp he : (2 : ℝ) ^ y.2.val = 2 ^ x.2.val)))))
  have hn (k) : slot y.1 k ≠ slot x.1 k := by
    revert h; cases y.1 <;> cases x.1 <;> fin_cases k <;> simp [slot]
  rw [core_dot]
  simp only [coeff, hn, ↓reduceIte, p]; positivity

/-- Read the three possibly nonzero coordinates of a transferred core vector. -/
private lemma eval_copy (h : PreservesRows (core n) v pairs q) (x : Index n) (p : Vec) :
    p ⬝ᵥ v x = coeff p x.1 0 * coeff (v x) x.1 0 + coeff p x.1 1 * coeff (v x) x.1 1 +
      coeff p x.1 2 * coeff (v x) x.1 2 := by
  have sum (k : Fin 3) : (∑ i, p (k, i) * v x (k, i)) = coeff p x.1 k * coeff (v x) x.1 k := by
    rw [Finset.sum_eq_single (slot x.1 k)]
    · rfl
    · intro i _ hi
      rw [(h.1 x (k, i)).1 (by simp [core, hi]), mul_zero]
    · simp
  rw [dotProduct, Fintype.sum_prod_type]
  simp only [sum, Fin.sum_univ_three]

private lemma copy_pos (h : PreservesRows (core n) v pairs q) (x : Index n) (k : Fin 3) :
    0 < coeff (v x) x.1 k := by
  apply (h.1 x (k, slot x.1 k)).2
  change 0 < coeff (core n x) x.1 k
  rw [core_coeff]; positivity

private def ratio (v : Index n → Vec) (x : Index n) (k : Fin 3) :=
  coeff (v x) x.1 k / coeff (v x) x.1 0

private lemma normalize_eval (h : PreservesRows (core n) v pairs q) (x : Index n) (p : Vec) :
    p ⬝ᵥ v x / coeff (v x) x.1 0 = coeff p x.1 0 + coeff p x.1 1 * ratio v x 1 +
      coeff p x.1 2 * ratio v x 2 := by
  rw [eval_copy h]
  unfold ratio
  have hp := copy_pos h x 0
  field_simp

-- Adjacent samples have no other sample strictly between them.
private lemma gap (i j : ℕ) : (2 : ℝ) ^ i ≤ 2 ^ j ∨ (2 : ℝ) * 2 ^ j ≤ 2 ^ i := by
  rcases le_or_gt i j with h | h
  · exact Or.inl (pow_le_pow_right₀ (by norm_num) h)
  · right; rw [mul_comm, ← pow_succ]; exact pow_le_pow_right₀ (by norm_num) h

private lemma nonneg_secant (i j : ℕ) {w : ℝ}
    (hw : w = 2 ^ j ∨ w = 2 * 2 ^ j ∨ 2 * w = 2 ^ j) :
    0 ≤ ((2 : ℝ) ^ i - 2 ^ j) * (2 ^ i - w) := by
  rcases hw with h | h | h
  · rw [h]; exact mul_self_nonneg _
  · rcases gap i j with v | v
    · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr v)
        (by linarith [pow_pos (by norm_num : (0 : ℝ) < 2) j])
    · exact mul_nonneg (by linarith [pow_pos (by norm_num : (0 : ℝ) < 2) j]) (by linarith)
  · rcases gap j i with v | v
    · exact mul_nonneg (sub_nonneg.mpr v) (by linarith [pow_pos (by norm_num : (0 : ℝ) < 2) j])
    · exact mul_nonneg_of_nonpos_of_nonpos (by linarith [pow_pos (by norm_num : (0 : ℝ) < 2) j])
        (by linarith)

private lemma neighbour (j : Fin (n + 3)) :
    ∃ k : Fin (n + 3), (2 : ℝ) ^ k.val ≠ 2 ^ j.val ∧
      (2 ^ k.val = (2 : ℝ) * 2 ^ j.val ∨ (2 : ℝ) * 2 ^ k.val = 2 ^ j.val) := by
  have hp := pow_pos (by norm_num : (0 : ℝ) < 2) j.val
  by_cases h : j.val + 1 < n + 3
  · refine ⟨⟨j.val + 1, h⟩, ?_, Or.inl ?_⟩ <;> simp only [pow_succ] <;> linarith
  let k : Fin (n + 3) := ⟨j.val - 1, by omega⟩
  have he : (2 : ℝ) * 2 ^ k.val = 2 ^ j.val := by
    rw [mul_comm, ← pow_succ, show k.val + 1 = j.val by dsimp [k]; omega]
  exact ⟨k, by linarith, Or.inr he⟩

-- On the first copy the roots are st, sw. On the other they are t, w.
private def probe (s t w : ℝ) : Vec := fun (k, i) =>
  ![![s * t * w, s * (s * t * w), s * t * w],
    ![-(s * (t + w)), -(s * (t + w)), -(s * (t + w))], ![1, s, 1]] k i

private lemma probe_left (s t w : ℝ) (i : Fin (n + 3)) :
    probe s t w ⬝ᵥ core n (false, i) = (2 ^ i.val - s * t) * (2 ^ i.val - s * w) := by
  rw [core_dot]; simp [coeff, probe, slot]; ring

private lemma probe_right (s t w : ℝ) (j : Fin (n + 3)) :
    probe s t w ⬝ᵥ core n (true, j) = s * ((2 ^ j.val - t) * (2 ^ j.val - w)) := by
  rw [core_dot]; simp [coeff, probe, slot]; ring

private lemma probe_nn {s w : ℝ} (hs : 0 < s) {i j : Fin (n + 3)}
    (he : (2 : ℝ) ^ i.val = s * 2 ^ j.val)
    (hw : w = 2 ^ j.val ∨ w = 2 * 2 ^ j.val ∨ 2 * w = 2 ^ j.val) (x : Index n) :
    0 ≤ probe s (2 ^ j.val) w ⬝ᵥ core n x := by
  obtain ⟨b, l⟩ := x
  cases b
  · rw [probe_left, ← he]
    apply nonneg_secant
    rw [he]
    rcases hw with h | h | h
    · exact Or.inl (by rw [h])
    · exact Or.inr (Or.inl (by rw [h]; ring))
    · exact Or.inr (Or.inr (by rw [← h]; ring))
  · rw [probe_right]; exact mul_nonneg hs.le (nonneg_secant _ _ hw)

private lemma force_block {p r : Vec} (k : Fin 3) {s : ℝ} (hs : s = 1 ∨ s = 2)
    (h₁ : p (k, 1) = s * p (k, 0)) (h₂ : p (k, 2) = p (k, 0))
    (ht : ∀ j, p ⬝ᵥ pairs j true = p ⬝ᵥ pairs j false → r ⬝ᵥ pairs j true = r ⬝ᵥ pairs j false) :
    r (k, 1) = s * r (k, 0) := by
  have h₃ := ht (k, 3)
  have h₄ := ht (k, 4)
  have h₆ := ht (k, 6)
  simp only [pairs, ↓reduceIte, Bool.false_eq_true, Matrix.cons_val,
    dotProduct_add, unit_dot] at h₃ h₄ h₆
  rcases hs with rfl | rfl
  · linarith [h₃ (by linarith)]
  · linarith [h₄ h₂.symm, h₆ (by linarith)]

/-- Transfer of a tangent or secant. The two copies see related coefficients even after
an arbitrary change of realization. -/
private lemma transfer_probe (h : PreservesRows (core n) v pairs q) (fix : ∀ j, Fixed q j)
    {s w : ℝ} (hs : s = 1 ∨ s = 2) {i j : Fin (n + 3)}
    (he : (2 : ℝ) ^ i.val = s * 2 ^ j.val)
    (hw : w = 2 ^ j.val ∨ w = 2 * 2 ^ j.val ∨ 2 * w = 2 ^ j.val) :
    ∃ c d e : ℝ, 0 < e ∧
      s * c + d * ratio v (false, i) 1 + e * ratio v (false, i) 2 = 0 ∧
      ∀ k, Tracks (s * ((2 ^ k.val - 2 ^ j.val) * (2 ^ k.val - w)))
        (c + d * ratio v (true, k) 1 + s * e * ratio v (true, k) 2) := by
  have hs' : 0 < s := by rcases hs with rfl | rfl <;> norm_num
  let p := probe s (2 ^ j.val) w
  obtain ⟨r, hr, hv, hq⟩ := h.2.2 p (probe_nn hs' he hw)
  have ties (z) (hz : p ⬝ᵥ pairs z true = p ⬝ᵥ pairs z false) := fixed_tie (fix z) (hq z hz)
  have h₀ := force_block 0 hs (p := p) (r := r) rfl rfl ties
  have h₁ := force_block 1 (Or.inl rfl) (p := p) (r := r) (one_mul _).symm rfl ties
  have h₂ := force_block 2 hs (p := p) (r := r) (mul_one _).symm rfl ties
  rw [one_mul] at h₁
  refine ⟨r (0, 0), r (1, 0), r (2, 0), (hr _).2 one_pos, ?_, fun k => ?_⟩
  · have hz := (hv (false, i)).1 (by unfold p; rw [probe_left, ← he, sub_self, zero_mul])
    have eq := normalize_eval h (false, i) r
    rw [hz, zero_div] at eq
    simpa [coeff, slot, h₀] using eq.symm
  · have eq := normalize_eval h (true, k) r
    have hn := copy_pos h (true, k) 0
    have ht := hv (true, k)
    unfold p at ht
    rw [probe_right] at ht
    have : Tracks (s * ((2 ^ k.val - 2 ^ j.val) * (2 ^ k.val - w)))
        (r ⬝ᵥ v (true, k) / coeff (v (true, k)) true 0) :=
      ⟨fun h₀ => by rw [ht.1 h₀, zero_div], fun h₀ => div_pos (ht.2 h₀) hn⟩
    rw [eq] at this
    simpa [coeff, slot, h₁, h₂] using this

-- Two independent equations in the two affine coordinates. The third point witnesses
-- independence: it lies on the second line but not the first.
private lemma two_lines {s u v x y z w c d e f g l : ℝ}
    (hl : 0 < l) (ha : s * c + d * u + e * v = 0) (hb : c + d * x + s * e * y = 0)
    (hc : 0 < c + d * z + s * e * w) (ha' : s * f + g * u + l * v = 0)
    (hb' : f + g * x + s * l * y = 0) (hc' : f + g * z + s * l * w = 0) :
    u = s * x ∧ v = s ^ 2 * y := by
  have hn : d * l - g * e ≠ 0 := by
    intro eq
    have : l * (c + d * z + s * e * w) = 0 := by
      linear_combination l * hb - e * hb' + e * hc' + (z - x) * eq
    exact (mul_pos hl hc).ne' this
  constructor
  · apply sub_eq_zero.mp
    apply (mul_eq_zero.mp (show (d * l - g * e) * (u - s * x) = 0 from ?_)).resolve_left hn
    linear_combination l * ha - e * ha' - s * l * hb + s * e * hb'
  · apply sub_eq_zero.mp
    apply (mul_eq_zero.mp (show (d * l - g * e) * (v - s ^ 2 * y) = 0 from ?_)).resolve_left hn
    linear_combination d * ha' - g * ha - s * d * hb' + s * g * hb

private lemma match_copies (h : PreservesRows (core n) v pairs q) (fix : ∀ j, Fixed q j)
    {s : ℝ} (hs : s = 1 ∨ s = 2) (i j : Fin (n + 3)) (he : (2 : ℝ) ^ i.val = s * 2 ^ j.val) :
    ∀ k, ratio v (false, i) k = s ^ k.val * ratio v (true, j) k := by
  obtain ⟨k, hne, hk⟩ := neighbour j
  obtain ⟨c, d, e, _, ha, hb⟩ := transfer_probe h fix hs he (Or.inl rfl)
  obtain ⟨f, g, l, hl, ha', hb'⟩ := transfer_probe h fix hs he (Or.inr hk)
  have hs' : 0 < s := by rcases hs with rfl | rfl <;> norm_num
  have hc := (hb k).2 (mul_pos hs' (mul_self_pos.mpr (sub_ne_zero.mpr hne)))
  have H := two_lines hl ha ((hb j).1 (by simp)) hc ha' ((hb' j).1 (by simp))
    ((hb' k).1 (by simp))
  intro r
  fin_cases r
  · simp [ratio, (copy_pos h (false, i) 0).ne', (copy_pos h (true, j) 0).ne']
  · simpa using H.1
  · exact H.2

private lemma geometric (h : PreservesRows (core n) v pairs q) (fix : ∀ j, Fixed q j)
    (x : Index n) (k : Fin 3) :
    ratio v x k = ((2 : ℝ) ^ x.2.val) ^ k.val * ratio v (true, 0) k := by
  have same (i : Fin (n + 3)) : ratio v (false, i) k = ratio v (true, i) k := by
    simpa using match_copies h fix (s := 1) (Or.inl rfl) i i (by simp) k
  have aux (m : ℕ) (hm : m < n + 3) : ratio v (true, ⟨m, hm⟩) k =
      ((2 : ℝ) ^ m) ^ k.val * ratio v (true, 0) k := by
    induction m with
    | zero => simp
    | succ m ih =>
      have hm' : m < n + 3 := by omega
      rw [← same, match_copies h fix (s := 2) (Or.inr rfl) _ ⟨m, hm'⟩
        (by simp [pow_succ']), ih hm', pow_succ', mul_pow, mul_assoc]
  obtain ⟨b, i⟩ := x
  cases b
  · exact (same i).trans (aux i.val i.isLt)
  · exact aux i.val i.isLt

-- Every block still has one free unit of measure. Use the zeroth sample to set it.
private lemma final_scale (h : PreservesRows (core n) v pairs q) (fix : ∀ j, Fixed q j) :
    ∃ D : Vec →ₗ[ℝ] Vec, (∀ x, ∃ t : ℝ, 0 < t ∧ D (v x) = t • core n x) ∧
      ∀ j, ∃ t : ℝ, 0 < t ∧ ∀ b, D (q j b) = t • pairs j b := by
  let w := fun k => (ratio v (true, 0) k)⁻¹
  have hw (k) : 0 < w k := inv_pos.mpr (div_pos (copy_pos h _ k) (copy_pos h _ 0))
  let D : Vec →ₗ[ℝ] Vec := LinearMap.mulLeft ℝ (fun i : Coord => w i.1)
  refine ⟨D, fun x => ?_, fun j => ?_⟩
  · refine ⟨coeff (v x) x.1 0, copy_pos h x 0, ?_⟩
    funext ⟨k, i⟩
    change w k * v x (k, i) = coeff (v x) x.1 0 * core n x (k, i)
    by_cases hi : i = slot x.1 k
    · subst i
      change w k * coeff (v x) x.1 k = _ * coeff (core n x) x.1 k
      rw [core_coeff]
      have he : coeff (v x) x.1 k = _ := (div_eq_iff (copy_pos h x 0).ne').mp (geometric h fix x k)
      rw [he]
      have hp : 0 < ratio v (true, 0) k := div_pos (copy_pos h _ _) (copy_pos h _ _)
      unfold w
      field_simp
    have hz : core n x (k, i) = 0 := by simp [core, hi]
    rw [(h.1 _ _).1 hz, hz, mul_zero, mul_zero]
  · obtain ⟨k, j⟩ := j
    obtain ⟨t, ht, eq⟩ := fix (k, j)
    have hu (i) : D (unit k i) = w k • unit k i := by
      funext l
      change w l.1 * unit k i l = w k * unit k i l
      by_cases hl : l = (k, i) <;> simp [hl, unit]
    refine ⟨t * w k, mul_pos ht (hw k), fun b => ?_⟩
    rw [eq, map_smul, mul_smul]
    congr 1
    cases b <;> fin_cases j <;> simp [pairs, hu, smul_add]

private lemma rigid_core (n : ℕ) (v : Index n → Vec) (q : Pairs)
    (h : PreservesRows (core n) v pairs q) :
    ∃ D : Vec →ₗ[ℝ] Vec, (∀ x, ∃ t : ℝ, 0 < t ∧ D (v x) = t • core n x) ∧
      ∀ j, ∃ t : ℝ, 0 < t ∧ ∀ b, D (q j b) = t • pairs j b := by
  obtain ⟨d, hd, _, hq⟩ := h.2.2 1 fun x => dot_nn (fun _ => zero_le_one) (core_nn n x)
  have hd' (i) : 0 < d i := (hd i).2 one_pos
  have hs := rescale h d hd'
  have he (z : Vec) : (1 : Vec) ⬝ᵥ (d * z) = d ⬝ᵥ z := by simp [dotProduct]
  have fixed := fix_pairs hs (core_nn n) fun j hj => by rw [he, he]; exact hq j hj
  obtain ⟨D, hD, hD'⟩ := final_scale hs fixed
  exact ⟨D.comp (LinearMap.mulLeft ℝ d), hD, hD'⟩

/-- For every natural number `n` there is a projectively unique 29-polytope with
`2 * (n + 3) + 42` vertices. Derived here using two copies of a sampled parabola and
21 pairs of lifted points. -/
public theorem exists_projectivelyUnique_dim29 (n : ℕ) :
    ∃ V : Finset (EuclideanSpace ℝ (Fin 29)), IsPolytopeVertexSet V ∧
      IsProjectivelyUnique V ∧ V.card = 2 * (n + 3) + 42 := by
  have axes (i : Coord) : ∃ j, pairs j true = Pi.single i 1 ∧ pairs j false = 0 := by
    obtain ⟨k, i⟩ := i
    fin_cases i
    · exact ⟨(k, 0), rfl, rfl⟩
    · exact ⟨(k, 1), rfl, rfl⟩
    · exact ⟨(k, 2), rfl, rfl⟩
  simpa [Index, PairIdx] using exists_projectivelyUnique_of_pairs (d := 29) (core n) pairs
    (by simp [Coord, PairIdx]) axes (core_nn n) pairs_nn ⟨_, off_block 0⟩ expose_core
    (realize_order n) (rigid_core n)

end MathlibExt.Geometry.Polytope.ProjectiveRigidity

namespace MathlibExt.Geometry.ProjectivelyUniquePolytopesOWR11136Problem019Wanted

open MathlibExt.Geometry.Polytope.ProjectiveRigidity

-- The historical attribution below belongs to the problem statement. The proof here
-- uses the family in dimension 29, not the cited family in dimensions at least 69.
/--
Resolved false: Adiprasito and Ziegler constructed, for each `d ≥ 69`, an infinite family of
combinatorially distinct projectively unique `d`-polytopes, answering Problem P-S of Perles and
Shephard negatively; so for `d = 69` there are infinitely many combinatorial types. Source: G. M.
Ziegler (joint work with K. Adiprasito), Polytopes with low-dimensional realization spaces, in
Discrete Geometry, Oberwolfach Reports 8 (2011), Report 44/2011, pp. 2522-2525, Question 1, DOI
10.4171/OWR/2011/44; resolution: K. Adiprasito and G. M. Ziegler, Many projectively unique
polytopes, Invent. Math. 199 (2015), 581-652, arXiv:1212.5812, Theorem II: for each d ≥ 69 there is
an infinite family of distinct d-dimensional polytopes PCCTP_d[n], n ≥ 1, with 12(n + 1) + 60 + d
vertices, all projectively unique (answering Problem P-S: is the number of combinatorial types of
projectively unique d-polytopes finite for each fixed d ≥ 2?), https://arxiv.org/abs/1212.5812.
-/
public theorem finitelyManyProjectivelyUniqueTypes_refuted :
    ¬ finitelyManyProjectivelyUniqueTypes := by
  intro h
  obtain ⟨L, hL⟩ := h 29
  obtain ⟨V, hV, hU, hc⟩ := exists_projectivelyUnique_dim29 (L.sup Finset.card)
  obtain ⟨W, hw, f, hf⟩ := hL V hV hU
  have he : V.card = W.card := by simpa using hf.1.ncard_eq
  have hle : W.card ≤ L.sup Finset.card := Finset.le_sup (f := Finset.card) hw
  omega

end MathlibExt.Geometry.ProjectivelyUniquePolytopesOWR11136Problem019Wanted
