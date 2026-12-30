/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.KFlowAndCompression.AffineCounts
public import CSLibExt.Complexity.KFlowAndCompression.Selection
import Mathlib.Tactic

/-!
# Counting a dyadic projection of preimages

For each output, a padding word of `d` bits represents one unit of mass. It is eligible
when all but its first `k` bits vanish and some *one* branch passes the size test at `k`.
The number of eligible words measures the largest fiber, not the sum over branches.
-/

@[expose] public section

namespace Cslib.Complexity.AndCompression

open Finset MathlibExt.Complexity.AffineHash

variable {d t m : ℕ} {B R Y : Type} [Fintype R] [Fintype Y]

/-- Words with only the first `k` coordinates free. -/
def Padded (v : Word d) (k : ℕ) : Prop := ∀ i, k ≤ i.val → v i = false

open Classical in
/-- For a finite output type `Y`, a pair `(y, v)` of an output and a `d`-bit word belongs to
the projection exactly when there exist a branch `b` and a level `k` from 0 through `d` with
`test b y k = true` and all bits of `v` at indices at least `k` equal to false. -/
noncomputable def projection (test : B → Y → Fin (d + 1) → Bool) : Finset (Y × Word d) :=
  univ.filter fun p => ∃ b k, Padded p.2 k.val ∧ test b p.1 k

open Classical in
private theorem card_padded (k : Fin (d + 1)) :
    #{v : Word d | Padded v k.val} = 2 ^ k.val := by
  let A (i : Fin d) : Finset Bool := if i.val < k.val then univ else {false}
  have he : univ.filter (fun v : Word d => Padded v k.val) = Fintype.piFinset A := by
    apply Finset.ext
    intro v
    rw [mem_filter, and_iff_right (mem_univ v), Fintype.mem_piFinset, Padded]
    apply forall_congr'
    intro i
    by_cases hi : i.val < k.val
    · simp [A, hi, not_le.mpr hi]
    · simp [A, hi, not_lt.mp hi]
  have hc (i : Fin d) : (A i).card = if i.val < k.val then 2 else 1 := by
    unfold A
    split <;> simp
  have hf : #{i : Fin d | i.val < k.val} = k.val := by
    refine Eq.trans ?_ (Fin.card_Iio k)
    refine card_bij (fun i _ => i.castSucc) ?_ ?_ ?_
    · intro i hi
      exact mem_Iio.mpr (show i.castSucc < k from (mem_filter.mp hi).2)
    · exact fun i _ j _ hij => Fin.castSucc_injective _ hij
    · intro j hj
      have hj' : j.val < k.val := (show j < k from mem_Iio.mp hj)
      exact ⟨⟨j.val, by omega⟩, mem_filter.mpr ⟨mem_univ _, hj'⟩, rfl⟩
  rw [he, Fintype.card_piFinset]
  simp [hc, prod_ite, hf]

open Classical in
/-- Let the input and output types `R` and `Y` be finite, with at most `2 ^ d` inputs. If
the fiber size tests are accurate for every branch, output and level from 0 through `d`,
then for each branch `b` and output `y`, the fiber of `F b` at `y` has size at most 16 times
the number of words `v` with `(y, v)` in the projection. -/
theorem projection_lower (F : B → R → Y) (hR : Fintype.card R ≤ 2 ^ d)
    (test : B → Y → Fin (d + 1) → Bool)
    (h : ∀ b y k, Accurate k.val (fiber (F b) y).card (test b y k)) (b : B) (y : Y) :
    (fiber (F b) y).card ≤ 16 * #{v : Word d | (y, v) ∈ projection test} := by
  let w := (fiber (F b) y).card
  by_cases hw : w = 0
  · exact le_trans (le_of_eq hw) (Nat.zero_le _)
  have hw' : w ≤ 2 ^ d := (card_le_univ _).trans hR
  have hp := Nat.pow_log_le_self 2 hw
  have hd : Nat.log 2 w ≤ d := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp (hp.trans hw')
  let k : Fin (d + 1) := ⟨Nat.log 2 w - 3, by omega⟩
  have hk : k.val = Nat.log 2 w - 3 := rfl
  have ha : test b y k = true := by
    apply (h b y k).1
    change 8 * 2 ^ k.val ≤ w ∨ k.val = 0 ∧ 0 < w
    by_cases h0 : k.val = 0
    · exact Or.inr ⟨h0, Nat.pos_of_ne_zero hw⟩
    · left
      rw [show Nat.log 2 w = 3 + k.val by omega, pow_add] at hp
      exact hp
  have hl : 2 ^ k.val ≤ #{v : Word d | (y, v) ∈ projection test} := by
    rw [← card_padded k]
    apply card_le_card
    exact fun v hv => mem_filter.mpr ⟨mem_univ _, mem_filter.mpr
      ⟨mem_univ _, b, k, (mem_filter.mp hv).2, ha⟩⟩
  calc
    w ≤ 2 ^ (Nat.log 2 w).succ := (Nat.lt_pow_succ_log_self (by decide) _).le
    _ ≤ 2 ^ (4 + k.val) := Nat.pow_le_pow_right (by decide) (by omega)
    _ = 16 * 2 ^ k.val := by rw [pow_add]; norm_num
    _ ≤ _ := Nat.mul_le_mul_left _ hl

open Classical in
/-- For finite input and output types `R` and `Y`, suppose the fiber size tests are accurate
for every branch, output and level from 0 through `d`. If each branch's fiber at `y` has size
at most `w`, at most `4 * w` words `v` satisfy `(y, v) ∈ projection test`. -/
theorem projection_upper (F : B → R → Y) (test : B → Y → Fin (d + 1) → Bool)
    (h : ∀ b y k, Accurate k.val (fiber (F b) y).card (test b y k)) (y : Y)
    (w : ℕ) (hw : ∀ b, (fiber (F b) y).card ≤ w) :
    #{v : Word d | (y, v) ∈ projection test} ≤ 4 * w := by
  let levels := univ.filter fun k : Fin (d + 1) => 2 ^ k.val ≤ 4 * w
  have good (v : Word d) (hv : (y, v) ∈ projection test) :
      ∃ k ∈ levels, Padded v k.val := by
    obtain ⟨b, k, hp, ha⟩ := (mem_filter.mp hv).2
    exact ⟨k, mem_filter.mpr ⟨mem_univ _, ((h b y k).2 ha).trans (Nat.mul_le_mul_left _ (hw b))⟩,
      hp⟩
  by_cases hn : levels.Nonempty
  · obtain ⟨k, hk, hmax⟩ := exists_max_image levels Fin.val hn
    refine le_trans ?_ ((mem_filter.mp hk).2 : 2 ^ k.val ≤ 4 * w)
    rw [← card_padded k]
    apply card_le_card
    intro v hv
    obtain ⟨j, hj, hp⟩ := good v (mem_filter.mp hv).2
    exact mem_filter.mpr ⟨mem_univ _, fun i hi => hp i ((hmax j hj).trans hi)⟩
  · have hem : univ.filter (fun v : Word d => (y, v) ∈ projection test) = ∅ := by
      apply filter_eq_empty_iff.mpr
      intro v _ hv
      obtain ⟨k, hk, _⟩ := good v hv
      exact hn ⟨k, hk⟩
    simp [hem]

open Classical in
private theorem card_projection (test : B → Y → Fin (d + 1) → Bool) :
    (projection test).card = ∑ y, #{v : Word d | (y, v) ∈ projection test} := by
  conv_lhs => rw [← show univ.filter (fun z => z ∈ projection test) = projection test by ext; simp]
  simp only [card_filter, Fintype.sum_prod_type]

/-- Let the branch, input and output types `B`, `R` and `Y` be finite, with at most `2 ^ d`
inputs. If distinct branches have disjoint images and the fiber size tests are accurate for
every branch, output and level from 0 through `d`, the number of branch-input pairs is at
most 16 times the cardinality of the projection. -/
theorem disjoint_lower [Fintype B] (F : B → R → Y) (hR : Fintype.card R ≤ 2 ^ d)
    (test : B → Y → Fin (d + 1) → Bool)
    (h : ∀ b y k, Accurate k.val (fiber (F b) y).card (test b y k))
    (hd : ∀ b b' r r', F b r = F b' r' → b = b') :
    Fintype.card B * Fintype.card R ≤ 16 * (projection test).card := by
  classical
  have mass (b : B) : Fintype.card R = ∑ y, (fiber (F b) y).card := by
    rw [← card_univ]
    exact card_eq_sum_card_fiberwise (f := F b) (fun _ _ => mem_univ _)
  rw [card_projection, mul_sum]
  calc
    _ = ∑ b, ∑ y, (fiber (F b) y).card := by simp [← mass]
    _ = ∑ y, ∑ b, (fiber (F b) y).card := sum_comm
    _ ≤ _ := by
      refine sum_le_sum fun y _ => ?_
      by_cases hy : ∃ b r, F b r = y
      · obtain ⟨b, r, rfl⟩ := hy
        rw [sum_eq_single_of_mem b (mem_univ _)]
        · exact projection_lower F hR test h b _
        · intro b' _ hne
          rw [card_eq_zero, fiber, filter_eq_empty_iff]
          exact fun r' _ he => hne (hd b' b r' r he)
      · push Not at hy
        simp [fiber, hy]

/-- Repeating the probe independently on 64 inputs with a common vector of forced bits. -/
def copies (f : Bool → Word t → Word m) (b : Word 64) (r : Fin 64 → Word t) :
    Fin 64 → Word m := fun i => f (b i) (r i)

/-- With accurate tests, 64 independent copies of a close pair give a projection of size
strictly less than `2 ^ (64 * t + 56) / 4`. -/
theorem close_upper (f : Bool → Word t → Word m) (hf : Close f)
    (test : Word 64 → (Fin 64 → Word m) → Fin (d + 1) → Bool)
    (h : ∀ b y k, Accurate k.val (fiber (copies f b) y).card (test b y k)) :
    4 * (projection test).card < 2 ^ (64 * t + 56) := by
  let w (y : Word m) := max (fiber (f false) y).card (fiber (f true) y).card
  have hb (y : Fin 64 → Word m) (b : Word 64) :
      (fiber (copies f b) y).card ≤ ∏ i, w (y i) := by
    have he : fiber (copies f b) y = Fintype.piFinset (fun i => fiber (f (b i)) (y i)) := by
      ext r
      simp [fiber, copies, funext_iff]
    rw [he, Fintype.card_piFinset]
    apply prod_le_prod
    intro i _
    cases b i
    · exact le_max_left _ _
    · exact le_max_right _ _
  have hu : (projection test).card ≤ 4 * (∑ y, w y) ^ 64 := by
    rw [card_projection, ← show (∏ _i : Fin 64, ∑ y, w y) = (∑ y, w y) ^ 64 by simp,
      Fintype.prod_sum, mul_sum]
    exact sum_le_sum fun y _ => projection_upper _ test h y _ (hb y)
  have hpow : (8 : ℕ) ^ 64 * (∑ y, w y) ^ 64 ≤ 9 ^ 64 * (2 ^ t) ^ 64 := by
    rw [← mul_pow, ← mul_pow]
    exact Nat.pow_le_pow_left hf _
  apply Nat.lt_of_mul_lt_mul_left (a := 8 ^ 64)
  calc
    _ ≤ 16 * (8 ^ 64 * (∑ y, w y) ^ 64) := by nlinarith [Nat.mul_le_mul_left (8 ^ 64) hu]
    _ ≤ 16 * (9 ^ 64 * (2 ^ t) ^ 64) := Nat.mul_le_mul_left _ hpow
    _ < _ := by
      rw [pow_add, Nat.mul_comm 64 t, pow_mul, ← mul_assoc, ← mul_assoc, mul_right_comm (8 ^ 64)]
      exact Nat.mul_lt_mul_of_pos_right (by norm_num) (by positivity)

end Cslib.Complexity.AndCompression
