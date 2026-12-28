/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.EarlinessTardinessRestrictiveCommonDueDateDefs
import CSLibExt.Computability.Complexity.Karp.PartitionComplete
import CSLibExt.Computability.Complexity.Karp.EqualCardinalityPartition
import CSLibExt.Computability.Complexity.Karp.PartitionSizes
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.PolynomialEncoding.BinaryArithmetic
import CSLibExt.Computability.Complexity.SatVerifierTM
import CSLibExt.Logics.Propositional.CookReckhowProperties
import MathlibExt.Computability.TuringMachine.Iteration
import MathlibExt.Data.List.SublistSum
import Mathlib.Algebra.Order.Rearrangement
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# SAT reduces to earliness–tardiness with a restrictive common due date

The reduction `satDec_polyManyOneRed_earlinessTardinessRestrictiveCommonDueDate` goes
through binary PARTITION. A tight cost bound forces the jobs into pairs of equally
weighted positions on opposite sides of a central unit job. Choosing the earlier
job in each pair encodes the partition. The paired durations are multiples of four, so
the unit job cannot cover a nonzero difference between the two sides of the partition.

See Hall, Kubiak, and Sethi (1991), pp. 847–856, and Hoogeveen and van de Velde (1991),
Theorem 3, for the underlying hardness result.
-/

namespace MetaMathlibExt.Complexity.NPComplete.EarlinessTardinessRestrictiveCommonDueDate

open Finset Function
open MetaMathlibExt.Complexity.NPComplete.Partition

private def weight (n j : ℕ) : ℕ := min (j + 1) (2 * n + 1 - j)

private def sign (n j : ℕ) : ℝ := if j < n then -1 else 1

private theorem weight_diff (n j : ℕ) (hj : j < 2 * n + 1) :
    (weight n j : ℝ) - weight n (j + 1) = sign n j := by
  unfold weight sign
  split_ifs with h
  · rw [min_eq_left (by omega), min_eq_left (by omega)]
    push_cast
    ring
  · rw [min_eq_right (by omega), min_eq_right (by omega)]
    have he : 2 * n + 1 - j = (2 * n + 1 - (j + 1)) + 1 := by omega
    rw [he]
    push_cast
    ring

-- Summation by parts for the signs of the first n and last n + 1 completions.
private theorem signed_cost (n : ℕ) (X : ℕ → ℝ) (hX : X 0 = 0) (d : ℝ) :
    (∑ j ∈ range (2 * n + 1), (weight n j : ℝ) * (X (j + 1) - X j)) =
      (∑ j ∈ range (2 * n + 1), sign n j * (X (j + 1) - d)) + d := by
  let v (j : ℕ) := (weight n j : ℝ) * (X j - d)
  have ht : (∑ j ∈ range (2 * n + 1), (v (j + 1) - v j)) = d := by
    have hw : weight n (2 * n + 1) = 0 := by simp [weight]
    have h0 : weight n 0 = 1 := by unfold weight; omega
    rw [sum_range_sub]
    simp [v, hw, h0, hX]
  calc
    _ = ∑ j ∈ range (2 * n + 1), (sign n j * (X (j + 1) - d) + (v (j + 1) - v j)) := by
      apply sum_congr rfl
      intro j hj
      rw [← weight_diff n j (mem_range.mp hj)]
      dsimp [v]
      ring
    _ = _ := by rw [sum_add_distrib, ht]

private theorem sign_mul_le_abs (n j : ℕ) (x : ℝ) : sign n j * x ≤ |x| := by
  unfold sign
  split <;> simp [neg_le_abs, le_abs_self]

private theorem sign_mul_eq_abs (n j : ℕ) (x : ℝ) :
    sign n j * x = |x| ↔ if j < n then x ≤ 0 else 0 ≤ x := by
  unfold sign
  split
  · rw [neg_one_mul]
    exact ⟨fun h => by linarith [le_abs_self x], fun h => (abs_of_nonpos h).symm⟩
  · rw [one_mul]
    exact ⟨fun h => by linarith [neg_le_abs x], fun h => (abs_of_nonneg h).symm⟩

local notation:max "Position " n:arg => Fin (2 * n + 1)

private def middle (n : ℕ) : Position n := ⟨n, by omega⟩

private def early {n : ℕ} (i : Fin n) : Position n := ⟨i, by omega⟩

private def late {n : ℕ} (i : Fin n) : Position n := ⟨2 * n - i, by omega⟩

private def positions (n : ℕ) : Option (Fin n × Bool) ≃ Position n where
  toFun
    | none => middle n
    | some (i, false) => early i
    | some (i, true) => late i
  invFun j :=
    if h : j.val < n then some (⟨j, h⟩, false)
    else if h' : n < j.val then some (⟨2 * n - j, by omega⟩, true)
    else none
  left_inv x := by
    rcases x with _ | ⟨i, b⟩
    · simp [middle]
    cases b
    · simp [early, i.isLt]
    · have h : n < 2 * n - i.val := by omega
      have he : (⟨2 * n - (2 * n - i.val), by omega⟩ : Fin n) = i :=
        Fin.ext (by dsimp; omega)
      simp [late, h, not_lt_of_ge h.le, he]
  right_inv j := by
    dsimp only
    split_ifs <;> apply Fin.ext <;> simp [early, late, middle] <;> omega

private theorem weight_early {n : ℕ} (i : Fin n) : weight n (early i) = i.val + 1 := by
  exact min_eq_left (by have := i.isLt; dsimp [early]; omega)

private theorem weight_late {n : ℕ} (i : Fin n) : weight n (late i) = i.val + 1 := by
  change min (2 * n - i.val + 1) (2 * n + 1 - (2 * n - i.val)) = i.val + 1
  have := i.isLt
  rw [min_eq_right (by omega)]
  omega

private theorem weight_middle (n : ℕ) : weight n (middle n) = n + 1 := by
  unfold weight middle
  dsimp
  omega

private def pairTime (b a : ℕ) (side : Bool) : ℕ := 4 * (b + if side then a else 0)

private def durations {n : ℕ} (b a : Fin n → ℕ) (j : Position n) : ℕ :=
  match (positions n).symm j with
  | none => 1
  | some (i, side) => pairTime (b i) (a i) side

private theorem durations_pos {n : ℕ} {b a : Fin n → ℕ} (hb : ∀ i, 0 < b i) (j : Position n) :
    0 < durations b a j := by
  unfold durations pairTime
  split
  · decide
  · rename_i i side _
    have := hb i
    omega

private theorem durations_middle {n : ℕ} (b a : Fin n → ℕ) :
    durations b a (middle n) = 1 := by
  change durations b a ((positions n) none) = 1
  simp [durations]

private theorem durations_early {n : ℕ} (b a : Fin n → ℕ) (i : Fin n) :
    durations b a (early i) = 4 * b i := by
  change durations b a ((positions n) (some (i, false))) = 4 * b i
  simp [durations, pairTime]

private theorem durations_late {n : ℕ} (b a : Fin n → ℕ) (i : Fin n) :
    durations b a (late i) = 4 * (b i + a i) := by
  change durations b a ((positions n) (some (i, true))) = 4 * (b i + a i)
  simp [durations, pairTime]

private theorem durations_order {n : ℕ} {b a : Fin n → ℕ} (hb : ∀ i, 0 < b i)
    (hsep : ∀ i j, i < j → b j + a j < b i) {i j : Position n}
    (h : weight n i < weight n j) : durations b a j < durations b a i := by
  obtain ⟨u, rfl⟩ := (positions n).surjective i
  obtain ⟨v, rfl⟩ := (positions n).surjective j
  rcases u with _ | ⟨i, c⟩
  · rcases v with _ | ⟨j, e⟩
    · exact (lt_irrefl _ h).elim
    cases e <;>
      simp only [positions, Equiv.coe_fn_mk, weight_middle, weight_early, weight_late] at h <;>
      have := j.isLt <;> omega
  rcases v with _ | ⟨j, e⟩
  · have hp := hb i
    cases c <;>
      simp only [positions, Equiv.coe_fn_mk, durations_middle, durations_early, durations_late] <;>
      omega
  cases c <;> cases e <;>
    simp only [positions, Equiv.coe_fn_mk, weight_early, weight_late] at h <;>
    have hs := hsep i j (by exact_mod_cast (show i.val < j.val by omega)) <;>
    simp only [positions, Equiv.coe_fn_mk, durations_early, durations_late] <;> omega

private theorem rank_of_antivary {ι : Type*} [Finite ι] (w : ι → ℕ) (p : ι → ℝ)
    (sep : ∀ i j, w i < w j → p j < p i) (σ : Equiv.Perm ι)
    (h : Antivary (p ∘ σ) w) : ∀ i, w (σ i) = w i := by
  classical
  let instFintypeRank : Fintype ι := Fintype.ofFinite ι
  have leRank (i : ι) : w (σ i) ≤ w i := by
    by_contra! hi
    let A := univ.filter fun j => w j < w (σ i)
    have hs : A ⊆ A.map σ.toEmbedding := by
      intro j hj
      have hj' : w j < w (σ i) := (mem_filter.mp hj).2
      refine mem_map.mpr ⟨σ.symm j, mem_filter.mpr ⟨mem_univ _, ?_⟩, σ.apply_symm_apply j⟩
      by_contra! hw
      have hlt : w i < w (σ.symm j) := hi.trans_le hw
      have hv := h hlt
      change p (σ (σ.symm j)) ≤ p (σ i) at hv
      rw [σ.apply_symm_apply] at hv
      exact (not_lt_of_ge hv) (sep j (σ i) hj')
    have he := eq_of_subset_of_card_le hs (by simp)
    have hm : σ i ∈ A.map σ.toEmbedding :=
      mem_map.mpr ⟨i, mem_filter.mpr ⟨mem_univ _, hi⟩, rfl⟩
    rw [← he] at hm
    exact (lt_irrefl _ (mem_filter.mp hm).2)
  have he : (∑ i, w (σ i)) = ∑ i, w i := Equiv.sum_comp σ w
  exact fun i => (sum_eq_sum_iff_of_le fun j _ => leRank j).mp he i (mem_univ i)

private def extend {n : ℕ} (p : Position n → ℕ) (j : ℕ) : ℝ :=
  if h : j < 2 * n + 1 then p ⟨j, h⟩ else 0

private def completionPrefix (p : ℕ → ℝ) (j : ℕ) : ℝ := ∑ k ∈ range j, p k

private theorem sum_extend {n : ℕ} (p : Position n → ℕ) :
    (∑ i : Position n, (weight n i : ℝ) * (p i : ℝ)) =
      ∑ j ∈ range (2 * n + 1), (weight n j : ℝ) * extend p j := by
  rw [← Fin.sum_univ_eq_sum_range]
  exact sum_congr rfl fun j _ => by simp [extend, j.isLt]

private theorem tight_schedule {n : ℕ} (p : Position n → ℕ) (d : ℝ) (hd : 0 ≤ d)
    (hp : ∀ i, 0 < p i) (sep : ∀ i j : Position n, weight n i < weight n j → p j < p i)
    (C : Position n → ℝ) (hC : IsSchedule p C)
    (hc : (∑ i, |C i - d|) + d ≤ ∑ i : Position n, (weight n i : ℝ) * (p i : ℝ)) :
    ∃ σ : Equiv.Perm (Position n), (∀ j, weight n (σ j) = weight n j) ∧
      completionPrefix (extend (p ∘ σ)) n ≤ d ∧ d ≤ completionPrefix (extend (p ∘ σ)) (n + 1) := by
  let σ := Tuple.sort C
  let X : ℕ → ℝ := fun j => match j with
    | 0 => 0
    | k + 1 => if h : k < 2 * n + 1 then C (σ ⟨k, h⟩) else 0
  have hx (i : Position n) : X (i.val + 1) = C (σ i) := dite_eq_left i.isLt
  have hg (j : ℕ) (hj : j ∈ range (2 * n + 1)) :
      extend (p ∘ σ) j ≤ X (j + 1) - X j := by
    have hj' := mem_range.mp hj
    rw [show X (j + 1) = C (σ ⟨j, hj'⟩) from hx ⟨j, hj'⟩]
    simp only [extend, dite_eq_left hj', comp_apply]
    cases j with
    | zero => simpa [X] using hC.1 (σ ⟨0, hj'⟩)
    | succ k =>
      let a : Position n := ⟨k, by omega⟩
      let b : Position n := ⟨k + 1, hj'⟩
      change (p (σ b) : ℝ) ≤ C (σ b) - X (k + 1)
      rw [hx a]
      have hne : σ a ≠ σ b := fun e => by
        have := congrArg Fin.val (σ.injective e)
        simp [a, b] at this
      have hm := Tuple.monotone_sort C (show a ≤ b from Nat.le_succ k)
      change C (σ a) ≤ C (σ b) at hm
      have hpos : (0 : ℝ) < p (σ a) := by exact_mod_cast hp (σ a)
      rcases hC.2 (σ a) (σ b) hne with h | h <;> linarith
  have hw (j : ℕ) (hj : j ∈ range (2 * n + 1)) : 0 < (weight n j : ℝ) := by
    have := mem_range.mp hj
    exact_mod_cast (show 0 < weight n j by unfold weight; omega)
  let P (i : Position n) := (p i : ℝ)
  let W (i : Position n) := (weight n i : ℝ)
  have ha : Antivary W P := by
    intro i j hij
    change (weight n j : ℝ) ≤ weight n i
    contrapose! hij
    change (p j : ℝ) ≤ (p i : ℝ)
    exact_mod_cast (sep i j (by exact_mod_cast hij)).le
  have hcost : (∑ j ∈ range (2 * n + 1), |X (j + 1) - d|) = ∑ i, |C i - d| := by
    rw [← Fin.sum_univ_eq_sum_range]
    simpa only [hx] using Equiv.sum_comp σ (fun i => |C i - d|)
  have hgap := sum_le_sum fun j hj => mul_le_mul_of_nonneg_left (hg j hj) (hw j hj).le
  have hsign := sum_le_sum (s := range (2 * n + 1))
    fun j _ => sign_mul_le_abs n j (X (j + 1) - d)
  have hr := ha.sum_mul_le_sum_mul_comp_perm (σ := σ)
  change (∑ i : Position n, (weight n i : ℝ) * (p i : ℝ)) ≤
    ∑ i : Position n, (weight n i : ℝ) * ((p ∘ σ) i : ℝ) at hr
  have hsigned := signed_cost n X rfl d
  have hgapFin : (∑ i : Position n, (weight n i : ℝ) * ((p ∘ σ) i : ℝ)) ≤
      ∑ j ∈ range (2 * n + 1), (weight n j : ℝ) * (X (j + 1) - X j) := by
    rw [sum_extend]
    exact hgap
  have hcostLe : (∑ j ∈ range (2 * n + 1), |X (j + 1) - d|) + d ≤
      ∑ i : Position n, (weight n i : ℝ) * (p i : ℝ) := by rwa [hcost]
  have hcap := (le_of_eq hsigned).trans ((add_le_add hsign (le_refl d)).trans hcostLe)
  have htight := le_antisymm hr (hgapFin.trans hcap)
  have hav : Antivary (P ∘ σ) (fun i : Position n => weight n i) := by
    intro i j hij
    by_contra! hbad
    have hW : W i < W j := by
      change (weight n i : ℝ) < (weight n j : ℝ)
      exact_mod_cast hij
    have hn : i ≠ j := ne_of_lt hW ∘ congrArg W
    let τ := Equiv.swap i j
    have hl := ha.sum_mul_le_sum_mul_comp_perm (σ := τ.trans σ)
    change (∑ k, W k * P k) ≤ ∑ k, W k * P (σ (τ k)) at hl
    change (∑ k, W k * P k) = ∑ k, W k * P (σ k) at htight
    let diff (k : Position n) := W k * P (σ (τ k)) - W k * P (σ k)
    have hs : (∑ k, diff k) = W i * (P (σ j) - P (σ i)) +
        W j * (P (σ i) - P (σ j)) := by
      have hsub : (∑ k ∈ ({i, j} : Finset (Position n)), diff k) = ∑ k, diff k := by
        apply sum_subset (subset_univ _)
        intro k _ hk
        have hi : k ≠ i := fun e => hk (by simp [e])
        have hj : k ≠ j := fun e => hk (by simp [e])
        simp [diff, τ, Equiv.swap_apply_of_ne_of_ne hi hj]
      rw [← hsub, sum_insert (by simpa using hn), sum_singleton]
      simp only [diff, τ, Equiv.swap_apply_left, Equiv.swap_apply_right]
      ring
    dsimp [diff] at hs
    rw [sum_sub_distrib] at hs
    have hP : P (σ i) < P (σ j) := hbad
    have hmul := mul_pos (sub_pos.mpr hW) (sub_pos.mpr hP)
    nlinarith only [hmul, hs, htight, hl]
  have hge : ∀ j ∈ range (2 * n + 1), X (j + 1) - X j = extend (p ∘ σ) j := by
    have e : (∑ j ∈ range (2 * n + 1), (weight n j : ℝ) * extend (p ∘ σ) j) =
        ∑ j ∈ range (2 * n + 1), (weight n j : ℝ) * (X (j + 1) - X j) := by
      rw [← sum_extend]
      exact le_antisymm hgapFin (hcap.trans hr)
    intro j hj
    have hje := (sum_eq_sum_iff_of_le (fun k hk =>
      mul_le_mul_of_nonneg_left (hg k hk) (hw k hk).le)).mp e j hj
    exact (mul_left_cancel₀ (hw j hj).ne' hje).symm
  have he (j : ℕ) (hj : j ≤ 2 * n + 1) : X j = completionPrefix (extend (p ∘ σ)) j := by
    induction j with
    | zero => simp [completionPrefix, X]
    | succ j ih =>
      have h := hge j (mem_range.mpr (by omega))
      rw [ih (by omega : j ≤ 2 * n + 1)] at h
      rw [completionPrefix] at h
      rw [completionPrefix, sum_range_succ]
      exact (sub_eq_iff_eq_add.mp h).trans (add_comm _ _)
  have hse : ∀ j ∈ range (2 * n + 1), if j < n then X (j + 1) - d ≤ 0
      else 0 ≤ X (j + 1) - d := by
    have e : (∑ j ∈ range (2 * n + 1), sign n j * (X (j + 1) - d)) =
        ∑ j ∈ range (2 * n + 1), |X (j + 1) - d| := by
      have h := hcostLe.trans (hr.trans hgapFin)
      rw [hsigned] at h
      exact le_antisymm hsign (le_of_add_le_add_right h)
    intro j hj
    exact (sign_mul_eq_abs _ _ _).mp ((sum_eq_sum_iff_of_le
      (fun k _ => sign_mul_le_abs n k _)).mp e j hj)
  have hsep (i j : Position n) (h : weight n i < weight n j) : P j < P i := by
    change (p j : ℝ) < (p i : ℝ)
    exact_mod_cast sep i j h
  refine ⟨σ, rank_of_antivary _ P hsep σ hav, ?_, ?_⟩
  · by_cases hn : n = 0
    · simpa [hn, completionPrefix] using hd
    · have hlt : n - 1 < n := by omega
      have hh := hse (n - 1) (mem_range.mpr (by omega))
      rw [ite_eq_left hlt, Nat.sub_add_cancel (by omega : 1 ≤ n), he n (by omega)] at hh
      exact sub_nonpos.mp hh
  · have hh := hse n (mem_range.mpr (by omega))
    rw [ite_eq_right (lt_irrefl _), he (n + 1) (by omega)] at hh
    exact sub_nonneg.mp hh


private def due {n : ℕ} (b a : Fin n → ℕ) : ℕ := ∑ i, (4 * b i + 2 * a i)

private def threshold {n : ℕ} (b a : Fin n → ℕ) : ℕ :=
  n + 1 + ∑ i, (2 * i.val + 1) * (4 * b i + 2 * a i)

private theorem duration_sum {n : ℕ} (b a : Fin n → ℕ) :
    (∑ j, durations b a j) = 2 * due b a + 1 := by
  rw [← (positions n).sum_comp, Fintype.sum_option, Fintype.sum_prod_type, due, mul_sum]
  simp only [positions, Equiv.coe_fn_mk, durations_middle, Fintype.sum_bool,
    durations_early, durations_late]
  rw [add_comm]
  congr 1
  exact sum_congr rfl fun i _ => by ring

private theorem weighted_duration_sum {n : ℕ} (b a : Fin n → ℕ) :
    (∑ j : Position n, (weight n j : ℝ) * (durations b a j : ℝ)) =
      (threshold b a : ℝ) + due b a := by
  rw [← (positions n).sum_comp, Fintype.sum_option, Fintype.sum_prod_type]
  simp only [positions, Equiv.coe_fn_mk, durations_middle, weight_middle, Fintype.sum_bool,
    durations_early, durations_late, weight_early, weight_late]
  unfold threshold due
  push_cast
  rw [add_assoc, ← sum_add_distrib]
  congr 1
  · ring
  · exact sum_congr rfl fun i _ => by ring

private theorem rank_cases {n : ℕ} {i : Fin n} {j : Position n}
    (h : weight n j = i.val + 1) : j = early i ∨ j = late i := by
  obtain ⟨u, rfl⟩ := (positions n).surjective j
  rcases u with _ | ⟨k, c⟩
  · change weight n (middle n) = _ at h
    rw [weight_middle] at h
    omega
  cases c
  · left
    change early k = _
    change weight n (early k) = _ at h
    rw [weight_early] at h
    congr
    exact Fin.ext (by omega)
  · right
    change late k = _
    change weight n (late k) = _ at h
    rw [weight_late] at h
    congr
    exact Fin.ext (by omega)

private theorem middle_of_rank {n : ℕ} {j : Position n} (h : weight n j = n + 1) :
    j = middle n := by
  obtain ⟨u, rfl⟩ := (positions n).surjective j
  rcases u with _ | ⟨k, c⟩
  · rfl
  cases c <;>
    simp only [positions, Equiv.coe_fn_mk, weight_early, weight_late] at h <;>
    omega

private def selected {n : ℕ} (a : Fin n → ℕ) (s : Fin n → Bool) : ℕ :=
  ∑ i, if s i then a i else 0

private theorem prefix_selected {n : ℕ} (b a : Fin n → ℕ) (s : Fin n → Bool)
    (σ : Equiv.Perm (Position n))
    (hs : ∀ i, σ (early i) = if s i then late i else early i) :
    completionPrefix (extend (durations b a ∘ σ)) n = 4 * ((∑ i, b i) + selected a s) := by
  rw [completionPrefix, ← Fin.sum_univ_eq_sum_range]
  have h (i : Fin n) : extend (durations b a ∘ σ) i =
      (4 : ℝ) * ((b i : ℝ) + if s i then (a i : ℝ) else 0) := by
    have hi : i.val < 2 * n + 1 := by omega
    simp only [extend, dite_eq_left hi, comp_apply]
    change (durations b a (σ (early i)) : ℝ) = _
    rw [hs]
    cases s i <;> simp [durations_early, durations_late]
  simp_rw [h]
  unfold selected
  rw [← mul_sum, sum_add_distrib]
  push_cast
  rfl

private theorem prefix_middle {n : ℕ} (b a : Fin n → ℕ) (σ : Equiv.Perm (Position n))
    (hm : σ (middle n) = middle n) :
    completionPrefix (extend (durations b a ∘ σ)) (n + 1) =
      completionPrefix (extend (durations b a ∘ σ)) n + 1 := by
  have hn : n < 2 * n + 1 := by omega
  rw [completionPrefix, sum_range_succ]
  congr 1
  simp only [extend, dite_eq_left hn, comp_apply]
  change (durations b a (σ (middle n)) : ℝ) = 1
  simp [hm, durations_middle]

private def switch {n : ℕ} (s : Fin n → Bool) : Equiv.Perm (Option (Fin n × Bool)) where
  toFun := Option.map fun (i, c) => (i, if s i then !c else c)
  invFun := Option.map fun (i, c) => (i, if s i then !c else c)
  left_inv x := by
    rcases x with _ | ⟨i, c⟩
    · rfl
    cases s i <;> simp_all
  right_inv x := by
    rcases x with _ | ⟨i, c⟩
    · rfl
    cases s i <;> simp_all

private def scheduleOrder {n : ℕ} (s : Fin n → Bool) : Equiv.Perm (Position n) :=
  (positions n).symm.trans ((switch s).trans (positions n))

private theorem scheduleOrder_early {n : ℕ} (s : Fin n → Bool) (i : Fin n) :
    scheduleOrder s (early i) = if s i then late i else early i := by
  change scheduleOrder s ((positions n) (some (i, false))) = _
  simp only [scheduleOrder, Equiv.trans_apply, Equiv.symm_apply_apply]
  cases hi : s i <;> simp [switch, positions, hi]

private theorem scheduleOrder_late {n : ℕ} (s : Fin n → Bool) (i : Fin n) :
    scheduleOrder s (late i) = if s i then early i else late i := by
  change scheduleOrder s ((positions n) (some (i, true))) = _
  simp only [scheduleOrder, Equiv.trans_apply, Equiv.symm_apply_apply]
  cases hi : s i <;> simp [switch, positions, hi]

private theorem scheduleOrder_middle {n : ℕ} (s : Fin n → Bool) :
    scheduleOrder s (middle n) = middle n := by
  change scheduleOrder s ((positions n) none) = _
  simp only [scheduleOrder, Equiv.trans_apply, Equiv.symm_apply_apply]
  rfl

private theorem scheduleOrder_weight {n : ℕ} (s : Fin n → Bool) (j : Position n) :
    weight n (scheduleOrder s j) = weight n j := by
  obtain ⟨u, rfl⟩ := (positions n).surjective j
  rcases u with _ | ⟨i, c⟩
  · exact congrArg (fun k : Position n => weight n k) (scheduleOrder_middle s)
  cases c
  · change weight n (scheduleOrder s (early i)) = weight n (early i)
    rw [scheduleOrder_early]
    cases s i <;> simp [weight_early, weight_late]
  · change weight n (scheduleOrder s (late i)) = weight n (late i)
    rw [scheduleOrder_late]
    cases s i <;> simp [weight_early, weight_late]

private theorem no_idle_schedule {n : ℕ} (p : Position n → ℕ) (σ : Equiv.Perm (Position n)) :
    IsSchedule p (fun j => completionPrefix (extend (p ∘ σ)) ((σ.symm j).val + 1)) := by
  let P := completionPrefix (extend (p ∘ σ))
  have nonneg (i : ℕ) : 0 ≤ extend (p ∘ σ) i := by unfold extend; split <;> positivity
  have mono : Monotone P := fun i j h =>
    sum_le_sum_of_subset_of_nonneg (range_mono h) fun k _ _ => nonneg k
  have completion (j : Position n) : P ((σ.symm j).val + 1) = P (σ.symm j).val + p j := by
    simp only [P, completionPrefix, sum_range_succ]
    congr 1
    simp [extend, (σ.symm j).isLt]
  refine ⟨fun j => ?_, fun a b hab => ?_⟩
  · change (p j : ℝ) ≤ P ((σ.symm j).val + 1)
    rw [completion]
    exact le_add_of_nonneg_left (sum_nonneg fun i _ => nonneg i)
  · have hne : σ.symm a ≠ σ.symm b := fun h => hab (σ.symm.injective h)
    rcases lt_or_gt_of_ne hne with h | h
    · left
      change P ((σ.symm a).val + 1) ≤ P ((σ.symm b).val + 1) - p b
      rw [completion b, add_sub_cancel_right]
      exact mono (show (σ.symm a).val + 1 ≤ (σ.symm b).val from h)
    · right
      change P ((σ.symm b).val + 1) ≤ P ((σ.symm a).val + 1) - p a
      rw [completion a, add_sub_cancel_right]
      exact mono (show (σ.symm b).val + 1 ≤ (σ.symm a).val from h)

private def instanceOf {n : ℕ} (b a : Fin n → ℕ) :
    EarlinessTardinessRestrictiveCommonDueDateInstance :=
  (List.ofFn (durations b a), due b a, threshold b a)

private def jobEquiv {n : ℕ} (b a : Fin n → ℕ) : Job (instanceOf b a) ≃ Position n :=
  finCongr (by simp [instanceOf])

private theorem job_time {n : ℕ} (b a : Fin n → ℕ) (j : Job (instanceOf b a)) :
    processingTime (instanceOf b a) j = durations b a (jobEquiv b a j) := by
  change (List.ofFn (durations b a))[j.val] = _
  rw [List.getElem_ofFn]
  rfl

private theorem instanceOf_wellFormed {n : ℕ} {b a : Fin n → ℕ} (hb : ∀ i, 0 < b i) :
    WellFormed (instanceOf b a) := by
  constructor
  · intro t ht
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp ht
    exact durations_pos hb j
  · change due b a < (List.ofFn (durations b a)).sum
    rw [List.sum_ofFn, duration_sum]
    omega

private theorem instanceOf_feasible {n : ℕ} (b a : Fin n → ℕ) (hb : ∀ i, 0 < b i)
    (hsep : ∀ i j, i < j → b j + a j < b i) :
    EarlinessTardinessRestrictiveCommonDueDateFeasible (instanceOf b a) ↔
      ∃ s : Fin n → Bool, 2 * selected a s = ∑ i, a i := by
  let p := durations b a
  let d := due b a
  let y := threshold b a
  let e := jobEquiv b a
  constructor
  · rintro ⟨C, hC, hc⟩
    let V := C ∘ e.symm
    have hV : IsSchedule p V := by
      refine ⟨fun j => ?_, fun i j hij => ?_⟩
      · simpa [V, job_time, p, e] using hC.1 (e.symm j)
      · simpa [V, job_time, p, e] using hC.2 (e.symm i) (e.symm j) (e.symm.injective.ne hij)
    have hcost : (∑ j, |V j - (d : ℝ)|) ≤ (y : ℝ) := by
      rw [show (∑ j, |V j - (d : ℝ)|) = ∑ j, |C j - (d : ℝ)| from
        e.symm.sum_comp (fun j => |C j - (d : ℝ)|)]
      exact hc
    have hc' := add_le_add hcost (le_refl (d : ℝ))
    rw [← weighted_duration_sum b a] at hc'
    obtain ⟨σ, hw, hleft, hright⟩ := tight_schedule p d (by positivity)
      (durations_pos hb) (fun i j h => durations_order hb hsep h) V hV hc'
    classical
    let s (i : Fin n) := decide (σ (early i) = late i)
    have hs (i : Fin n) : σ (early i) = if s i then late i else early i := by
      have h := hw (early i)
      rw [weight_early] at h
      rcases rank_cases h with h | h
      · have hn : early i ≠ late i := by
          intro he
          have := congrArg Fin.val he
          dsimp [early, late] at this
          omega
        simp [s, h, hn]
      · simp [s, h]
    have hm := hw (middle n)
    rw [weight_middle] at hm
    rw [prefix_middle b a σ (middle_of_rank hm)] at hright
    rw [prefix_selected b a s σ hs] at hleft hright
    have hsum : d = 4 * (∑ i, b i) + 2 * ∑ i, a i := by
      simp [d, due, sum_add_distrib, mul_sum]
    have ht : 4 * ((∑ i, b i) + selected a s) ≤ d := by exact_mod_cast hleft
    have ht' : d ≤ 4 * ((∑ i, b i) + selected a s) + 1 := by exact_mod_cast hright
    exact ⟨s, by omega⟩
  · rintro ⟨s, hs⟩
    let σ := scheduleOrder s
    let X := completionPrefix (extend (p ∘ σ))
    have he : X n = (d : ℝ) := by
      change completionPrefix (extend (durations b a ∘ σ)) n = (d : ℝ)
      rw [prefix_selected b a s σ (scheduleOrder_early s)]
      unfold d due
      push_cast
      have hsr : (2 : ℝ) * selected a s = ∑ i, (a i : ℝ) := by exact_mod_cast hs
      simp only [sum_add_distrib, ← mul_sum]
      linarith only [hsr]
    let V (j : Position n) := X ((σ.symm j).val + 1)
    refine ⟨V ∘ e, ⟨fun j => ?_, fun i j hij => ?_⟩, ?_⟩
    · simpa [V, X, e, job_time] using (no_idle_schedule p σ).1 (e j)
    · simpa [V, X, e, job_time] using
        (no_idle_schedule p σ).2 (e i) (e j) (e.injective.ne hij)
    have mono : Monotone X := fun i j h => sum_le_sum_of_subset_of_nonneg (range_mono h)
      fun k _ _ => by unfold extend; split <;> positivity
    have heq (j : ℕ) (hj : j ∈ range (2 * n + 1)) :
        sign n j * (X (j + 1) - d) = |X (j + 1) - d| := by
      apply (sign_mul_eq_abs _ _ _).2
      split
      · rw [← he]
        exact sub_nonpos.mpr (mono (by omega))
      · rw [← he]
        exact sub_nonneg.mpr (mono (by omega))
    have hw : (∑ i : Position n, (weight n i : ℝ) * (p (σ i) : ℝ)) =
        (y : ℝ) + d := by
      rw [← weighted_duration_sum b a]
      calc
        _ = ∑ i : Position n, (weight n (σ i) : ℝ) * (p (σ i) : ℝ) := by
          exact sum_congr rfl fun i _ => by rw [scheduleOrder_weight s i]
        _ = _ := Equiv.sum_comp σ fun i => (weight n i : ℝ) * (p i : ℝ)
    have hcost : (∑ j ∈ range (2 * n + 1), |X (j + 1) - d|) = (y : ℝ) := by
      have h := signed_cost n X (by simp [X, completionPrefix]) (d : ℝ)
      have hg (j : ℕ) : X (j + 1) - X j = extend (p ∘ σ) j := by
        simp [X, completionPrefix, sum_range_succ]
      simp_rw [hg] at h
      rw [← sum_extend] at h
      simp only [Function.comp_apply] at h
      rw [sum_congr rfl heq, hw] at h
      linarith
    change (∑ j, |V (e j) - (d : ℝ)|) ≤ (y : ℝ)
    rw [e.sum_comp (fun j => |V j - (d : ℝ)|)]
    have hv : (∑ j : Position n, |V j - (d : ℝ)|) =
        ∑ j ∈ range (2 * n + 1), |X (j + 1) - d| := by
      rw [← Equiv.sum_comp σ (fun j => |V j - (d : ℝ)|), ← Fin.sum_univ_eq_sum_range]
      simp [V]
    exact (hv.trans hcost).le


private structure Accumulator where
  top : ℕ
  date : ℕ
  bound : ℕ
  front : List ℕ
  back : List ℕ

private def Accumulator.add (g : Accumulator) (a : ℕ) : Accumulator :=
  let b := g.top + 1
  let h := 4 * b + 2 * a
  ⟨b + a, g.date + h, g.bound + 2 * g.date + h + 1, 4 * b :: g.front,
    g.back ++ [4 * (b + a)]⟩

private def gadget : List ℕ → Accumulator
  | [] => ⟨0, 0, 1, [], []⟩
  | a :: as => (gadget as).add a

private def base (as : List ℕ) (i : Fin as.length) : ℕ :=
  (gadget (as.drop (i.val + 1))).top + 1

private theorem gadget_top (as : List ℕ) : (gadget as).top = as.length + as.sum := by
  induction as with
  | nil => rfl
  | cons a as ih =>
    simp only [gadget, Accumulator.add, ih, List.length_cons, List.sum_cons]
    omega

private theorem base_sep (as : List ℕ) (i j : Fin as.length) (h : i < j) :
    base as j + as.get j < base as i := by
  have hle : i.val + 1 ≤ j.val := h
  have hh : (as.drop j.val).Sublist (as.drop (i.val + 1)) := by
    have hs := List.drop_sublist (j.val - (i.val + 1)) (as.drop (i.val + 1))
    rwa [List.drop_drop, show i.val + 1 + (j.val - (i.val + 1)) = j.val by omega] at hs
  have hl := hh.length_le
  have hs := hh.sum_le_sum (fun _ _ => Nat.zero_le _)
  rw [List.drop_eq_getElem_cons j.isLt, List.length_cons] at hl
  rw [List.drop_eq_getElem_cons j.isLt, List.sum_cons] at hs
  simp only [base, gadget_top, List.get_eq_getElem]
  omega

private theorem gadget_formulas (as : List ℕ) :
    (gadget as).date = due (base as) as.get ∧
    (gadget as).bound = threshold (base as) as.get ∧
    (gadget as).front = List.ofFn (fun i => 4 * base as i) ∧
    (gadget as).back = (List.ofFn (fun i => 4 * (base as i + as.get i))).reverse := by
  induction as with
  | nil => simp [gadget, due, threshold]
  | cons a as ih =>
    have hzero : base (a :: as) 0 = (gadget as).top + 1 := rfl
    have hsucc (i : Fin as.length) : base (a :: as) i.succ = base as i := rfl
    have hd := ih.1
    have hy := ih.2.1
    have hf := ih.2.2.1
    have hb := ih.2.2.2
    constructor
    · change (gadget as).date + (4 * ((gadget as).top + 1) + 2 * a) =
        ∑ i : Fin (as.length + 1), (4 * base (a :: as) i + 2 * (a :: as).get i)
      rw [Fin.sum_univ_succ, hd, due, add_comm]
      rfl
    constructor
    · simp only [gadget, Accumulator.add, threshold, Fin.sum_univ_succ, hzero, hsucc,
        List.get_cons_zero, List.length_cons, Fin.val_succ, Fin.val_zero,
        zero_add, Nat.mul_zero, one_mul]
      rw [hy, hd, threshold, due, mul_sum]
      have hr : (∑ i : Fin as.length, (2 * (i.val + 1) + 1) *
          (4 * base as i + 2 * as.get i)) =
          (∑ i : Fin as.length, (2 * i.val + 1) * (4 * base as i + 2 * as.get i)) +
            ∑ i : Fin as.length, 2 * (4 * base as i + 2 * as.get i) := by
        rw [← sum_add_distrib]
        exact sum_congr rfl fun i _ => by ring
      have hs :
          (∑ x : Fin as.length, (2 * (x.val + 1) + 1) *
            (4 * base as x + 2 * (a :: as).get x.succ)) =
          ∑ i : Fin as.length, (2 * (i.val + 1) + 1) * (4 * base as i + 2 * as.get i) := rfl
      rw [hs, hr]
      omega
    · simp [gadget, Accumulator.add, List.ofFn_succ, hzero, hsucc, hf, hb]

private theorem gadget_jobs (as : List ℕ) :
    (gadget as).front ++ [1] ++ (gadget as).back =
      List.ofFn (durations (base as) as.get) := by
  rw [(gadget_formulas as).2.2.1, (gadget_formulas as).2.2.2]
  apply List.ext_getElem
  · simp
    omega
  intro j hj hk
  simp only [List.getElem_ofFn]
  let k : Position as.length := ⟨j, by simpa using hk⟩
  change _ = durations (base as) as.get k
  obtain ⟨u, he⟩ := (positions as.length).surjective k
  rw [← he]
  rcases u with _ | ⟨i, c⟩
  · have h : j = as.length := congrArg Fin.val he.symm
    subst j
    change _ = durations (base as) as.get (middle as.length)
    rw [durations_middle, List.getElem_append_left, List.getElem_append_right]
    · simp
    · simp
    · simp
  cases c
  · have h : j = i.val := congrArg Fin.val he.symm
    subst j
    change _ = durations (base as) as.get (early i)
    rw [durations_early, List.getElem_append_left, List.getElem_append_left, List.getElem_ofFn]
    · simp
    · simp only [List.length_append, List.length_ofFn, List.length_singleton]
      omega
  · have h : j = 2 * as.length - i.val := congrArg Fin.val he.symm
    subst j
    change _ = durations (base as) as.get (late i)
    have hlate : ((List.ofFn (fun k => 4 * base as k)) ++ [1]).length ≤
        2 * as.length - i.val := by
      simp only [List.length_ofFn, List.length_append, List.length_singleton]
      omega
    rw [durations_late, List.getElem_append_right hlate, List.getElem_reverse, List.getElem_ofFn]
    apply congrArg (fun k : Fin as.length => 4 * (base as k + as.get k))
    apply Fin.ext
    simp only [List.length_ofFn, List.length_append, List.length_singleton]
    omega

private def outputInstance (g : Accumulator) : EarlinessTardinessRestrictiveCommonDueDateInstance :=
  (g.front ++ [1] ++ g.back, g.date, g.bound)

private theorem output_eq (as : List ℕ) :
    outputInstance (gadget as) = instanceOf (base as) as.get := by
  simp only [outputInstance, instanceOf, gadget_jobs, (gadget_formulas as).1,
    (gadget_formulas as).2.1]

private theorem partition_iff_select (as : List ℕ) :
    PartitionFeasible as ↔ ∃ s : Fin as.length → Bool, 2 * selected as.get s = as.sum := by
  classical
  have hc (S : Finset (Fin as.length)) : S.sum as.get =
      selected as.get (fun i => decide (i ∈ S)) := by
    simp only [selected, decide_eq_true_eq, ← sum_filter]
    congr 1
    ext i
    simp
  have hd (s : Fin as.length → Bool) :
      selected as.get s = (univ.filter (fun i => s i)).sum as.get := by
    simp [selected, sum_filter]
  have hget : (List.finRange as.length).map as.get = as := by
    rw [← List.ofFn_eq_map, List.ofFn_get]
  constructor
  · rintro ⟨xs, hxs, hsum⟩
    rw [← hget] at hxs
    obtain ⟨S, _, hS⟩ := (List.exists_sublist_map_sum_eq_iff _ (List.nodup_finRange _)
      as.get xs.sum).mp ⟨xs, hxs, rfl⟩
    exact ⟨fun i => decide (i ∈ S), by rw [← hc, hS]; omega⟩
  · rintro ⟨s, hs⟩
    rw [hd] at hs
    let S := univ.filter (fun i => s i)
    obtain ⟨xs, hxs, hsum⟩ := (List.exists_sublist_map_sum_eq_iff _ (List.nodup_finRange _)
      as.get (S.sum as.get)).mpr ⟨S, fun i _ => List.mem_finRange i, rfl⟩
    rw [hget] at hxs
    change 2 * S.sum as.get = as.sum at hs
    rw [← hsum] at hs
    exact ⟨xs, hxs, by simpa [Nat.mul_comm] using hs⟩

private theorem output_correct (as : List ℕ) :
    WellFormed (outputInstance (gadget as)) ∧
        EarlinessTardinessRestrictiveCommonDueDateFeasible (outputInstance (gadget as)) ↔
      PartitionFeasible as := by
  have hb : ∀ i, 0 < base as i := fun _ => Nat.succ_pos _
  rw [output_eq, and_iff_right (instanceOf_wellFormed hb),
    instanceOf_feasible _ _ hb (base_sep as), partition_iff_select]
  have hs : ∑ i, as.get i = as.sum := Fin.sum_univ_getElem as
  rw [hs]

open BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity (isPolyTime_id)
open Cslib.Complexity.PolynomialEncoding
open Cslib.Complexity.PolynomialEncoding.StreamScan
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open EqualCardinalityPartition (Bits frames)
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polySize polyLengthLe)

-- Use the size of the first frame as the capacity of its suffix.
private def padStep (s : Bits) : Bits :=
  if (afterFrame s).length + 1 ≤ (firstFrame s).length then s ++ [false] else s

private theorem polyPadStep : IsPolyTime padStep := by
  have ht := (polyPair polyFirstFrame (polyAppend polyAfterFrame (polyConst [false]))).comp
    polyLengthLe
  unfold padStep
  simpa [Nat.succ_le_iff, Function.comp_def] using
    polyIte ht (polyAppend isPolyTime_id (polyConst [false])) isPolyTime_id

private theorem padStep_length (s : Bits) : (bitEncode (padStep s)).length ≤
    (bitEncode s).length + 3 := by
  rw [length_bitEncode_bits, length_bitEncode_bits]
  unfold padStep
  split
  · simp only [List.length_append, List.length_singleton]
    omega
  · omega

private theorem pad_run (u v : Bits) (k : ℕ) :
    padStep^[k] (delimit u ++ v) =
      delimit u ++ (v ++ List.replicate (min k (u.length - v.length)) false) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih]
    simp only [padStep, firstFrame_delimit, afterFrame_delimit, List.length_append,
      List.length_replicate]
    by_cases h : k < u.length - v.length
    · have hk : min k (u.length - v.length) = k := min_eq_left h.le
      have hk' : min (k + 1) (u.length - v.length) = k + 1 := min_eq_left h
      rw [hk, hk', ite_eq_left (by omega), List.replicate_succ']
      simp only [List.append_assoc]
    · have hk : min k (u.length - v.length) = u.length - v.length :=
        min_eq_right (by omega)
      have hk' : min (k + 1) (u.length - v.length) = u.length - v.length :=
        min_eq_right (by omega)
      rw [hk, hk', ite_eq_right (by omega)]

private def fit (s r : Bits) : Bits :=
  if r.length ≤ s.length then r ++ List.replicate (s.length - r.length) false else s

private theorem polyFit {f : Bits → Bits} (hf : IsPolyTime f) :
    IsPolyTime fun s => fit s (f s) := by
  have h := (((polyPack isPolyTime_id hf).comp (polyPadStep.iterate 3 padStep_length)).comp
    polyAfterFrame)
  have he (s : Bits) :
      afterFrame (padStep^[(bitEncode (delimit s ++ f s)).length + 1] (delimit s ++ f s)) =
        f s ++ List.replicate (s.length - (f s).length) false := by
    rw [pad_run, afterFrame_delimit, min_eq_right]
    rw [length_bitEncode_bits, List.length_append, length_delimit]
    omega
  have h' : IsPolyTime (fun s => f s ++ List.replicate (s.length - (f s).length) false) := by
    convert h using 1
    funext s
    exact (he s).symm
  simpa [fit, Function.comp_def] using
    polyIte ((polyPair isPolyTime_id hf).comp polyLengthLe) h' isPolyTime_id

private theorem fit_length (s r : Bits) : (fit s r).length = s.length := by
  unfold fit
  split
  · simp only [List.length_append, List.length_replicate]
    omega
  · rfl

private def payload (k : ℕ) (s : Bits) : Bits := firstFrame (afterFrame^[k] s)

private theorem polyPayload (k : ℕ) : IsPolyTime (payload k) := by
  induction k with
  | zero => exact polyFirstFrame
  | succ k ih => exact polyAfterFrame.comp ih

private def accumulatorFields (top date bound front back : Bits) : Bits :=
  delimit top ++ (delimit date ++ (delimit bound ++ (delimit front ++ delimit back)))

private def config (ps : Bits) (g : Accumulator) : Bits :=
  delimit ps ++ accumulatorFields (encodeNat g.top) (encodeNat g.date) (encodeNat g.bound)
    (bitEncode g.front) (bitEncode g.back)

private theorem read_config (ps : Bits) (g : Accumulator) (rest : Bits) :
    payload 0 (config ps g ++ rest) = ps ∧
    payload 1 (config ps g ++ rest) = encodeNat g.top ∧
    payload 2 (config ps g ++ rest) = encodeNat g.date ∧
    payload 3 (config ps g ++ rest) = encodeNat g.bound ∧
    payload 4 (config ps g ++ rest) = bitEncode g.front ∧
    payload 5 (config ps g ++ rest) = bitEncode g.back := by
  simp [payload, config, accumulatorFields, Function.iterate_succ_apply, List.append_assoc]

private def candidate (s : Bits) : Bits :=
  let a := decodeNat (firstFrame (payload 0 s))
  let short := decodeNat (payload 1 s) + 1
  let long := short + a
  let date := decodeNat (payload 2 s)
  let shift := 4 * short + 2 * a
  delimit (afterFrame (payload 0 s)) ++
    accumulatorFields (encodeNat long) (encodeNat (date + shift))
      (encodeNat (decodeNat (payload 3 s) + 2 * date + shift + 1))
      (delimit (encodeNat (4 * short)) ++ payload 4 s)
      (payload 5 s ++ delimit (encodeNat (4 * long)))

private theorem polyCandidate : IsPolyTime candidate := by
  have ha := (polyPayload 0).comp polyFirstFrame
  have hb := polyEncodeAdd (polyPayload 1) (polyConst (encodeNat 1))
  have hd := polyPayload 2
  have hy := polyPayload 3
  have twice {f : Bits → Bits} (hf : IsPolyTime f) :
      IsPolyTime (fun s => encodeNat (2 * decodeNat (f s))) := by
    simpa [two_mul] using polyEncodeAdd hf hf
  have h₁ := twice (twice hb)
  have h₂ := twice ha
  have ht := polyEncodeAdd hb ha
  have hh := polyEncodeAdd h₁ h₂
  have hn := polyEncodeAdd hd hh
  have hk := polyEncodeAdd (polyEncodeAdd (polyEncodeAdd hy (twice hd)) hh)
    (polyConst (encodeNat 1))
  have hl := polyAppend (h₁.comp polyDelimit) (polyPayload 4)
  have hr := polyAppend (polyPayload 5) ((twice (twice ht)).comp polyDelimit)
  have h := polyPack ((polyPayload 0).comp polyAfterFrame)
    (polyPack ht (polyPack hn (polyPack hk (polyPack hl (hr.comp polyDelimit)))))
  unfold candidate accumulatorFields
  simpa [Function.comp_def, ← Nat.mul_assoc] using h

private def advance (s : Bits) : Bits :=
  if (payload 0 s).isEmpty then s else fit s (candidate s)

private theorem polyAdvance : IsPolyTime advance :=
  polyIte ((polyPayload 0).comp polyIsEmpty) isPolyTime_id (polyFit polyCandidate)

private theorem advance_length (s : Bits) : (advance s).length = s.length := by
  unfold advance
  split <;> simp [fit_length]

private theorem append_nat_bits (as bs : List ℕ) :
    bitEncode (as ++ bs) = bitEncode as ++ bitEncode bs := by
  change (((as ++ bs).map encodeNat).map delimit).flatten =
    ((as.map encodeNat).map delimit).flatten ++ ((bs.map encodeNat).map delimit).flatten
  simp only [List.map_append, List.flatten_append]

private theorem candidate_eq (p : Bits) (ps : List Bits) (g : Accumulator) (rest : Bits) :
    candidate (config (frames (p :: ps)) g ++ rest) =
      config (frames ps) (g.add (decodeNat p)) := by
  obtain ⟨h0, h1, h2, h3, h4, h5⟩ := read_config (frames (p :: ps)) g rest
  have hps : frames (p :: ps) = delimit p ++ frames ps := rfl
  have hc (a : ℕ) (xs : List ℕ) :
      bitEncode (a :: xs) = delimit (encodeNat a) ++ bitEncode xs := rfl
  have hn : bitEncode ([] : List ℕ) = [] := rfl
  simp only [candidate, h0, h1, h2, h3, h4, h5]
  simp only [hps, firstFrame_delimit, afterFrame_delimit, decode_encodeNat, config,
    Accumulator.add, append_nat_bits, hc, hn, List.append_nil]

private theorem config_length_bound (as : List ℕ) (ps : Bits) (N : ℕ) (hps : ps.length ≤ N)
    (hn : as.length ≤ N) (hs : as.sum < 2 ^ (3 * N)) :
    (config ps (gadget as)).length ≤ 100 * (N + 1) ^ 2 := by
  let g := gadget as
  let M : ℕ := 2 ^ (3 * N + 1)
  let K : ℕ := 9 * N + 8
  have hM : N + 1 ≤ M := by
    exact (show N + 1 ≤ 3 * N + 1 by omega).trans Nat.lt_two_pow_self.le
  have hm : 1 ≤ M := by omega
  have htop : g.top ≤ M := by
    rw [gadget_top]
    have hh : N ≤ 2 ^ (3 * N) :=
      (show N ≤ 3 * N by omega).trans Nat.lt_two_pow_self.le
    dsimp [M]
    rw [pow_succ]
    omega
  have hbase (i : Fin as.length) : base as i + as.get i ≤ g.top := by
    have hh : (as.drop i.val).Sublist as := List.drop_sublist _ _
    have hl := hh.length_le
    have hv := hh.sum_le_sum (fun _ _ => Nat.zero_le _)
    rw [List.drop_eq_getElem_cons i.isLt, List.length_cons] at hl
    rw [List.drop_eq_getElem_cons i.isLt, List.sum_cons] at hv
    simp only [base, g, gadget_top, List.get_eq_getElem]
    omega
  have hdate : g.date ≤ as.length * (4 * g.top) := by
    rw [(gadget_formulas as).1, due]
    calc
      _ ≤ ∑ _ : Fin as.length, 4 * g.top :=
        sum_le_sum fun i _ => by have := hbase i; omega
      _ = _ := by simp
  have hbound : g.bound ≤ as.length + 1 + (2 * as.length) * g.date := by
    rw [(gadget_formulas as).2.1, (gadget_formulas as).1, threshold, due, mul_sum]
    gcongr with i _
    have := i.isLt
    omega
  have hsmall (t : ℕ) (ht : t ≤ 16 * M ^ 3) : t.size ≤ K := by
    apply Nat.size_le.mpr
    apply ht.trans_lt
    have h : (16 : ℕ) * M ^ 3 = 2 ^ (9 * N + 7) := by
      dsimp [M]
      rw [show (16 : ℕ) = 2 ^ 4 by decide, ← pow_mul, ← pow_add]
      congr 1
      omega
    rw [h]
    change 2 ^ (9 * N + 7) < 2 ^ ((9 * N + 7) + 1)
    rw [pow_succ (2 : ℕ) (9 * N + 7)]
    have : 0 < (2 : ℕ) ^ (9 * N + 7) := by positivity
    omega
  have hMM : M ≤ M ^ 3 := by
    calc
      M = M * (1 * 1) := by simp
      _ ≤ M * (M * M) := Nat.mul_le_mul_left _ (Nat.mul_le_mul hm hm)
      _ = _ := by ring
  have hD : g.date ≤ 4 * M ^ 2 := by
    calc
      _ ≤ as.length * (4 * g.top) := hdate
      _ ≤ M * (4 * M) := Nat.mul_le_mul (hn.trans (by omega)) (Nat.mul_le_mul_left _ htop)
      _ = _ := by ring
  have hD' : 4 * M ^ 2 ≤ 16 * M ^ 3 := by
    calc
      _ = 4 * M ^ 2 * 1 := by simp
      _ ≤ 4 * M ^ 2 * M := Nat.mul_le_mul_left _ hm
      _ = 4 * M ^ 3 := by rw [pow_succ M 2, mul_assoc]
      _ ≤ _ := by omega
  have hY : g.bound ≤ 16 * M ^ 3 := by
    calc
      _ ≤ as.length + 1 + (2 * as.length) * g.date := hbound
      _ ≤ M + (2 * M) * (4 * M ^ 2) :=
        Nat.add_le_add (by omega) (Nat.mul_le_mul (by omega) hD)
      _ = M + 8 * M ^ 3 := by ring
      _ ≤ _ := by omega
  have hf := (gadget_formulas as).2.2.1
  have hb := (gadget_formulas as).2.2.2
  have hfront : (bitEncode g.front).length ≤ N * (2 * K + 1) := by
    apply (list_nat_encode_length_le _ K (fun t ht => ?_)).trans
      (Nat.mul_le_mul_right _ (by simpa [g, hf] using hn))
    rw [show g.front = _ from hf] at ht
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp ht
    apply hsmall
    have := hbase i
    omega
  have hback : (bitEncode g.back).length ≤ N * (2 * K + 1) := by
    apply (list_nat_encode_length_le _ K (fun t ht => ?_)).trans
      (Nat.mul_le_mul_right _ (by simpa [g, hb] using hn))
    rw [show g.back = _ from hb, List.mem_reverse] at ht
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp ht
    apply hsmall
    have := hbase i
    omega
  have ht := hsmall g.top (by omega)
  have hd := hsmall g.date (hD.trans hD')
  have hy := hsmall g.bound hY
  change (config ps g).length ≤ _
  simp only [config, accumulatorFields, List.length_append, length_delimit,
    BinaryNatEncoding.length_encodeNat]
  have hpoly : 2 * N + 6 * K + 4 * (N * (2 * K + 1)) + 6 ≤ 100 * (N + 1) ^ 2 := by
    dsimp [K]
    nlinarith
  omega

private def outputBits (s : Bits) : Bits :=
  let jobs := payload 4 s ++ (delimit (encodeNat 1) ++ payload 5 s)
  frames [jobs, payload 2 s] ++ payload 3 s

private theorem polyOutputBits : IsPolyTime outputBits := by
  have jobs := polyAppend (polyPayload 4)
    (polyAppend (polyConst (delimit (encodeNat 1))) (polyPayload 5))
  convert polyPack jobs (polyPack (polyPayload 2) (polyPayload 3)) using 1
  funext s
  simp [outputBits, frames, List.append_assoc]

private theorem outputBits_eq (ps : Bits) (g : Accumulator) (rest : Bits) :
    outputBits (config ps g ++ rest) = bitEncode (outputInstance g) := by
  obtain ⟨_, _, hd, hy, hf, hb⟩ := read_config ps g rest
  simp only [outputBits, frames, List.map_cons, List.map_nil, List.flatten_cons,
    List.flatten_nil, List.append_nil, List.append_assoc, hd, hy, hf, hb]
  change _ = delimit (bitEncode (g.front ++ [1] ++ g.back)) ++ _
  congr 1
  change _ = delimit
    (((((g.front ++ [1]) ++ g.back).map encodeNat).map delimit).flatten)
  simp only [List.map_append, List.map_cons, List.map_nil, List.flatten_append,
    List.flatten_cons, List.flatten_nil, List.append_nil, List.append_assoc]
  rfl

private def initial (x : Bits) : Bits :=
  config x (gadget []) ++ List.replicate (100 * (x.length + 1) ^ 2) false

private theorem polyInitial : IsPolyTime initial := by
  unfold initial config
  simp only [List.append_assoc]
  apply polyPack isPolyTime_id
  apply polyAppend (polyConst _)
  let capacity : Polynomial ℕ := Polynomial.C 100 * (Polynomial.X + 1) ^ 2
  have evaluate (n : ℕ) : capacity.eval n = 100 * (n + 1) ^ 2 := by
    simp [capacity]
  convert polySize capacity using 1
  funext x
  rw [evaluate]

private theorem run_advance (ps : List Bits) (as : List ℕ) (rest : Bits) (N t : ℕ)
    (hps : (frames ps).length ≤ N) (hn : as.length + ps.length ≤ N)
    (hs : as.sum + (ps.map decodeNat).sum < 2 ^ (3 * N))
    (hcap : 100 * (N + 1) ^ 2 ≤ (config (frames ps) (gadget as) ++ rest).length)
    (ht : ps.length ≤ t) :
    ∃ pad, advance^[t] (config (frames ps) (gadget as) ++ rest) =
      config [] (gadget ((ps.map decodeNat).reverse ++ as)) ++ pad := by
  induction ps generalizing as rest t with
  | nil =>
    have he : advance (config (frames []) (gadget as) ++ rest) =
        config (frames []) (gadget as) ++ rest := by
      rw [advance, (read_config _ _ _).1]
      rfl
    refine ⟨rest, ?_⟩
    exact Function.iterate_fixed he t
  | cons p ps ih =>
    have hp' : (frames ps).length ≤ N := by
      simp only [frames, List.map_cons, List.flatten_cons, List.length_append] at hps ⊢
      omega
    cases t with
    | zero => simp at ht
    | succ t =>
      let s := config (frames (p :: ps)) (gadget as) ++ rest
      let r := config (frames ps) (gadget (decodeNat p :: as))
      have hnr : (decodeNat p :: as).length + ps.length ≤ N := by
        simp only [List.length_cons] at hn ⊢
        omega
      have hsr : (decodeNat p :: as).sum + (ps.map decodeNat).sum < 2 ^ (3 * N) := by
        simpa [Nat.add_left_comm, Nat.add_assoc] using hs
      have hr : r.length ≤ s.length := (config_length_bound _ _ N hp' (by omega)
        (by omega)).trans hcap
      let pad := List.replicate (s.length - r.length) false
      have he : advance s = r ++ pad := by
        rw [advance, (read_config _ _ _).1, candidate_eq]
        have hne : (frames (p :: ps)).isEmpty = false := by cases p <;> rfl
        rw [hne, ite_eq_right (by decide)]
        exact ite_eq_left hr
      rw [Function.iterate_succ_apply, he]
      obtain ⟨pad', hpad'⟩ := ih (decodeNat p :: as) pad t hp' hnr hsr
        (by
          change _ ≤ (r ++ pad).length
          simp only [pad, List.length_append, List.length_replicate]
          change _ ≤ s.length at hcap
          omega)
        (by simpa using ht)
      exact ⟨pad', by simpa [r, List.reverse_cons, List.append_assoc] using hpad'⟩

private def reduce (x : Bits) : Bits :=
  match undelimitBlocks x with
  | none => []
  | some _ =>
    let start := initial x
    outputBits (advance^[(bitEncode start).length + 1] start)

private theorem partition_reverse (as : List ℕ) :
    PartitionFeasible as.reverse ↔ PartitionFeasible as := by
  constructor
  · rintro ⟨s, hs, he⟩
    exact ⟨s.reverse, by simpa using hs.reverse, by simpa using he⟩
  · rintro ⟨s, hs, he⟩
    exact ⟨s.reverse, hs.reverse, by simpa using he⟩

private theorem reduce_correct (x : Bits) :
    partitionDec x = earlinessTardinessRestrictiveCommonDueDateDec (reduce x) := by
  cases h : undelimitBlocks x with
  | none =>
    have hd : bitDecode (α := List ℕ) x = none := by simp [decode_list_nat, h]
    rw [partitionDec, hd]
    simp only [reduce, h]
    rfl
  | some ps =>
    have hx : x = frames ps := blocks_decode_sound h
    let as := ps.map decodeNat
    have hd : bitDecode (α := List ℕ) x = some as := by simp [decode_list_nat, h, as]
    have hm : as.sum < 2 ^ (3 * x.length) := by
      apply Nat.size_le.mp
      rw [← BinaryNatEncoding.length_encodeNat]
      exact (sum_encoding_length_le as).trans (decoded_list_nat_encode_length_le hd)
    have hlen : ps.length ≤ x.length := by
      rw [hx]
      exact length_le_length_flatten_delimit ps
    have ht : ps.length ≤ (bitEncode (initial x)).length + 1 := by
      rw [length_bitEncode_bits]
      simp only [initial, config, List.length_append, length_delimit]
      omega
    obtain ⟨pad, hpad⟩ := run_advance ps [] (List.replicate (100 * (x.length + 1) ^ 2) false)
      x.length ((bitEncode (initial x)).length + 1) (by rw [← hx]) (by simpa using hlen)
      (by simpa using hm) (by simp) ht
    have ho : reduce x = bitEncode (outputInstance (gadget as.reverse)) := by
      simp only [reduce, h]
      have hi : initial x = config (frames ps) (gadget []) ++
          List.replicate (100 * (x.length + 1) ^ 2) false :=
        congrArg (fun r => config r (gadget []) ++
          List.replicate (100 * (x.length + 1) ^ 2) false) hx
      have hrun := (congrArg (advance^[(bitEncode (initial x)).length + 1]) hi).trans hpad
      rw [hrun, outputBits_eq]
      simp [as]
    apply Bool.eq_iff_iff.mpr
    simp [ho, partitionDec, hd, earlinessTardinessRestrictiveCommonDueDateDec, output_correct,
      partition_reverse]

/-- **SAT reduces to EARLINESS-TARDINESS WITH A RESTRICTIVE COMMON DUE DATE.** The reduction is
polynomial-time and preserves the decision on every bit string.

For the underlying NP-hardness result: Hall, Kubiak, and Sethi (1991); Hoogeveen and van de Velde
(1991), Theorem 3. -/
public theorem satDec_polyManyOneRed_earlinessTardinessRestrictiveCommonDueDate :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec earlinessTardinessRestrictiveCommonDueDateDec
    := by
  refine (partition_npComplete.2 _ Cslib.Complexity.SatVerifier.Machine.satDec_mem_NP).trans
    ⟨reduce, ?_, reduce_correct⟩
  have loop := polyAdvance.iterate 0 (by simp [length_bitEncode_bits, advance_length])
  have valid := polyInitial.comp (loop.comp polyOutputBits)
  convert polyIte polyUndelimitBlocksIsSome valid (polyConst []) using 1
  funext x
  cases h : undelimitBlocks x <;> simp [reduce, h, Function.comp_def]

end MetaMathlibExt.Complexity.NPComplete.EarlinessTardinessRestrictiveCommonDueDate
