/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.NPComplete.TspReleaseDeadlinesOnLineDefs
public import CSLibExt.Computability.CookLevin
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.Karp.PartitionComplete
import CSLibExt.Computability.Complexity.PolynomialEncoding.LogTwoCeil
import CSLibExt.Computability.Complexity.SatVerifierTM

/-!
# SAT reduces to TSP WITH RELEASE TIMES AND DEADLINES ON A LINE

## Main results

* `satDec_polyManyOneRed_tspReleaseDeadlinesOnLine`: SAT reduces to TSP WITH RELEASE TIMES AND
  DEADLINES ON A LINE by a polynomial-time many-one reduction.
-/

namespace MetaMathlibExt.Complexity.NPComplete.TspReleaseDeadlinesOnLine

open MetaMathlibExt.Complexity.NPComplete.Partition (PartitionInstance PartitionFeasible
  partitionDec)

/-! ### The instance built from a PARTITION instance -/

-- The reduction goes through PARTITION. For numbers `a₀, …, aₙ₋₁` with sum `S`, put `L = S + 1`.
-- The server starts at `0` and makes round trips from `0` out to `jL` and back, for
-- `j = n, …, 1`, then serves a job at `0` whose release time equals its deadline, then makes the
-- same round trips for `j = 1, …, n` and returns to `0`. Jobs at the turning points and at `0`,
-- each with a window of width `S`, keep every trip on time up to a delay of at most `S`. The job
-- of `aᵢ` sits at `(i + 1)L + aᵢ`, just beyond the turning point of trip `i + 1`, and is available
-- from the start of that trip in the first round to its end in the second round. Serving it costs
-- a detour of `2aᵢ` on that trip in one of the two rounds, so the slack `S` of each round admits a
-- tour exactly when the numbers split into two halves of equal sum.

-- The context of the construction: the number `n` of entries, their sum `S` and `L = S + 1`.
private def ctx (a : List ℕ) : ℕ × ℕ × ℕ := (a.length, a.sum, a.sum + 1)

-- The nominal time of the hub job before trip `j` of the first round, `L (n(n+1) - j(j+1))`.
private def p1 (c : ℕ × ℕ × ℕ) (j : ℕ) : ℕ := c.2.2 * (c.1 * (c.1 + 1) - j * (j + 1))

-- The time of the job between the two rounds, `L n(n+1) + S`.
private def resetTime (c : ℕ × ℕ × ℕ) : ℕ := c.2.2 * (c.1 * (c.1 + 1)) + c.2.1

-- The nominal time of the hub job before trip `j` of the second round.
private def p2 (c : ℕ × ℕ × ℕ) (j : ℕ) : ℕ := resetTime c + c.2.2 * (j * (j - 1))

-- The turning point of trip `i + 1` of the first round.
private def m1Job (c : ℕ × ℕ × ℕ) (i : ℕ) : ℕ × ℕ × ℕ :=
  ((i + 1) * c.2.2, p1 c (i + 1) + (i + 1) * c.2.2, p1 c (i + 1) + (i + 1) * c.2.2 + c.2.1)

-- The hub before trip `i + 1` of the first round.
private def h1Job (c : ℕ × ℕ × ℕ) (i : ℕ) : ℕ × ℕ × ℕ :=
  (0, p1 c (i + 1), p1 c (i + 1) + c.2.1)

-- The turning point of trip `i + 1` of the second round.
private def m2Job (c : ℕ × ℕ × ℕ) (i : ℕ) : ℕ × ℕ × ℕ :=
  ((i + 1) * c.2.2, p2 c (i + 1) + (i + 1) * c.2.2, p2 c (i + 1) + (i + 1) * c.2.2 + c.2.1)

-- The hub after trip `i + 1` of the second round.
private def h2Job (c : ℕ × ℕ × ℕ) (i : ℕ) : ℕ × ℕ × ℕ :=
  (0, p2 c (i + 2), p2 c (i + 2) + c.2.1)

-- The job of the entry `x` at position `i`.
private def itemJob (c : ℕ × ℕ × ℕ) (x i : ℕ) : ℕ × ℕ × ℕ :=
  ((i + 1) * c.2.2 + x, p1 c (i + 1), p2 c (i + 2) + c.2.1)

-- The job between the two rounds.
private def resetJob (c : ℕ × ℕ × ℕ) : ℕ × ℕ × ℕ := (0, resetTime c, resetTime c)

-- The jobs, in five blocks of `n` jobs followed by the job between the rounds.
private def gadgetJobs (a : List ℕ) : List (ℕ × ℕ × ℕ) :=
  (List.range a.length).map (m1Job (ctx a)) ++ ((List.range a.length).map (h1Job (ctx a)) ++
    ((List.range a.length).map (m2Job (ctx a)) ++ ((List.range a.length).map (h2Job (ctx a)) ++
      ((a.zipIdx).map (fun p => itemJob (ctx a) p.1 p.2) ++ [resetJob (ctx a)]))))

-- The instance: start at `0`.
private def gadget (a : List ℕ) : TspReleaseDeadlinesOnLineInstance := (0, gadgetJobs a)

/-! ### Reading the jobs -/

private theorem length_gadgetJobs (a : List ℕ) : (gadgetJobs a).length = 5 * a.length + 1 := by
  simp [gadgetJobs]
  omega

private theorem numJobs_gadget (a : List ℕ) : numJobs (gadget a) = 5 * a.length + 1 :=
  length_gadgetJobs a

private theorem job_m1 (a : List ℕ) {i : ℕ} (hi : i < a.length) :
    (gadgetJobs a).getD i (0, 0, 0) = m1Job (ctx a) i := by
  rw [gadgetJobs, List.getD_append _ _ _ _ (by simpa using hi)]
  simp [List.getD_eq_getElem?_getD, hi]

private theorem job_h1 (a : List ℕ) {i : ℕ} (hi : i < a.length) :
    (gadgetJobs a).getD (a.length + i) (0, 0, 0) = h1Job (ctx a) i := by
  rw [gadgetJobs, List.getD_append_right _ _ _ _ (by simp)]
  simp only [List.length_map, List.length_range, Nat.add_sub_cancel_left]
  rw [List.getD_append _ _ _ _ (by simpa using hi)]
  simp [List.getD_eq_getElem?_getD, hi]

private theorem job_m2 (a : List ℕ) {i : ℕ} (hi : i < a.length) :
    (gadgetJobs a).getD (2 * a.length + i) (0, 0, 0) = m2Job (ctx a) i := by
  rw [gadgetJobs, List.getD_append_right _ _ _ _ (by simp; omega)]
  simp only [List.length_map, List.length_range]
  rw [List.getD_append_right _ _ _ _ (by simp; omega)]
  simp only [List.length_map, List.length_range]
  rw [show 2 * a.length + i - a.length - a.length = i by omega,
    List.getD_append _ _ _ _ (by simpa using hi)]
  simp [List.getD_eq_getElem?_getD, hi]

private theorem job_h2 (a : List ℕ) {i : ℕ} (hi : i < a.length) :
    (gadgetJobs a).getD (3 * a.length + i) (0, 0, 0) = h2Job (ctx a) i := by
  rw [gadgetJobs, List.getD_append_right _ _ _ _ (by simp; omega)]
  simp only [List.length_map, List.length_range]
  rw [List.getD_append_right _ _ _ _ (by simp; omega)]
  simp only [List.length_map, List.length_range]
  rw [List.getD_append_right _ _ _ _ (by simp; omega)]
  simp only [List.length_map, List.length_range]
  rw [show 3 * a.length + i - a.length - a.length - a.length = i by omega,
    List.getD_append _ _ _ _ (by simpa using hi)]
  simp [List.getD_eq_getElem?_getD, hi]

private theorem job_item (a : List ℕ) {i : ℕ} (hi : i < a.length) :
    (gadgetJobs a).getD (4 * a.length + i) (0, 0, 0) = itemJob (ctx a) (a.getD i 0) i := by
  rw [gadgetJobs, List.getD_append_right _ _ _ _ (by simp; omega)]
  simp only [List.length_map, List.length_range]
  rw [List.getD_append_right _ _ _ _ (by simp; omega)]
  simp only [List.length_map, List.length_range]
  rw [List.getD_append_right _ _ _ _ (by simp; omega)]
  simp only [List.length_map, List.length_range]
  rw [List.getD_append_right _ _ _ _ (by simp; omega)]
  simp only [List.length_map, List.length_range]
  rw [show 4 * a.length + i - a.length - a.length - a.length - a.length = i by omega,
    List.getD_append _ _ _ _ (by simpa using hi)]
  simp [List.getD_eq_getElem?_getD, hi]

private theorem job_reset (a : List ℕ) :
    (gadgetJobs a).getD (5 * a.length) (0, 0, 0) = resetJob (ctx a) := by
  rw [gadgetJobs, List.getD_append_right _ _ _ _ (by simp; omega)]
  simp only [List.length_map, List.length_range]
  rw [List.getD_append_right _ _ _ _ (by simp; omega)]
  simp only [List.length_map, List.length_range]
  rw [List.getD_append_right _ _ _ _ (by simp; omega)]
  simp only [List.length_map, List.length_range]
  rw [List.getD_append_right _ _ _ _ (by simp; omega)]
  simp only [List.length_map, List.length_range]
  rw [List.getD_append_right _ _ _ _ (by simp; omega)]
  simp only [List.length_map, List.length_zipIdx]
  rw [show 5 * a.length - a.length - a.length - a.length - a.length - a.length = 0 by omega]
  rfl

/-! ### Arithmetic of the schedule -/

private theorem p1_succ (c : ℕ × ℕ × ℕ) {j : ℕ} (hj : j + 1 ≤ c.1) :
    p1 c j = p1 c (j + 1) + 2 * ((j + 1) * c.2.2) := by
  unfold p1
  have h1 : (j + 1) * (j + 1 + 1) ≤ c.1 * (c.1 + 1) := Nat.mul_le_mul hj (by omega)
  have h2 : (j + 1) * (j + 1 + 1) = j * (j + 1) + 2 * (j + 1) := by ring
  rw [show c.1 * (c.1 + 1) - j * (j + 1) = (c.1 * (c.1 + 1) - (j + 1) * (j + 1 + 1)) +
    2 * (j + 1) by omega]
  ring

private theorem p1_length (c : ℕ × ℕ × ℕ) : p1 c c.1 = 0 := by
  simp [p1]

private theorem resetTime_eq (c : ℕ × ℕ × ℕ) : resetTime c = p1 c 0 + c.2.1 := by
  simp [resetTime, p1]

private theorem p2_succ (c : ℕ × ℕ × ℕ) (j : ℕ) : p2 c (j + 1) = p2 c j + 2 * (j * c.2.2) := by
  unfold p2
  rcases j with _ | j
  · simp
  · rw [show j + 1 + 1 - 1 = j + 1 by omega, show j + 1 - 1 = j by omega]
    ring

private theorem p2_one (c : ℕ × ℕ × ℕ) : p2 c 1 = resetTime c := by
  simp [p2]

/-! ### From a feasible order to a 1-Lipschitz schedule -/

private theorem isChain_of_zip_tail {α : Type*} {R : α → α → Prop} :
    ∀ l : List α, (∀ p ∈ l.zip l.tail, R p.1 p.2) → l.IsChain R
  | [], _ => .nil
  | [_], _ => .singleton _
  | a :: b :: l, h => by
    refine List.IsChain.cons_cons (h (a, b) (by simp)) (isChain_of_zip_tail (b :: l) ?_)
    intro p hp
    exact h p (by simp only [List.tail_cons, List.zip_cons_cons, List.mem_cons]; exact Or.inr hp)

private theorem lipschitz_of_feasible {i : TspReleaseDeadlinesOnLineInstance} {order : List ℕ}
    (hperm : order.Perm (List.range (numJobs i))) {t : ℕ → ℕ}
    (hstep : ∀ p ∈ order.zip order.tail, t p.1 + Nat.dist (location i p.1) (location i p.2) ≤ t p.2)
    {p q : ℕ} (hp : p < numJobs i) (hq : q < numJobs i) :
    Nat.dist (location i p) (location i q) ≤ Nat.dist (t p) (t q) := by
  let R : ℕ → ℕ → Prop := fun p q => t p + Nat.dist (location i p) (location i q) ≤ t q
  have htrans : Trans R R R := ⟨fun {x y z} hxy hyz => by
    have := Nat.dist.triangle_inequality (location i x) (location i y) (location i z)
    change t x + _ ≤ t z
    change t x + _ ≤ t y at hxy
    change t y + _ ≤ t z at hyz
    omega⟩
  have hpw : order.Pairwise R := List.isChain_iff_pairwise.mp (isChain_of_zip_tail order hstep)
  let R' : ℕ → ℕ → Prop := fun p q => R p q ∨ R q p
  have hsymm : Std.Symm R' := ⟨fun _ _ h => h.symm⟩
  have hpw' : order.Pairwise R' := hpw.imp fun h => Or.inl h
  rcases eq_or_ne p q with rfl | hne
  · simp
  have hmp : p ∈ order := hperm.symm.subset (List.mem_range.mpr hp)
  have hmq : q ∈ order := hperm.symm.subset (List.mem_range.mpr hq)
  rcases hpw'.forall hmp hmq hne with h | h
  · change t p + _ ≤ t q at h
    have hd : Nat.dist (t p) (t q) = t q - t p := Nat.dist_eq_sub_of_le (by omega)
    rw [hd]
    omega
  · change t q + _ ≤ t p at h
    have hd : Nat.dist (t p) (t q) = t p - t q := by
      rw [Nat.dist_comm]
      exact Nat.dist_eq_sub_of_le (by omega)
    rw [hd, Nat.dist_comm]
    omega

/-! ### A 1-Lipschitz schedule splits the numbers -/

private theorem exists_cross_down {f : ℕ → ℕ} {x : ℕ} :
    ∀ {i : ℕ}, 1 ≤ i → f i ≤ x → x ≤ f 0 → ∃ m < i, f (m + 1) ≤ x ∧ x ≤ f m
  | 0, h, _, _ => absurd h (by omega)
  | i + 1, _, hi, h0 => by
    by_cases hx : x ≤ f i
    · exact ⟨i, by omega, hi, hx⟩
    · rcases Nat.eq_zero_or_pos i with rfl | hpos
      · exact absurd h0 hx
      · obtain ⟨m, hm, h⟩ := exists_cross_down (f := f) hpos (by omega) h0
        exact ⟨m, by omega, h⟩

private theorem exists_cross_up {g : ℕ → ℕ} {x : ℕ} :
    ∀ {i : ℕ}, 1 ≤ i → g 0 ≤ x → x ≤ g i → ∃ m < i, g m ≤ x ∧ x ≤ g (m + 1)
  | 0, h, _, _ => absurd h (by omega)
  | i + 1, _, h0, hi => by
    by_cases hx : g i ≤ x
    · exact ⟨i, by omega, hx, hi⟩
    · rcases Nat.eq_zero_or_pos i with rfl | hpos
      · exact absurd h0 hx
      · obtain ⟨m, hm, h⟩ := exists_cross_up (g := g) hpos h0 (by omega)
        exact ⟨m, by omega, h⟩

-- A job far from the hub served in the first round lies between the hub visits around its trip.
private theorem slot_down {f P : ℕ → ℕ} {S L D τ i n : ℕ}
    (hP : ∀ m < n, P m = P (m + 1) + 2 * ((m + 1) * L))
    (hf : ∀ m ≤ n, P m ≤ f m ∧ f m ≤ P m + S) (hSL : S < L) (hi : i < n)
    (hD : (i + 1) * L ≤ D) (hτ : P (i + 1) ≤ τ) (hτ0 : τ ≤ f 0)
    (hlip : ∀ m ≤ n, D ≤ Nat.dist τ (f m)) : f (i + 1) + 2 * D ≤ f i := by
  have hL : L ≤ (i + 1) * L := Nat.le_mul_of_pos_left L (by omega)
  have h1 : f (i + 1) ≤ τ := by
    by_contra h
    have e := hlip (i + 1) hi
    rw [Nat.dist_eq_sub_of_le (show τ ≤ f (i + 1) by omega)] at e
    have := hf (i + 1) hi
    omega
  have h2 : τ ≤ f i := by
    by_contra h
    rcases Nat.eq_zero_or_pos i with rfl | hpos
    · exact h hτ0
    obtain ⟨m, hm, hm1, hm2⟩ := exists_cross_down (f := f) hpos (by omega) hτ0
    have e1 := hlip (m + 1) (by omega)
    have e2 := hlip m (by omega)
    rw [Nat.dist_comm, Nat.dist_eq_sub_of_le hm1] at e1
    rw [Nat.dist_eq_sub_of_le hm2] at e2
    have w1 := hf (m + 1) (by omega)
    have w2 := hf m (by omega)
    have hPm := hP m (by omega)
    have hmi : (m + 1) * L + L ≤ (i + 1) * L := by
      have := Nat.mul_le_mul_right L (show m + 2 ≤ i + 1 by omega)
      linarith
    omega
  have e1 := hlip (i + 1) hi
  have e2 := hlip i (by omega)
  rw [Nat.dist_comm, Nat.dist_eq_sub_of_le h1] at e1
  rw [Nat.dist_eq_sub_of_le h2] at e2
  omega

-- The turning point of a trip of the first round lies between the hub visits around it.
private theorem turn_down {f P : ℕ → ℕ} {S L μ i n : ℕ}
    (hP : ∀ m < n, P m = P (m + 1) + 2 * ((m + 1) * L))
    (hf : ∀ m ≤ n, P m ≤ f m ∧ f m ≤ P m + S) (hSL : S < L) (hi : i < n)
    (hμ : P (i + 1) + (i + 1) * L ≤ μ ∧ μ ≤ P (i + 1) + (i + 1) * L + S)
    (hlip : ∀ m ≤ n, (i + 1) * L ≤ Nat.dist μ (f m)) : f (i + 1) + 2 * ((i + 1) * L) ≤ f i := by
  have hL : L ≤ (i + 1) * L := Nat.le_mul_of_pos_left L (by omega)
  have w1 := hf (i + 1) hi
  have w2 := hf i (by omega)
  have hPi := hP i hi
  have e1 := hlip (i + 1) hi
  have e2 := hlip i (by omega)
  rw [Nat.dist_comm, Nat.dist_eq_sub_of_le (show f (i + 1) ≤ μ by omega)] at e1
  rw [Nat.dist_eq_sub_of_le (show μ ≤ f i by omega)] at e2
  omega

-- A job far from the hub served in the second round lies between the hub visits around its trip.
private theorem slot_up {g Q : ℕ → ℕ} {S L D τ i n : ℕ}
    (hQ : ∀ m < n, Q (m + 1) = Q m + 2 * ((m + 1) * L))
    (hg : ∀ m ≤ n, Q m ≤ g m ∧ g m ≤ Q m + S) (hSL : S < L) (hi : i < n)
    (hD : (i + 1) * L ≤ D) (hτ : τ ≤ Q (i + 1) + S) (hτ0 : g 0 ≤ τ)
    (hlip : ∀ m ≤ n, D ≤ Nat.dist τ (g m)) : g i + 2 * D ≤ g (i + 1) := by
  have hL : L ≤ (i + 1) * L := Nat.le_mul_of_pos_left L (by omega)
  have h1 : τ ≤ g (i + 1) := by
    by_contra h
    have e := hlip (i + 1) hi
    rw [Nat.dist_comm, Nat.dist_eq_sub_of_le (show g (i + 1) ≤ τ by omega)] at e
    have := hg (i + 1) hi
    omega
  have h2 : g i ≤ τ := by
    by_contra h
    rcases Nat.eq_zero_or_pos i with rfl | hpos
    · exact h hτ0
    obtain ⟨m, hm, hm1, hm2⟩ := exists_cross_up (g := g) hpos hτ0 (by omega)
    have e1 := hlip m (by omega)
    have e2 := hlip (m + 1) (by omega)
    rw [Nat.dist_comm, Nat.dist_eq_sub_of_le hm1] at e1
    rw [Nat.dist_eq_sub_of_le hm2] at e2
    have w1 := hg (m + 1) (by omega)
    have w2 := hg m (by omega)
    have hQm := hQ m (by omega)
    have hmi : (m + 1) * L + L ≤ (i + 1) * L := by
      have := Nat.mul_le_mul_right L (show m + 2 ≤ i + 1 by omega)
      linarith
    omega
  have e1 := hlip i (by omega)
  have e2 := hlip (i + 1) hi
  rw [Nat.dist_comm, Nat.dist_eq_sub_of_le h2] at e1
  rw [Nat.dist_eq_sub_of_le h1] at e2
  omega

-- The turning point of a trip of the second round lies between the hub visits around it.
private theorem turn_up {g Q : ℕ → ℕ} {S L μ i n : ℕ}
    (hQ : ∀ m < n, Q (m + 1) = Q m + 2 * ((m + 1) * L))
    (hg : ∀ m ≤ n, Q m ≤ g m ∧ g m ≤ Q m + S) (hSL : S < L) (hi : i < n)
    (hμ : Q i + (i + 1) * L ≤ μ ∧ μ ≤ Q i + (i + 1) * L + S)
    (hlip : ∀ m ≤ n, (i + 1) * L ≤ Nat.dist μ (g m)) : g i + 2 * ((i + 1) * L) ≤ g (i + 1) := by
  have hL : L ≤ (i + 1) * L := Nat.le_mul_of_pos_left L (by omega)
  have w1 := hg (i + 1) hi
  have w2 := hg i (by omega)
  have hQi := hQ i hi
  have e1 := hlip i (by omega)
  have e2 := hlip (i + 1) hi
  rw [Nat.dist_comm, Nat.dist_eq_sub_of_le (show g i ≤ μ by omega)] at e1
  rw [Nat.dist_eq_sub_of_le (show μ ≤ g (i + 1) by omega)] at e2
  omega

private theorem telescope_down {f b : ℕ → ℕ} {n : ℕ} (h : ∀ m < n, f (m + 1) + b m ≤ f m) :
    ∀ k ≤ n, f k + ∑ m ∈ Finset.range k, b m ≤ f 0
  | 0, _ => by simp
  | k + 1, hk => by
    have := telescope_down h k (by omega)
    have := h k (by omega)
    rw [Finset.sum_range_succ]
    omega

private theorem telescope_up {g b : ℕ → ℕ} {n : ℕ} (h : ∀ m < n, g m + b m ≤ g (m + 1)) :
    ∀ k ≤ n, g 0 + ∑ m ∈ Finset.range k, b m ≤ g k
  | 0, _ => by simp
  | k + 1, hk => by
    have := telescope_up h k (by omega)
    have := h k (by omega)
    rw [Finset.sum_range_succ]
    omega

private theorem sum_turns (L n : ℕ) :
    ∑ m ∈ Finset.range n, 2 * ((m + 1) * L) = L * (n * (n + 1)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    ring

private theorem sum_eq_sum_getD : ∀ a : List ℕ,
    a.sum = ∑ i ∈ Finset.range a.length, a.getD i 0
  | [] => by simp
  | x :: a => by
    rw [List.sum_cons, sum_eq_sum_getD a, List.length_cons, Finset.sum_range_succ']
    simp [add_comm]

private theorem sum_filter_zipIdx (P : ℕ → Prop) [DecidablePred P] : ∀ (a : List ℕ) (k : ℕ),
    (((a.zipIdx k).filter fun p => decide (P p.2)).map Prod.fst).sum =
      ∑ i ∈ Finset.range a.length, if P (k + i) then a.getD i 0 else 0
  | [], _ => by simp
  | x :: a, k => by
    have ih := sum_filter_zipIdx P a (k + 1)
    have hs : ∀ i ∈ Finset.range a.length,
        (if P (k + (i + 1)) then (x :: a).getD (i + 1) 0 else 0) =
          if P (k + 1 + i) then a.getD i 0 else 0 := by
      intro i _
      rw [show k + (i + 1) = k + 1 + i by omega, List.getD_cons_succ]
    rw [List.zipIdx_cons, List.length_cons, Finset.sum_range_succ', Finset.sum_congr rfl hs, ← ih]
    by_cases hk : P k
    · simp [hk, add_comm]
    · simp [hk]

/-! ### The converse: a feasible tour splits the numbers -/

private theorem loc_m1 (a : List ℕ) {i : ℕ} (hi : i < a.length) :
    location (gadget a) i = (i + 1) * (a.sum + 1) := by
  simp only [location, gadget, job_m1 a hi, m1Job]
  rfl

private theorem loc_h1 (a : List ℕ) {i : ℕ} (hi : i < a.length) :
    location (gadget a) (a.length + i) = 0 := by
  simp only [location, gadget, job_h1 a hi, h1Job]

private theorem loc_m2 (a : List ℕ) {i : ℕ} (hi : i < a.length) :
    location (gadget a) (2 * a.length + i) = (i + 1) * (a.sum + 1) := by
  simp only [location, gadget, job_m2 a hi, m2Job]
  rfl

private theorem loc_h2 (a : List ℕ) {i : ℕ} (hi : i < a.length) :
    location (gadget a) (3 * a.length + i) = 0 := by
  simp only [location, gadget, job_h2 a hi, h2Job]

private theorem loc_item (a : List ℕ) {i : ℕ} (hi : i < a.length) :
    location (gadget a) (4 * a.length + i) = (i + 1) * (a.sum + 1) + a.getD i 0 := by
  simp only [location, gadget, job_item a hi, itemJob]
  rfl

private theorem loc_reset (a : List ℕ) : location (gadget a) (5 * a.length) = 0 := by
  simp only [location, gadget, job_reset a, resetJob]

-- The time windows of the jobs, for a schedule that respects them.
private abbrev Windows (a : List ℕ) (t : ℕ → ℕ) : Prop :=
  ∀ k < numJobs (gadget a), release (gadget a) k ≤ t k ∧ t k ≤ deadline (gadget a) k

private theorem win_m1 {a : List ℕ} {t : ℕ → ℕ} (hw : Windows a t) {i : ℕ} (hi : i < a.length) :
    p1 (ctx a) (i + 1) + (i + 1) * (a.sum + 1) ≤ t i ∧
      t i ≤ p1 (ctx a) (i + 1) + (i + 1) * (a.sum + 1) + a.sum := by
  have h := hw i (by rw [numJobs_gadget]; omega)
  simp only [release, deadline, gadget, job_m1 a hi, m1Job] at h
  exact h

private theorem win_h1 {a : List ℕ} {t : ℕ → ℕ} (hw : Windows a t) {i : ℕ} (hi : i < a.length) :
    p1 (ctx a) (i + 1) ≤ t (a.length + i) ∧ t (a.length + i) ≤ p1 (ctx a) (i + 1) + a.sum := by
  have h := hw (a.length + i) (by rw [numJobs_gadget]; omega)
  simp only [release, deadline, gadget, job_h1 a hi, h1Job] at h
  exact h

private theorem win_m2 {a : List ℕ} {t : ℕ → ℕ} (hw : Windows a t) {i : ℕ} (hi : i < a.length) :
    p2 (ctx a) (i + 1) + (i + 1) * (a.sum + 1) ≤ t (2 * a.length + i) ∧
      t (2 * a.length + i) ≤ p2 (ctx a) (i + 1) + (i + 1) * (a.sum + 1) + a.sum := by
  have h := hw (2 * a.length + i) (by rw [numJobs_gadget]; omega)
  simp only [release, deadline, gadget, job_m2 a hi, m2Job] at h
  exact h

private theorem win_h2 {a : List ℕ} {t : ℕ → ℕ} (hw : Windows a t) {i : ℕ} (hi : i < a.length) :
    p2 (ctx a) (i + 2) ≤ t (3 * a.length + i) ∧
      t (3 * a.length + i) ≤ p2 (ctx a) (i + 2) + a.sum := by
  have h := hw (3 * a.length + i) (by rw [numJobs_gadget]; omega)
  simp only [release, deadline, gadget, job_h2 a hi, h2Job] at h
  exact h

private theorem win_item {a : List ℕ} {t : ℕ → ℕ} (hw : Windows a t) {i : ℕ}
    (hi : i < a.length) :
    p1 (ctx a) (i + 1) ≤ t (4 * a.length + i) ∧
      t (4 * a.length + i) ≤ p2 (ctx a) (i + 2) + a.sum := by
  have h := hw (4 * a.length + i) (by rw [numJobs_gadget]; omega)
  simp only [release, deadline, gadget, job_item a hi, itemJob] at h
  exact h

private theorem win_reset {a : List ℕ} {t : ℕ → ℕ} (hw : Windows a t) :
    t (5 * a.length) = resetTime (ctx a) := by
  have h := hw (5 * a.length) (by rw [numJobs_gadget]; omega)
  simp only [release, deadline, gadget, job_reset a, resetJob] at h
  omega

-- The 1-Lipschitz property of a schedule, between any two jobs.
private abbrev Lipschitz (a : List ℕ) (t : ℕ → ℕ) : Prop :=
  ∀ p < numJobs (gadget a), ∀ q < numJobs (gadget a),
    Nat.dist (location (gadget a) p) (location (gadget a) q) ≤ Nat.dist (t p) (t q)

private theorem partitionFeasible_of_schedule {a : List ℕ} {t : ℕ → ℕ} (hw : Windows a t)
    (hl : Lipschitz a t) : PartitionFeasible a := by
  set n := a.length with hn
  set S := a.sum with hS
  set L := a.sum + 1 with hL
  have hSL : S < L := by omega
  have hN : numJobs (gadget a) = 5 * n + 1 := numJobs_gadget a
  set T := resetTime (ctx a) with hT
  have hTR : t (5 * n) = T := win_reset hw
  have hT' : T = L * (n * (n + 1)) + S := rfl
  -- hub visits of the two rounds
  let f : ℕ → ℕ := fun m => if m = 0 then t (5 * n) else t (n + (m - 1))
  let g : ℕ → ℕ := fun m => if m = 0 then t (5 * n) else t (3 * n + (m - 1))
  let P : ℕ → ℕ := fun m => p1 (ctx a) m
  let Q : ℕ → ℕ := fun m => p2 (ctx a) (m + 1)
  have hP : ∀ m < n, P m = P (m + 1) + 2 * ((m + 1) * L) := fun m hm =>
    p1_succ (ctx a) (show m + 1 ≤ (ctx a).1 by simp only [ctx]; omega)
  have hQ : ∀ m < n, Q (m + 1) = Q m + 2 * ((m + 1) * L) := fun m _ => p2_succ (ctx a) (m + 1)
  have hP0 : T = P 0 + S := resetTime_eq (ctx a)
  have hQ0 : Q 0 = T := p2_one (ctx a)
  have hf : ∀ m ≤ n, P m ≤ f m ∧ f m ≤ P m + S := by
    intro m hm
    rcases Nat.eq_zero_or_pos m with rfl | hpos
    · simp only [f, ↓reduceIte, hTR]
      omega
    · have h := win_h1 hw (i := m - 1) (by omega)
      simp only [f, show m ≠ 0 by omega, ↓reduceIte, show m - 1 + 1 = m by omega] at h ⊢
      exact h
  have hg : ∀ m ≤ n, Q m ≤ g m ∧ g m ≤ Q m + S := by
    intro m hm
    rcases Nat.eq_zero_or_pos m with rfl | hpos
    · simp only [g, ↓reduceIte, hTR]
      omega
    · have h := win_h2 hw (i := m - 1) (by omega)
      simp only [g, Q, show m ≠ 0 by omega, ↓reduceIte, show m - 1 + 2 = m + 1 by omega] at h ⊢
      exact h
  -- distances to the hub
  have hubf : ∀ m ≤ n, ∃ k < numJobs (gadget a), location (gadget a) k = 0 ∧ t k = f m := by
    intro m hm
    rcases Nat.eq_zero_or_pos m with rfl | hpos
    · exact ⟨5 * n, by omega, loc_reset a, by simp [f]⟩
    · exact ⟨n + (m - 1), by omega, loc_h1 a (by omega), by simp [f, show m ≠ 0 by omega]⟩
  have hubg : ∀ m ≤ n, ∃ k < numJobs (gadget a), location (gadget a) k = 0 ∧ t k = g m := by
    intro m hm
    rcases Nat.eq_zero_or_pos m with rfl | hpos
    · exact ⟨5 * n, by omega, loc_reset a, by simp [g]⟩
    · exact ⟨3 * n + (m - 1), by omega, loc_h2 a (by omega), by simp [g, show m ≠ 0 by omega]⟩
  have far : ∀ (k : ℕ) (hk : k < numJobs (gadget a)) (x : ℕ),
      location (gadget a) k = x → ∀ (h : ℕ → ℕ), (∀ m ≤ n, ∃ j < numJobs (gadget a),
        location (gadget a) j = 0 ∧ t j = h m) → ∀ m ≤ n, x ≤ Nat.dist (t k) (h m) := by
    intro k hk x hx h hh m hm
    obtain ⟨j, hj, hj0, hjt⟩ := hh m hm
    have := hl k hk j hj
    rwa [hx, hj0, Nat.dist_zero_right, hjt] at this
  -- the round in which each number is served
  let e1 : ℕ → ℕ := fun i => if t (4 * n + i) ≤ T then 2 * a.getD i 0 else 0
  let e2 : ℕ → ℕ := fun i => if t (4 * n + i) ≤ T then 0 else 2 * a.getD i 0
  have step1 : ∀ i < n, f (i + 1) + (2 * ((i + 1) * L) + e1 i) ≤ f i := by
    intro i hi
    by_cases hτ : t (4 * n + i) ≤ T
    · have hτw := win_item hw hi
      have h := slot_down (D := (i + 1) * L + a.getD i 0) hP hf hSL hi (by omega) hτw.1
        (by simp only [f, ↓reduceIte, hTR]; exact hτ)
        (far (4 * n + i) (by omega) _ (loc_item a hi) f hubf)
      simp only [e1, hτ, ↓reduceIte]
      omega
    · have h := turn_down hP hf hSL hi (win_m1 hw hi) (far i (by omega) _ (loc_m1 a hi) f hubf)
      simp only [e1, hτ, ↓reduceIte]
      omega
  have step2 : ∀ i < n, g i + (2 * ((i + 1) * L) + e2 i) ≤ g (i + 1) := by
    intro i hi
    by_cases hτ : t (4 * n + i) ≤ T
    · have h := turn_up (μ := t (2 * n + i)) hQ hg hSL hi (win_m2 hw hi)
        (far (2 * n + i) (by omega) _ (loc_m2 a hi) g hubg)
      simp only [e2, hτ, ↓reduceIte]
      omega
    · have hτw := win_item hw hi
      have h := slot_up (D := (i + 1) * L + a.getD i 0) hQ hg hSL hi (by omega) hτw.2
        (by simp only [g, ↓reduceIte, hTR]; exact le_of_lt (not_le.mp hτ))
        (far (4 * n + i) (by omega) _ (loc_item a hi) g hubg)
      simp only [e2, hτ, ↓reduceIte]
      omega
  have t1 := telescope_down step1 n le_rfl
  have t2 := telescope_up step2 n le_rfl
  rw [Finset.sum_add_distrib, sum_turns] at t1 t2
  have hf0 : f 0 = T := by simp [f, hTR]
  have hg0 : g 0 = T := by simp [g, hTR]
  have hgn := (hg n le_rfl).2
  have hQn : Q n = T + L * ((n + 1) * n) := by
    simp only [Q, p2, show n + 1 - 1 = n by omega]
    rfl
  have hsum : ∑ i ∈ Finset.range n, e1 i + ∑ i ∈ Finset.range n, e2 i = 2 * S := by
    rw [← Finset.sum_add_distrib, hS, sum_eq_sum_getD a, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hτ : t (4 * n + i) ≤ T
    · simp only [e1, e2, hτ, ↓reduceIte, add_zero]
    · simp only [e1, e2, hτ, ↓reduceIte, zero_add]
  have hcomm : L * ((n + 1) * n) = L * (n * (n + 1)) := by ring
  have h1 : ∑ i ∈ Finset.range n, e1 i = S := by omega
  refine ⟨((a.zipIdx).filter fun p => decide (t (4 * n + p.2) ≤ T)).map Prod.fst, ?_, ?_⟩
  · have hsub := ((List.filter_sublist (l := a.zipIdx)
      (p := fun p => decide (t (4 * n + p.2) ≤ T)))).map Prod.fst
    rwa [List.zipIdx_map_fst] at hsub
  · rw [show a.zipIdx = a.zipIdx 0 from rfl, sum_filter_zipIdx (fun i => t (4 * n + i) ≤ T) a 0]
    rw [← hS, ← h1, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hτ : t (4 * n + i) ≤ T
    · simp only [e1, hτ, ↓reduceIte, zero_add]
      ring
    · simp only [e1, hτ, ↓reduceIte, zero_add, zero_mul]

/-! ### The forward direction: a split of the numbers gives a tour -/

private theorem exists_mask_of_sublist {s a : List ℕ} (h : s.Sublist a) :
    ∃ c : ℕ → Bool, ∑ i ∈ Finset.range a.length, (if c i then a.getD i 0 else 0) = s.sum := by
  induction h with
  | slnil => exact ⟨fun _ => false, by simp⟩
  | cons x _ ih =>
    obtain ⟨c, hc⟩ := ih
    refine ⟨fun i => if i = 0 then false else c (i - 1), ?_⟩
    rw [List.length_cons, Finset.sum_range_succ']
    simpa using hc
  | cons_cons x _ ih =>
    obtain ⟨c, hc⟩ := ih
    refine ⟨fun i => if i = 0 then true else c (i - 1), ?_⟩
    rw [List.length_cons, Finset.sum_range_succ']
    simp only [Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel, List.getD_cons_succ,
      List.getD_cons_zero, List.sum_cons]
    rw [hc, add_comm]

private theorem isChain_flatMap_range {R : ℕ → ℕ → Prop} (B : ℕ → List ℕ) (M : ℕ)
    (hB : ∀ l < M, B l ≠ []) (hin : ∀ l < M, (B l).IsChain R)
    (hjoin : ∀ l, l + 1 < M → ∀ x ∈ (B l).getLast?, ∀ y ∈ (B (l + 1)).head?, R x y) :
    ∀ m ≤ M, ((List.range' 0 m).flatMap B).IsChain R ∧
      (m < M → ∀ x ∈ ((List.range' 0 m).flatMap B).getLast?, ∀ y ∈ (B m).head?, R x y)
  | 0, _ => by simp
  | m + 1, hm => by
    obtain ⟨ih, hj⟩ := isChain_flatMap_range B M hB hin hjoin m (by omega)
    rw [List.range'_concat, List.flatMap_append, List.flatMap_singleton,
      show 0 + 1 * m = m by omega]
    refine ⟨List.IsChain.append ih (hin m (by omega)) (hj (by omega)), fun hm' x hx y hy => ?_⟩
    rw [List.getLast?_append_of_ne_nil _ (hB m (by omega))] at hx
    exact hjoin m hm' x hx y hy

private theorem zip_tail_of_isChain {α : Type*} {R : α → α → Prop} :
    ∀ l : List α, l.IsChain R → ∀ p ∈ l.zip l.tail, R p.1 p.2
  | [], _ => by simp
  | [_], _ => by simp
  | a :: b :: l, h => by
    intro p hp
    simp only [List.tail_cons, List.zip_cons_cons, List.mem_cons] at hp
    rcases hp with rfl | hp
    · exact (List.isChain_cons_cons.mp h).1
    · exact zip_tail_of_isChain (b :: l) (List.isChain_cons_cons.mp h).2 p hp

private theorem feasible_of_partitionFeasible {a : List ℕ} (h : PartitionFeasible a) :
    TspReleaseDeadlinesOnLineFeasible (gadget a) := by
  obtain ⟨s, hs, hsum⟩ := h
  obtain ⟨c, hc⟩ := exists_mask_of_sublist hs
  set n := a.length with hn
  set S := a.sum with hS
  set L := a.sum + 1 with hL
  have hN : numJobs (gadget a) = 5 * n + 1 := numJobs_gadget a
  set T := resetTime (ctx a) with hT
  let e1 : ℕ → ℕ := fun k => if c k then 2 * a.getD k 0 else 0
  let e2 : ℕ → ℕ := fun k => if c k then 0 else 2 * a.getD k 0
  have he1 : ∑ k ∈ Finset.range n, e1 k = S := by
    have : ∑ k ∈ Finset.range n, e1 k = 2 * s.sum := by
      rw [← hc, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      by_cases hk : c k
      · simp only [e1, hk, ↓reduceIte]
      · simp only [e1, hk, Bool.false_eq_true, ↓reduceIte, mul_zero]
    omega
  have he12 : ∑ k ∈ Finset.range n, e1 k + ∑ k ∈ Finset.range n, e2 k = 2 * S := by
    rw [← Finset.sum_add_distrib, hS, sum_eq_sum_getD a, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    by_cases hk : c k
    · simp only [e1, e2, hk, ↓reduceIte, add_zero]
    · simp only [e1, e2, hk, Bool.false_eq_true, ↓reduceIte, zero_add]
  have he2 : ∑ k ∈ Finset.range n, e2 k = S := by omega
  have he1t : ∀ k, c k = true → e1 k = 2 * a.getD k 0 := fun k hk => by simp [e1, hk]
  have he1f : ∀ k, c k = false → e1 k = 0 := fun k hk => by simp [e1, hk]
  have he2t : ∀ k, c k = true → e2 k = 0 := fun k hk => by simp [e2, hk]
  have he2f : ∀ k, c k = false → e2 k = 2 * a.getD k 0 := fun k hk => by simp [e2, hk]
  -- the delays before the trips of the two rounds
  let d1 : ℕ → ℕ := fun m => ∑ k ∈ Finset.Ico m n, e1 k
  let d2 : ℕ → ℕ := fun m => ∑ k ∈ Finset.range m, e2 k
  have hd1 : ∀ i < n, d1 i = e1 i + d1 (i + 1) := fun i hi =>
    Finset.sum_eq_sum_Ico_succ_bot hi e1
  have hd10 : d1 0 = S := by simp only [d1, ← Finset.range_eq_Ico, he1]
  have hd1S : ∀ m, d1 m ≤ S := fun m => by
    rw [← hd10]
    exact Finset.sum_le_sum_of_subset (Finset.Ico_subset_Ico_left (Nat.zero_le m))
  have hd2 : ∀ i, d2 (i + 1) = d2 i + e2 i := fun i => Finset.sum_range_succ e2 i
  have hd2S : ∀ m ≤ n, d2 m ≤ S := fun m hm => by
    rw [← he2]
    exact Finset.sum_le_sum_of_subset (Finset.range_subset_range.mpr hm)
  have hd20 : d2 0 = 0 := Finset.sum_range_zero e2
  have hp1 : ∀ i < n, p1 (ctx a) i = p1 (ctx a) (i + 1) + 2 * ((i + 1) * L) := fun i hi =>
    p1_succ (ctx a) (show i + 1 ≤ (ctx a).1 by simp only [ctx]; omega)
  have hp2 : ∀ i, p2 (ctx a) (i + 1) = p2 (ctx a) i + 2 * (i * L) := fun i => p2_succ (ctx a) i
  have hp10 : T = p1 (ctx a) 0 + S := resetTime_eq (ctx a)
  have hp21 : p2 (ctx a) 1 = T := p2_one (ctx a)
  have hp1le : ∀ m, p1 (ctx a) m ≤ p1 (ctx a) 0 := fun m => by
    simp only [p1]
    exact Nat.mul_le_mul_left _ (Nat.sub_le_sub_left (Nat.zero_le _) _)
  have hp2ge : ∀ m, T ≤ p2 (ctx a) m := fun m => by simp only [p2]; omega
  -- positions and windows, in the local notation
  have l_m1 : ∀ i < n, location (gadget a) i = (i + 1) * L := fun i hi => loc_m1 a hi
  have l_h1 : ∀ i < n, location (gadget a) (n + i) = 0 := fun i hi => loc_h1 a hi
  have l_m2 : ∀ i < n, location (gadget a) (2 * n + i) = (i + 1) * L := fun i hi => loc_m2 a hi
  have l_h2 : ∀ i < n, location (gadget a) (3 * n + i) = 0 := fun i hi => loc_h2 a hi
  have l_it : ∀ i < n, location (gadget a) (4 * n + i) = (i + 1) * L + a.getD i 0 :=
    fun i hi => loc_item a hi
  have l_r : location (gadget a) (5 * n) = 0 := loc_reset a
  have r_m1 : ∀ i < n, release (gadget a) i = p1 (ctx a) (i + 1) + (i + 1) * L ∧
      deadline (gadget a) i = p1 (ctx a) (i + 1) + (i + 1) * L + S := fun i hi => by
    simp only [release, deadline, gadget, job_m1 a hi, m1Job]
    exact ⟨rfl, rfl⟩
  have r_h1 : ∀ i < n, release (gadget a) (n + i) = p1 (ctx a) (i + 1) ∧
      deadline (gadget a) (n + i) = p1 (ctx a) (i + 1) + S := fun i hi => by
    simp only [hn, release, deadline, gadget, job_h1 a hi, h1Job]
    exact ⟨trivial, rfl⟩
  have r_m2 : ∀ i < n, release (gadget a) (2 * n + i) = p2 (ctx a) (i + 1) + (i + 1) * L ∧
      deadline (gadget a) (2 * n + i) = p2 (ctx a) (i + 1) + (i + 1) * L + S := fun i hi => by
    simp only [hn, release, deadline, gadget, job_m2 a hi, m2Job]
    exact ⟨rfl, rfl⟩
  have r_h2 : ∀ i < n, release (gadget a) (3 * n + i) = p2 (ctx a) (i + 2) ∧
      deadline (gadget a) (3 * n + i) = p2 (ctx a) (i + 2) + S := fun i hi => by
    simp only [hn, release, deadline, gadget, job_h2 a hi, h2Job]
    exact ⟨trivial, rfl⟩
  have r_it : ∀ i < n, release (gadget a) (4 * n + i) = p1 (ctx a) (i + 1) ∧
      deadline (gadget a) (4 * n + i) = p2 (ctx a) (i + 2) + S := fun i hi => by
    simp only [hn, release, deadline, gadget, job_item a hi, itemJob]
    exact ⟨trivial, rfl⟩
  have r_r : release (gadget a) (5 * n) = T ∧ deadline (gadget a) (5 * n) = T := by
    simp only [hn, release, deadline, gadget, job_reset a, resetJob]
    exact ⟨rfl, rfl⟩
  -- the schedule
  let t : ℕ → ℕ := fun k =>
    if k < n then p1 (ctx a) (k + 1) + (k + 1) * L + d1 (k + 1)
    else if k < 2 * n then p1 (ctx a) (k - n + 1) + d1 (k - n + 1)
    else if k < 3 * n then p2 (ctx a) (k - 2 * n + 1) + (k - 2 * n + 1) * L + d2 (k - 2 * n)
    else if k < 4 * n then p2 (ctx a) (k - 3 * n + 2) + d2 (k - 3 * n + 1)
    else if k < 5 * n then
      (if c (k - 4 * n) then
        p1 (ctx a) (k - 4 * n + 1) + (k - 4 * n + 1) * L + a.getD (k - 4 * n) 0 +
          d1 (k - 4 * n + 1)
      else p2 (ctx a) (k - 4 * n + 1) + (k - 4 * n + 1) * L + a.getD (k - 4 * n) 0 +
          d2 (k - 4 * n))
    else T
  have t_m1 : ∀ i < n, t i = p1 (ctx a) (i + 1) + (i + 1) * L + d1 (i + 1) := fun i hi => by
    simp only [t, hi, ↓reduceIte]
  have t_h1 : ∀ i < n, t (n + i) = p1 (ctx a) (i + 1) + d1 (i + 1) := fun i hi => by
    simp only [t, show ¬ n + i < n by omega, show n + i < 2 * n by omega, ↓reduceIte,
      Nat.add_sub_cancel_left]
  have t_m2 : ∀ i < n, t (2 * n + i) = p2 (ctx a) (i + 1) + (i + 1) * L + d2 i := fun i hi => by
    simp only [t, show ¬ 2 * n + i < n by omega, show ¬ 2 * n + i < 2 * n by omega,
      show 2 * n + i < 3 * n by omega, ↓reduceIte, Nat.add_sub_cancel_left]
  have t_h2 : ∀ i < n, t (3 * n + i) = p2 (ctx a) (i + 2) + d2 (i + 1) := fun i hi => by
    simp only [t, show ¬ 3 * n + i < n by omega, show ¬ 3 * n + i < 2 * n by omega,
      show ¬ 3 * n + i < 3 * n by omega, show 3 * n + i < 4 * n by omega, ↓reduceIte,
      Nat.add_sub_cancel_left]
  have t_it1 : ∀ i < n, c i = true → t (4 * n + i) =
      p1 (ctx a) (i + 1) + (i + 1) * L + a.getD i 0 + d1 (i + 1) := fun i hi hci => by
    simp only [t, show ¬ 4 * n + i < n by omega, show ¬ 4 * n + i < 2 * n by omega,
      show ¬ 4 * n + i < 3 * n by omega, show ¬ 4 * n + i < 4 * n by omega,
      show 4 * n + i < 5 * n by omega, ↓reduceIte, Nat.add_sub_cancel_left, hci]
  have t_it2 : ∀ i < n, c i = false → t (4 * n + i) =
      p2 (ctx a) (i + 1) + (i + 1) * L + a.getD i 0 + d2 i := fun i hi hci => by
    simp only [t, show ¬ 4 * n + i < n by omega, show ¬ 4 * n + i < 2 * n by omega,
      show ¬ 4 * n + i < 3 * n by omega, show ¬ 4 * n + i < 4 * n by omega,
      show 4 * n + i < 5 * n by omega, ↓reduceIte, Nat.add_sub_cancel_left, hci,
      Bool.false_eq_true]
  have t_r : t (5 * n) = T := by
    rcases Nat.eq_zero_or_pos n with h0 | hpos
    · simp [t, h0]
    · simp only [t, show ¬ 5 * n < n by omega, show ¬ 5 * n < 2 * n by omega,
        show ¬ 5 * n < 3 * n by omega, show ¬ 5 * n < 4 * n by omega,
        show ¬ 5 * n < 5 * n by omega, ↓reduceIte]
  -- the order: the trips of the first round, the job between the rounds, the second round
  let blk : ℕ → List ℕ := fun l =>
    if l < n then
      [n + (n - 1 - l), n - 1 - l] ++ (if c (n - 1 - l) then [4 * n + (n - 1 - l)] else [])
    else if l = n then [5 * n]
    else [2 * n + (l - n - 1)] ++ (if c (l - n - 1) then [] else [4 * n + (l - n - 1)]) ++
      [3 * n + (l - n - 1)]
  let order := (List.range' 0 (2 * n + 1)).flatMap blk
  -- the label of the block of each job
  let pos : ℕ → ℕ := fun k =>
    if k < n then n - 1 - k
    else if k < 2 * n then n - 1 - (k - n)
    else if k < 3 * n then n + 1 + (k - 2 * n)
    else if k < 4 * n then n + 1 + (k - 3 * n)
    else if k < 5 * n then (if c (k - 4 * n) then n - 1 - (k - 4 * n) else n + 1 + (k - 4 * n))
    else n
  have pos_m1 : ∀ i < n, pos i = n - 1 - i := fun i hi => by simp only [pos, hi, ↓reduceIte]
  have pos_h1 : ∀ i < n, pos (n + i) = n - 1 - i := fun i hi => by
    simp only [pos, show ¬ n + i < n by omega, show n + i < 2 * n by omega, ↓reduceIte,
      Nat.add_sub_cancel_left]
  have pos_m2 : ∀ i < n, pos (2 * n + i) = n + 1 + i := fun i hi => by
    simp only [pos, show ¬ 2 * n + i < n by omega, show ¬ 2 * n + i < 2 * n by omega,
      show 2 * n + i < 3 * n by omega, ↓reduceIte, Nat.add_sub_cancel_left]
  have pos_h2 : ∀ i < n, pos (3 * n + i) = n + 1 + i := fun i hi => by
    simp only [pos, show ¬ 3 * n + i < n by omega, show ¬ 3 * n + i < 2 * n by omega,
      show ¬ 3 * n + i < 3 * n by omega, show 3 * n + i < 4 * n by omega, ↓reduceIte,
      Nat.add_sub_cancel_left]
  have pos_it : ∀ i < n, pos (4 * n + i) = if c i then n - 1 - i else n + 1 + i := fun i hi => by
    simp only [pos, show ¬ 4 * n + i < n by omega, show ¬ 4 * n + i < 2 * n by omega,
      show ¬ 4 * n + i < 3 * n by omega, show ¬ 4 * n + i < 4 * n by omega,
      show 4 * n + i < 5 * n by omega, ↓reduceIte, Nat.add_sub_cancel_left]
  have pos_r : pos (5 * n) = n := by
    rcases Nat.eq_zero_or_pos n with h0 | hpos
    · simp [pos, h0]
    · simp only [pos, show ¬ 5 * n < n by omega, show ¬ 5 * n < 2 * n by omega,
        show ¬ 5 * n < 3 * n by omega, show ¬ 5 * n < 4 * n by omega,
        show ¬ 5 * n < 5 * n by omega, ↓reduceIte]
  -- the jobs of each block
  have blk1 : ∀ l < n, blk l = [n + (n - 1 - l), n - 1 - l] ++
      (if c (n - 1 - l) then [4 * n + (n - 1 - l)] else []) := fun l hl => by
    simp only [blk, hl, ↓reduceIte]
  have blkR : blk n = [5 * n] := by simp only [blk, lt_irrefl, ↓reduceIte]
  have blk2 : ∀ l, n < l → blk l = [2 * n + (l - n - 1)] ++
      (if c (l - n - 1) then [] else [4 * n + (l - n - 1)]) ++ [3 * n + (l - n - 1)] :=
    fun l hl => by simp only [blk, show ¬ l < n by omega, show l ≠ n by omega, ↓reduceIte]
  have hmem : ∀ l < 2 * n + 1, ∀ k ∈ blk l, k < 5 * n + 1 ∧ pos k = l := by
    intro l hl k hk
    rcases lt_trichotomy l n with h1 | rfl | h1
    · rw [blk1 l h1] at hk
      have hi : n - 1 - l < n := by omega
      cases hcl : c (n - 1 - l)
      · simp only [hcl, Bool.false_eq_true, ↓reduceIte, List.append_nil, List.mem_cons,
          List.mem_nil_iff, or_false] at hk
        rcases hk with rfl | rfl
        · exact ⟨by omega, by rw [pos_h1 _ hi]; omega⟩
        · exact ⟨by omega, by rw [pos_m1 _ hi]; omega⟩
      · simp only [hcl, ↓reduceIte, List.cons_append, List.nil_append, List.mem_cons,
          List.mem_nil_iff, or_false] at hk
        rcases hk with rfl | rfl | rfl
        · exact ⟨by omega, by rw [pos_h1 _ hi]; omega⟩
        · exact ⟨by omega, by rw [pos_m1 _ hi]; omega⟩
        · refine ⟨by omega, ?_⟩
          rw [pos_it _ hi, hcl]
          simp only [↓reduceIte]
          omega
    · rw [blkR, List.mem_singleton] at hk
      subst hk
      exact ⟨by omega, pos_r⟩
    · rw [blk2 l h1] at hk
      have hi : l - n - 1 < n := by omega
      cases hcl : c (l - n - 1)
      · simp only [hcl, Bool.false_eq_true, ↓reduceIte, List.cons_append, List.nil_append,
          List.mem_cons, List.mem_nil_iff, or_false] at hk
        rcases hk with rfl | rfl | rfl
        · exact ⟨by omega, by rw [pos_m2 _ hi]; omega⟩
        · refine ⟨by omega, ?_⟩
          rw [pos_it _ hi, hcl]
          simp only [Bool.false_eq_true, ↓reduceIte]
          omega
        · exact ⟨by omega, by rw [pos_h2 _ hi]; omega⟩
      · simp only [hcl, ↓reduceIte, List.append_nil, List.cons_append, List.nil_append,
          List.mem_cons, List.mem_nil_iff, or_false] at hk
        rcases hk with rfl | rfl
        · exact ⟨by omega, by rw [pos_m2 _ hi]; omega⟩
        · exact ⟨by omega, by rw [pos_h2 _ hi]; omega⟩
  have hblk : ∀ l < 2 * n + 1, blk l ≠ [] := by
    intro l hl
    rcases lt_trichotomy l n with h1 | rfl | h1
    · rw [blk1 l h1]
      simp
    · rw [blkR]
      simp
    · rw [blk2 l h1]
      simp
  have hnd : ∀ l < 2 * n + 1, (blk l).Nodup := by
    intro l hl
    rcases lt_trichotomy l n with h1 | rfl | h1
    · rw [blk1 l h1]
      cases c (n - 1 - l) <;> simp [List.nodup_cons] <;> omega
    · rw [blkR]
      simp
    · rw [blk2 l h1]
      cases c (l - n - 1) <;> simp [List.nodup_cons] <;> omega
  have hnodup : order.Nodup := by
    refine List.nodup_flatMap.mpr ⟨fun l hl => hnd l (by simp [List.mem_range'_1] at hl; omega),
      ?_⟩
    refine (List.nodup_range' (s := 0) (n := 2 * n + 1)).imp_of_mem fun {l l'} hl hl' hne => ?_
    simp only [List.mem_range'_1] at hl hl'
    exact List.disjoint_left.mpr fun x hx hx' =>
      hne ((hmem l (by omega) x hx).2.symm.trans (hmem l' (by omega) x hx').2)
  have hcover : ∀ k < 5 * n + 1, ∃ l < 2 * n + 1, k ∈ blk l := by
    intro k hk
    by_cases k1 : k < n
    · refine ⟨n - 1 - k, by omega, ?_⟩
      rw [blk1 _ (by omega), show n - 1 - (n - 1 - k) = k by omega]
      simp
    by_cases k2 : k < 2 * n
    · refine ⟨n - 1 - (k - n), by omega, ?_⟩
      rw [blk1 _ (by omega), show n - 1 - (n - 1 - (k - n)) = k - n by omega,
        show n + (k - n) = k by omega]
      simp
    by_cases k3 : k < 3 * n
    · refine ⟨n + 1 + (k - 2 * n), by omega, ?_⟩
      rw [blk2 _ (by omega), show n + 1 + (k - 2 * n) - n - 1 = k - 2 * n by omega,
        show 2 * n + (k - 2 * n) = k by omega]
      simp
    by_cases k4 : k < 4 * n
    · refine ⟨n + 1 + (k - 3 * n), by omega, ?_⟩
      rw [blk2 _ (by omega), show n + 1 + (k - 3 * n) - n - 1 = k - 3 * n by omega,
        show 3 * n + (k - 3 * n) = k by omega]
      simp
    by_cases k5 : k < 5 * n
    · cases hck : c (k - 4 * n)
      · refine ⟨n + 1 + (k - 4 * n), by omega, ?_⟩
        rw [blk2 _ (by omega), show n + 1 + (k - 4 * n) - n - 1 = k - 4 * n by omega, hck,
          show 4 * n + (k - 4 * n) = k by omega]
        simp
      · refine ⟨n - 1 - (k - 4 * n), by omega, ?_⟩
        rw [blk1 _ (by omega), show n - 1 - (n - 1 - (k - 4 * n)) = k - 4 * n by omega, hck,
          show 4 * n + (k - 4 * n) = k by omega]
        simp
    · refine ⟨n, by omega, ?_⟩
      rw [blkR, show k = 5 * n by omega]
      simp
  have hperm : order.Perm (List.range (numJobs (gadget a))) := by
    rw [hN]
    refine (List.perm_ext_iff_of_nodup hnodup List.nodup_range).mpr fun k => ?_
    simp only [order, List.mem_flatMap, List.mem_range'_1, List.mem_range]
    constructor
    · rintro ⟨l, hl, hk⟩
      exact (hmem l (by omega) k hk).1
    · intro hk
      obtain ⟨l, hl, hkl⟩ := hcover k hk
      exact ⟨l, by omega, hkl⟩
  -- the windows
  have hwin : ∀ k < numJobs (gadget a),
      release (gadget a) k ≤ t k ∧ t k ≤ deadline (gadget a) k := by
    intro k hk
    rw [hN] at hk
    by_cases k1 : k < n
    · rw [(r_m1 k k1).1, (r_m1 k k1).2, t_m1 k k1]
      have := hd1S (k + 1)
      omega
    obtain ⟨j, rfl⟩ : ∃ j, k = n + j := ⟨k - n, by omega⟩
    by_cases k2 : j < n
    · rw [(r_h1 j k2).1, (r_h1 j k2).2, t_h1 j k2]
      have := hd1S (j + 1)
      omega
    obtain ⟨i, rfl⟩ : ∃ i, j = n + i := ⟨j - n, by omega⟩
    rw [show n + (n + i) = 2 * n + i by omega]
    by_cases k3 : i < n
    · rw [(r_m2 i k3).1, (r_m2 i k3).2, t_m2 i k3]
      have := hd2S i (by omega)
      omega
    obtain ⟨i', rfl⟩ : ∃ i', i = n + i' := ⟨i - n, by omega⟩
    rw [show 2 * n + (n + i') = 3 * n + i' by omega]
    by_cases k4 : i' < n
    · rw [(r_h2 i' k4).1, (r_h2 i' k4).2, t_h2 i' k4]
      have := hd2S (i' + 1) (by omega)
      omega
    obtain ⟨m, rfl⟩ : ∃ m, i' = n + m := ⟨i' - n, by omega⟩
    rw [show 3 * n + (n + m) = 4 * n + m by omega]
    by_cases k5 : m < n
    · rw [(r_it m k5).1, (r_it m k5).2]
      cases hcm : c m
      · rw [t_it2 m k5 hcm]
        have := hp2 (m + 1)
        have := hd2 m
        have := he2f m hcm
        have := hd2S (m + 1) (by omega)
        have := hp1le (m + 1)
        have := hp2ge (m + 1)
        rw [show m + 1 + 1 = m + 2 by omega] at *
        omega
      · rw [t_it1 m k5 hcm]
        have := hp1 m k5
        have := hd1 m k5
        have := he1t m hcm
        have := hp1le m
        have := hd1S m
        have := hp2ge (m + 2)
        omega
    · rw [show 4 * n + m = 5 * n by omega, r_r.1, r_r.2, t_r]
      omega
  -- the steps between consecutive jobs
  let Rel : ℕ → ℕ → Prop := fun p q =>
    t p + Nat.dist (location (gadget a) p) (location (gadget a) q) ≤ t q
  have hin : ∀ l < 2 * n + 1, (blk l).IsChain Rel := by
    intro l hl
    rcases lt_trichotomy l n with h1 | rfl | h1
    · obtain ⟨i, hi'⟩ : ∃ i, i = n - 1 - l := ⟨_, rfl⟩
      have hi : i < n := by omega
      rw [blk1 l h1, ← hi']
      have r1 : Rel (n + i) i := by
        change t (n + i) + _ ≤ t i
        rw [l_h1 i hi, l_m1 i hi, Nat.dist_zero_left, t_h1 i hi, t_m1 i hi]
        omega
      cases hci : c i
      · simp only [Bool.false_eq_true, ↓reduceIte, List.append_nil]
        exact List.IsChain.cons_cons r1 (List.IsChain.singleton _)
      · have r2 : Rel i (4 * n + i) := by
          change t i + _ ≤ t (4 * n + i)
          rw [l_m1 i hi, l_it i hi, Nat.dist_eq_sub_of_le (Nat.le_add_right _ _),
            Nat.add_sub_cancel_left, t_m1 i hi, t_it1 i hi hci]
          omega
        simp only [↓reduceIte, List.cons_append, List.nil_append]
        exact List.IsChain.cons_cons r1 (List.IsChain.cons_cons r2 (List.IsChain.singleton _))
    · rw [blkR]
      exact List.IsChain.singleton _
    · obtain ⟨i, hi'⟩ : ∃ i, i = l - n - 1 := ⟨_, rfl⟩
      have hi : i < n := by omega
      rw [blk2 l h1, ← hi']
      have hp := hp2 (i + 1)
      have hd := hd2 i
      rw [show i + 1 + 1 = i + 2 by omega] at hp
      cases hci : c i
      · have r1 : Rel (2 * n + i) (4 * n + i) := by
          change t (2 * n + i) + _ ≤ t (4 * n + i)
          rw [l_m2 i hi, l_it i hi, Nat.dist_eq_sub_of_le (Nat.le_add_right _ _),
            Nat.add_sub_cancel_left, t_m2 i hi, t_it2 i hi hci]
          omega
        have r2 : Rel (4 * n + i) (3 * n + i) := by
          change t (4 * n + i) + _ ≤ t (3 * n + i)
          rw [l_it i hi, l_h2 i hi, Nat.dist_zero_right, t_it2 i hi hci, t_h2 i hi]
          have := he2f i hci
          omega
        simp only [Bool.false_eq_true, ↓reduceIte, List.cons_append, List.nil_append]
        exact List.IsChain.cons_cons r1 (List.IsChain.cons_cons r2 (List.IsChain.singleton _))
      · have r1 : Rel (2 * n + i) (3 * n + i) := by
          change t (2 * n + i) + _ ≤ t (3 * n + i)
          rw [l_m2 i hi, l_h2 i hi, Nat.dist_zero_right, t_m2 i hi, t_h2 i hi]
          have := he2t i hci
          omega
        simp only [↓reduceIte, List.append_nil, List.cons_append, List.nil_append]
        exact List.IsChain.cons_cons r1 (List.IsChain.singleton _)
  have hjoin : ∀ l, l + 1 < 2 * n + 1 →
      ∀ x ∈ (blk l).getLast?, ∀ y ∈ (blk (l + 1)).head?, Rel x y := by
    intro l hl x hx y hy
    rcases lt_trichotomy (l + 1) n with h1 | h1 | h1
    · obtain ⟨j, hj⟩ : ∃ j, j = n - 1 - (l + 1) := ⟨_, rfl⟩
      have hi : j + 1 < n := by omega
      rw [blk1 l (by omega), show n - 1 - l = j + 1 by omega] at hx
      rw [blk1 (l + 1) h1, ← hj] at hy
      simp only [List.cons_append, List.head?_cons, Option.mem_def, Option.some.injEq] at hy
      subst hy
      change t x + _ ≤ t (n + j)
      rw [l_h1 j (by omega), Nat.dist_zero_right, t_h1 j (by omega)]
      have hp := hp1 (j + 1) hi
      have hd := hd1 (j + 1) hi
      cases hci : c (j + 1)
      · simp only [hci, Bool.false_eq_true, ↓reduceIte, List.append_nil, List.getLast?_cons_cons,
          List.getLast?_singleton, Option.mem_def, Option.some.injEq] at hx
        subst hx
        rw [l_m1 (j + 1) hi, t_m1 (j + 1) hi]
        have := he1f (j + 1) hci
        omega
      · simp only [hci, ↓reduceIte, List.cons_append, List.nil_append, List.getLast?_cons_cons,
          List.getLast?_singleton, Option.mem_def, Option.some.injEq] at hx
        subst hx
        rw [l_it (j + 1) hi, t_it1 (j + 1) hi hci]
        have := he1t (j + 1) hci
        omega
    · have hl0 : n - 1 - l = 0 := by omega
      have hpos : 0 < n := by omega
      rw [blk1 l (by omega), hl0] at hx
      rw [h1, blkR] at hy
      simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hy
      subst hy
      change t x + _ ≤ t (5 * n)
      rw [l_r, Nat.dist_zero_right, t_r]
      have hp := hp1 0 hpos
      have hd := hd1 0 hpos
      cases hci : c 0
      · simp only [hci, Bool.false_eq_true, ↓reduceIte, List.append_nil, List.getLast?_cons_cons,
          List.getLast?_singleton, Option.mem_def, Option.some.injEq] at hx
        subst hx
        rw [l_m1 0 hpos, t_m1 0 hpos]
        have := he1f 0 hci
        omega
      · simp only [hci, ↓reduceIte, List.cons_append, List.nil_append, List.getLast?_cons_cons,
          List.getLast?_singleton, Option.mem_def, Option.some.injEq] at hx
        subst hx
        rw [l_it 0 hpos, t_it1 0 hpos hci]
        have := he1t 0 hci
        omega
    · rcases Nat.lt_or_ge n l with h2 | h2
      · obtain ⟨i, hi'⟩ : ∃ i, i = l - n - 1 := ⟨_, rfl⟩
        have hi : i + 1 < n := by omega
        rw [blk2 l h2, ← hi'] at hx
        rw [blk2 (l + 1) (by omega), show l + 1 - n - 1 = i + 1 by omega] at hy
        simp only [List.cons_append, List.head?_cons, Option.mem_def, Option.some.injEq] at hy
        subst hy
        have hx' : x = 3 * n + i := by
          cases hci : c i <;> simp [hci] at hx <;> omega
        subst hx'
        change t (3 * n + i) + _ ≤ t (2 * n + (i + 1))
        rw [l_h2 i (by omega), l_m2 (i + 1) hi, Nat.dist_zero_left, t_h2 i (by omega),
          t_m2 (i + 1) hi, show i + 1 + 1 = i + 2 by omega]
        omega
      · have hln : l = n := by omega
        rw [hln, blkR] at hx
        rw [hln, blk2 (n + 1) (by omega), show n + 1 - n - 1 = 0 by omega] at hy
        simp only [List.getLast?_singleton, Option.mem_def, Option.some.injEq] at hx
        simp only [List.cons_append, List.head?_cons, Option.mem_def, Option.some.injEq] at hy
        subst hx hy
        have hpos : 0 < n := by omega
        change t (5 * n) + _ ≤ t (2 * n + 0)
        rw [l_r, l_m2 0 hpos, Nat.dist_zero_left, t_r, t_m2 0 hpos, zero_add, hp21, hd20]
        omega
  obtain ⟨hch, -⟩ := isChain_flatMap_range blk (2 * n + 1) hblk hin hjoin (2 * n + 1) le_rfl
  have hhead : ∀ x ∈ order.head?, Nat.dist (gadget a).1 (location (gadget a) x) ≤ t x := by
    intro x hx
    have hx' : x ∈ (blk 0).head? := by
      obtain ⟨y, ys, hy⟩ := List.exists_cons_of_ne_nil (hblk 0 (by omega))
      simp only [order, List.range'_succ, List.flatMap_cons, hy, List.cons_append,
        List.head?_cons] at hx ⊢
      exact hx
    have h0 : location (gadget a) x = 0 := by
      rcases Nat.eq_zero_or_pos n with hz | hpos
      · rw [show (0 : ℕ) = n from hz.symm, blkR] at hx'
        simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hx'
        subst hx'
        exact l_r
      · rw [blk1 0 hpos] at hx'
        simp only [List.cons_append, List.head?_cons, Option.mem_def, Option.some.injEq] at hx'
        subst hx'
        exact l_h1 _ (by omega)
    rw [h0]
    exact (Nat.dist_self _).le.trans (Nat.zero_le _)
  exact ⟨order, hperm, t, hwin, hhead, zip_tail_of_isChain order hch⟩

/-! ### The tour exists exactly for yes-instances of PARTITION -/

private theorem gadget_iff (a : List ℕ) :
    WellFormed (gadget a) ∧ TspReleaseDeadlinesOnLineFeasible (gadget a) ↔
      PartitionFeasible a := by
  constructor
  · rintro ⟨-, order, hperm, t, hwin, -, hstep⟩
    exact partitionFeasible_of_schedule hwin fun p hp q hq =>
      lipschitz_of_feasible hperm hstep hp hq
  · intro h
    refine ⟨?_, feasible_of_partitionFeasible h⟩
    change 0 < numJobs (gadget a)
    rw [numJobs_gadget]
    omega

/-! ### The construction is polynomial-time -/

open Cslib.Complexity.PolynomialEncoding

private theorem size_add_le (x y : ℕ) : (x + y).size ≤ x.size + y.size + 1 := by
  rw [Nat.size_le]
  have hx := Nat.lt_size_self x
  have hy := Nat.lt_size_self y
  have h1 : 2 ^ x.size ≤ 2 ^ (x.size + y.size) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have h2 : 2 ^ y.size ≤ 2 ^ (x.size + y.size) := Nat.pow_le_pow_right (by norm_num) (by omega)
  rw [pow_succ]
  omega

private theorem size_foldl_add : ∀ (l : List ℕ) (c : ℕ),
    (l.foldl (fun c x => c + x) c).size ≤ c.size + (l.map fun x => x.size + 1).sum
  | [], c => by simp
  | x :: l, c => by
    have h1 := size_foldl_add l (c + x)
    have h2 := size_add_le c x
    simp only [List.foldl_cons, List.map_cons, List.sum_cons]
    omega

private theorem sum_size_le_encode : ∀ l : List ℕ,
    (l.map fun x => x.size + 1).sum ≤ (BitstringEncoding.bitEncode l).length
  | [] => by simp
  | x :: l => by
    have ih := sum_size_le_encode l
    rw [PolyRaw.encode_cons, List.length_append, BitstringEncoding.length_delimit, List.map_cons,
      List.sum_cons, PolyRaw.encode_nat, BinaryNatEncoding.length_encodeNat]
    omega

private theorem polyRaw_sum : PolyRaw (fun l : List ℕ => l.sum) := by
  have hf : PolyRaw (fun p : ℕ × ℕ => p.1 + p.2) := PolyRaw.natAdd PolyRaw.fst PolyRaw.snd
  have h := PolyRaw.foldl hf Polynomial.X (fun c l => by
    have h1 := size_foldl_add l c
    have h2 := sum_size_le_encode l
    simp only [Polynomial.eval_X, PolyRaw.encode_nat, PolyRaw.encode_pair, List.length_append,
      BitstringEncoding.length_delimit, BinaryNatEncoding.length_encodeNat]
    omega)
  refine (PolyRaw.comp (PolyRaw.pair (PolyRaw.const 0) PolyRaw.id) h).congr fun l => ?_
  simp only [List.sum_eq_foldl_nat]

private theorem polyRaw_ctx : PolyRaw ctx :=
  PolyRaw.pair PolyRaw.length (PolyRaw.pair polyRaw_sum (PolyRaw.comp polyRaw_sum PolyRaw.succ))

-- Projections of a context paired with a number.
private theorem polyRaw_cn : PolyRaw (fun q : (ℕ × ℕ × ℕ) × ℕ => q.1.1) :=
  (PolyRaw.comp (PolyRaw.fst (α := ℕ × ℕ × ℕ) (β := ℕ)) (PolyRaw.fst (β := ℕ × ℕ))).congr
    fun _ => rfl

private theorem polyRaw_cS : PolyRaw (fun q : (ℕ × ℕ × ℕ) × ℕ => q.1.2.1) :=
  (PolyRaw.comp (PolyRaw.fst (α := ℕ × ℕ × ℕ) (β := ℕ))
    (PolyRaw.snd_fst (β := ℕ) (γ := ℕ) (δ := ℕ))).congr fun _ => rfl

private theorem polyRaw_cL : PolyRaw (fun q : (ℕ × ℕ × ℕ) × ℕ => q.1.2.2) :=
  (PolyRaw.comp (PolyRaw.fst (α := ℕ × ℕ × ℕ) (β := ℕ))
    (PolyRaw.snd_snd (β := ℕ) (γ := ℕ) (δ := ℕ))).congr fun _ => rfl

private theorem polyRaw_p1 : PolyRaw (fun q : (ℕ × ℕ × ℕ) × ℕ => p1 q.1 q.2) :=
  PolyRaw.natMul polyRaw_cL (PolyRaw.natSub (PolyRaw.natMul polyRaw_cn
    (PolyRaw.comp polyRaw_cn PolyRaw.succ)) (PolyRaw.natMul PolyRaw.snd
      (PolyRaw.comp PolyRaw.snd PolyRaw.succ)))

private theorem polyRaw_resetTime : PolyRaw resetTime :=
  PolyRaw.natAdd (PolyRaw.natMul PolyRaw.snd_snd (PolyRaw.natMul PolyRaw.fst
    (PolyRaw.comp PolyRaw.fst PolyRaw.succ))) PolyRaw.snd_fst

private theorem polyRaw_p2 : PolyRaw (fun q : (ℕ × ℕ × ℕ) × ℕ => p2 q.1 q.2) :=
  PolyRaw.natAdd (PolyRaw.comp PolyRaw.fst polyRaw_resetTime) (PolyRaw.natMul polyRaw_cL
    (PolyRaw.natMul PolyRaw.snd (PolyRaw.natSub PolyRaw.snd (PolyRaw.const 1))))

-- `p1` and `p2` at a shifted index.
private theorem polyRaw_p1_add (k : ℕ) : PolyRaw (fun q : (ℕ × ℕ × ℕ) × ℕ => p1 q.1 (q.2 + k)) :=
  PolyRaw.comp (PolyRaw.pair PolyRaw.fst (PolyRaw.natAdd PolyRaw.snd (PolyRaw.const k)))
    polyRaw_p1

private theorem polyRaw_p2_add (k : ℕ) : PolyRaw (fun q : (ℕ × ℕ × ℕ) × ℕ => p2 q.1 (q.2 + k)) :=
  PolyRaw.comp (PolyRaw.pair PolyRaw.fst (PolyRaw.natAdd PolyRaw.snd (PolyRaw.const k)))
    polyRaw_p2

private theorem polyRaw_turn : PolyRaw (fun q : (ℕ × ℕ × ℕ) × ℕ => (q.2 + 1) * q.1.2.2) :=
  PolyRaw.natMul (PolyRaw.comp PolyRaw.snd PolyRaw.succ) polyRaw_cL

private theorem polyRaw_m1 : PolyRaw (fun q : (ℕ × ℕ × ℕ) × ℕ => m1Job q.1 q.2) :=
  PolyRaw.pair polyRaw_turn (PolyRaw.pair (PolyRaw.natAdd (polyRaw_p1_add 1) polyRaw_turn)
    (PolyRaw.natAdd (PolyRaw.natAdd (polyRaw_p1_add 1) polyRaw_turn) polyRaw_cS))

private theorem polyRaw_h1 : PolyRaw (fun q : (ℕ × ℕ × ℕ) × ℕ => h1Job q.1 q.2) :=
  PolyRaw.pair (PolyRaw.const 0) (PolyRaw.pair (polyRaw_p1_add 1)
    (PolyRaw.natAdd (polyRaw_p1_add 1) polyRaw_cS))

private theorem polyRaw_m2 : PolyRaw (fun q : (ℕ × ℕ × ℕ) × ℕ => m2Job q.1 q.2) :=
  PolyRaw.pair polyRaw_turn (PolyRaw.pair (PolyRaw.natAdd (polyRaw_p2_add 1) polyRaw_turn)
    (PolyRaw.natAdd (PolyRaw.natAdd (polyRaw_p2_add 1) polyRaw_turn) polyRaw_cS))

private theorem polyRaw_h2 : PolyRaw (fun q : (ℕ × ℕ × ℕ) × ℕ => h2Job q.1 q.2) :=
  PolyRaw.pair (PolyRaw.const 0) (PolyRaw.pair (polyRaw_p2_add 2)
    (PolyRaw.natAdd (polyRaw_p2_add 2) polyRaw_cS))

private theorem polyRaw_item :
    PolyRaw (fun q : (ℕ × ℕ × ℕ) × (ℕ × ℕ) => itemJob q.1 q.2.1 q.2.2) := by
  have hq : PolyRaw (fun q : (ℕ × ℕ × ℕ) × (ℕ × ℕ) => (q.1, q.2.2)) :=
    PolyRaw.pair PolyRaw.fst ((PolyRaw.comp (PolyRaw.snd (α := ℕ × ℕ × ℕ) (β := ℕ × ℕ))
      (PolyRaw.snd (α := ℕ) (β := ℕ))).congr fun _ => rfl)
  have hx : PolyRaw (fun q : (ℕ × ℕ × ℕ) × (ℕ × ℕ) => q.2.1) :=
    (PolyRaw.comp (PolyRaw.snd (α := ℕ × ℕ × ℕ) (β := ℕ × ℕ))
      (PolyRaw.fst (α := ℕ) (β := ℕ))).congr fun _ => rfl
  have h1 := (PolyRaw.comp hq polyRaw_turn).congr
    (g := fun q : (ℕ × ℕ × ℕ) × (ℕ × ℕ) => (q.2.2 + 1) * q.1.2.2) fun _ => rfl
  have h2 := (PolyRaw.comp hq (polyRaw_p1_add 1)).congr
    (g := fun q : (ℕ × ℕ × ℕ) × (ℕ × ℕ) => p1 q.1 (q.2.2 + 1)) fun _ => rfl
  have h3 := (PolyRaw.comp hq (polyRaw_p2_add 2)).congr
    (g := fun q : (ℕ × ℕ × ℕ) × (ℕ × ℕ) => p2 q.1 (q.2.2 + 2)) fun _ => rfl
  have h4 := (PolyRaw.comp hq polyRaw_cS).congr
    (g := fun q : (ℕ × ℕ × ℕ) × (ℕ × ℕ) => q.1.2.1) fun _ => rfl
  exact PolyRaw.pair (PolyRaw.natAdd h1 hx) (PolyRaw.pair h2 (PolyRaw.natAdd h3 h4))

-- A block of jobs indexed by the positions of the entries.
private theorem polyRaw_block {g : ℕ × ℕ × ℕ → ℕ → ℕ × ℕ × ℕ}
    (hg : PolyRaw (fun q : (ℕ × ℕ × ℕ) × ℕ => g q.1 q.2)) :
    PolyRaw (fun a : List ℕ => (List.range a.length).map (g (ctx a))) :=
  PolyRaw.listMap (f := fun a i => g (ctx a) i) PolyRaw.rangeLength
    (PolyRaw.comp (PolyRaw.pair (PolyRaw.comp PolyRaw.fst polyRaw_ctx) PolyRaw.snd) hg)

private theorem polyRaw_gadget : PolyRaw gadget := by
  have hitems : PolyRaw (fun a : List ℕ => (a.zipIdx).map (fun p => itemJob (ctx a) p.1 p.2)) :=
    PolyRaw.listMap (h := fun a : List ℕ => a.zipIdx) (f := fun a p => itemJob (ctx a) p.1 p.2)
      (PolyRaw.comp PolyRaw.id PolyRaw.zipIdx)
      (PolyRaw.comp (PolyRaw.pair (PolyRaw.comp PolyRaw.fst polyRaw_ctx) PolyRaw.snd)
        polyRaw_item)
  have hreset : PolyRaw (fun a : List ℕ => [resetJob (ctx a)]) :=
    PolyRaw.singleton (PolyRaw.comp polyRaw_ctx (PolyRaw.pair (PolyRaw.const 0)
      (PolyRaw.pair polyRaw_resetTime polyRaw_resetTime)))
  exact PolyRaw.pair (PolyRaw.const 0) (PolyRaw.append (polyRaw_block polyRaw_m1)
    (PolyRaw.append (polyRaw_block polyRaw_h1) (PolyRaw.append (polyRaw_block polyRaw_m2)
      (PolyRaw.append (polyRaw_block polyRaw_h2) (PolyRaw.append hitems hreset)))))

/-! ### The reduction -/

-- Decode a PARTITION instance and build the instance; a bit string that does not decode goes to
-- the instance with no jobs, which is not well formed.
private def reduceFromPartition (x : List Bool) : List Bool :=
  BitstringEncoding.bitEncode ((BitstringEncoding.bitDecode (α := List ℕ) x).elim
    ((0, []) : TspReleaseDeadlinesOnLineInstance) gadget)

private theorem isPolyTime_reduceFromPartition :
    MetaMathlibExt.ComplexityTheory.IsPolyTime reduceFromPartition :=
  (PolyRaw.decodeElim (polyCanonical_list polyCanonical_nat)
    (FrameLoop.polyDecodable_list FrameLoop.polyDecodable_nat) polyRaw_gadget _).comp
      MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyEncode

private theorem partitionDec_eq (x : List Bool) :
    partitionDec x = tspReleaseDeadlinesOnLineDec (reduceFromPartition x) := by
  simp only [Partition.partitionDec, tspReleaseDeadlinesOnLineDec, reduceFromPartition,
    BitstringEncoding.bitDecode_bitEncode]
  cases BitstringEncoding.bitDecode (α := List ℕ) x with
  | none =>
    exact (decide_eq_decide (p := False)).mpr
      ⟨False.elim, fun h => absurd h.1 (by simp [WellFormed, numJobs])⟩
  | some a => exact decide_eq_decide.mpr (gadget_iff a).symm

/-- **SAT reduces to TSP WITH RELEASE TIMES AND DEADLINES ON A LINE.** The reduction is
polynomial-time and preserves the decision on every bit string.

For the underlying NP-hardness result: Tsitsiklis (1992), Theorem 2. -/
public theorem satDec_polyManyOneRed_tspReleaseDeadlinesOnLine :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec tspReleaseDeadlinesOnLineDec := by
  obtain ⟨f, hf, hfx⟩ := Partition.partition_npComplete.2 _
    Cslib.Complexity.SatVerifier.Machine.satDec_mem_NP
  exact ⟨reduceFromPartition ∘ f, hf.comp isPolyTime_reduceFromPartition, fun x => by
    rw [hfx, Function.comp_apply, partitionDec_eq]⟩

end MetaMathlibExt.Complexity.NPComplete.TspReleaseDeadlinesOnLine
