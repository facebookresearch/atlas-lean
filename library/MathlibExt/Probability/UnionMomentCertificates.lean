/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic

/-!
# Union masses certified by the first two overlap moments

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.3, Computational Problem 2.33, Theorem 2.34 and Algorithm 2.35, pp. 29–30. Vadhan estimates
the size of a satisfying-assignment union by randomized sampling of clause occurrences; this
motivates summing occurrences. The two-moment lower bound on the union is credited separately to
the Dawson–Sankoff inequality (not read; unverified), in its Dawson–Sankoff form with $S_1 = μ$ and
$S_2 = ν/2$, since $ν$ here counts ordered pairs. The weighted version, the adjacent positive
counts and the three-point realization with a fixed number of event labels are proved here.
-/

@[expose] public section
namespace MathlibExt.Probability.UnionMomentCertificates
open Finset

/-- **First two ordered overlap moments.** For a finite outcome space, assign each outcome a
real mass and a natural number of satisfied events. Sum the hit counts and the ordered pairs
of distinct hits against their masses. Neither independence nor equiprobability is assumed.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.3, Theorem 2.34, pp. 29–30, uses satisfying clause occurrences for approximate counting. The
two moments are defined here. -/
noncomputable def moments {X : Type*} [Fintype X] (w : X → ℝ) (z : X → ℕ) : ℝ × ℝ :=
  (∑ x, w x * z x, ∑ x, w x * z x * ((z x : ℝ) - 1))

/-- **Covered mass.** For real weights on a finite space, count each outcome with at least one
hit exactly once, regardless of how many events it satisfies.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.3, Theorem 2.34, p. 29, counts a union of satisfying assignments. These weights need not be
equal. -/
noncomputable def covered {X : Type*} [Fintype X] (w : X → ℝ) (z : X → ℕ) : ℝ :=
  ∑ x, if z x = 0 then 0 else w x

private lemma gap (j k : ℕ) : 0 ≤ ((j : ℝ)-k) * (j-(k+1)) := by
  rcases le_or_gt j k with h | h
  · have h' : (j : ℝ) ≤ k := by exact_mod_cast h
    exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)
  · have h' : (k : ℝ) + 1 ≤ j := by exact_mod_cast h
    exact mul_nonneg (by linarith) (by linarith)

/-- **Sharp two-moment lower certificates.** Give each point of a finite space a nonnegative
real weight and record a natural hit count, and let $μ$ and $ν$ be the first and ordered second
moments. For every natural number $k$, $2kμ - ν \le k(k+1) \cdot (\text{covered mass})$.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.3, Theorem 2.34 and Algorithm 2.35, pp. 29–30, give a randomized estimator that sums clause
occurrences; it motivates the moments only. The lower bound itself is credited to the
Dawson–Sankoff inequality (not read; unverified), which is this inequality with $S_1 = μ$ and
$S_2 = ν/2$, since $ν$ counts ordered pairs. The weighted inequality is proved here. -/
theorem certificate {X : Type*} [Fintype X] (w : X → ℝ) (hw : ∀ x, 0 ≤ w x)
    (z : X → ℕ) (k : ℕ) :
    let (μ, ν) := moments w z
    2 * k * μ - ν ≤ (k : ℝ) * (k+1) * covered w z := by
  dsimp [moments,covered]; rw [mul_sum, mul_sum, ← sum_sub_distrib]
  apply sum_le_sum; intro x _
  split_ifs with h
  · simp [h]
  · nlinarith [mul_nonneg (hw x) (gap (z x) k)]

/-- **Recover the moments from the event table.** For a finite outcome space and a finite family
of events, let the hit count be the number of events containing the outcome. The first moment
is the sum of the individual event masses. The second counts ordered intersections with the
diagonal excluded; no triple intersections are required.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.3, Theorem 2.34, pp. 29–30, counts satisfying occurrences for DNF sampling. These weighted
event-table identities are proved here. -/
theorem intersections {X I : Type*} [Fintype X] [Fintype I] [DecidableEq I]
    (w : X → ℝ) (hit : X → Finset I) :
    let mass := fun (P : X → Bool) ↦ ∑ x, if P x then w x else 0
    moments w (fun x ↦ (hit x).card) =
      (∑ i, mass (fun x ↦ decide (i ∈ hit x)),
       ∑ i, ∑ j, mass (fun x ↦ decide (i ∈ hit x ∧ j ∈ hit x ∧ i ≠ j))) := by
  classical
  intro mass
  have a (s : Finset I) (c : ℝ) : (∑ i : I, if i ∈ s then c else 0) = c * s.card := by
    rw [← sum_filter]; simp [mul_comm]
  have b (s : Finset I) (c : ℝ) :
      (∑ i : I, ∑ j : I, if i ∈ s ∧ j ∈ s ∧ i ≠ j then c else 0) =
        c * s.card * ((s.card : ℝ) - 1) := by
    have row (i : I) : (∑ j : I, if i ∈ s ∧ j ∈ s ∧ i ≠ j then c else 0) =
        if i ∈ s then c * ((s.card : ℝ) - 1) else 0 := by
      by_cases hi : i ∈ s
      · simp only [hi, ↓reduceIte, true_and]; convert a (s.erase i) c using 1
        · apply sum_congr rfl; intro j _; simp [and_comm, ne_comm]
        · rw [card_erase_of_mem hi, Nat.cast_sub (card_pos.mpr ⟨i,hi⟩)]; norm_num
      · simp [hi]
    simp_rw [row]; rw [a]; ring
  apply Prod.ext
  · dsimp [moments,mass]; rw [sum_comm]; apply sum_congr rfl; intro x _; simp [a]
  · dsimp [moments,mass]; conv_rhs => enter [2,i]; rw [sum_comm]
    rw [sum_comm]; apply sum_congr rfl; intro x _; simp [b]

/-- **Determine the adjacent positive hit counts.** Suppose each outcome has at most $m$
positive hits, where $m≥2$, and weights are nonnegative on the finite outcome space. If the
first moment $μ$ is positive, the ordered second moment $ν$ lies between $(k-1)μ$ and $kμ$
for some $1≤k<m$. This includes a population in which every nonempty hit count equals $m$.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.3, Theorem 2.34, p. 29, uses clause multiplicities. Selecting adjacent counts by the moment
ratio is derived here. -/
theorem bracket {X : Type*} [Fintype X] (w : X → ℝ) (hw : ∀ x, 0 ≤ w x)
    (z : X → ℕ) {m : ℕ} (hm : 2 ≤ m) (hz : ∀ x, z x ≤ m) (hμ : 0 < (moments w z).1) :
    ∃ k : ℕ, 0 < k ∧ k < m ∧ ((k : ℝ)-1) * (moments w z).1 ≤ (moments w z).2 ∧
      (moments w z).2 ≤ k * (moments w z).1 := by
  let μ := (moments w z).1; let ν := (moments w z).2
  have h' : 0 < μ := hμ
  have hv : 0 ≤ ν := by
    apply sum_nonneg; intro x _; by_cases h : z x = 0
    · simp [h]
    · apply mul_nonneg (mul_nonneg (hw x) (by positivity))
      exact_mod_cast (by omega : 0 ≤ (z x : ℤ)-1)
  have bound : ν ≤ μ * ((m:ℝ)-1) := by
    dsimp [ν,μ,moments]; rw [sum_mul]; apply sum_le_sum; intro x _
    apply mul_le_mul_of_nonneg_left _ (mul_nonneg (hw x) (by positivity))
    gcongr; exact_mod_cast hz x
  let r := ν/μ
  have r0 : 0 ≤ r := div_nonneg hv h'.le
  have rM : r ≤ ((m-1 : ℕ) : ℝ) := by
    rw [Nat.cast_sub (by omega : 1 ≤ m)]
    exact (div_le_iff₀ h').mpr (by simpa only [Nat.cast_one,mul_comm] using bound)
  let k := min (⌊r⌋₊+1) (m-1)
  have kn : 0 < k := by dsimp [k]; omega
  have km : k < m := by dsimp [k]; omega
  refine ⟨k,kn,km,?_,?_⟩
  · change ((k : ℝ)-1)*μ ≤ ν; apply (le_div_iff₀ h').mp
    have hk : k ≤ ⌊r⌋₊+1 := min_le_left _ _
    have hr := Nat.floor_le r0; have hk' : (k:ℝ) ≤ ⌊r⌋₊+1 := by exact_mod_cast hk
    change (k:ℝ)-1 ≤ r; linarith
  · change ν ≤ (k:ℝ)*μ; apply (div_le_iff₀ h').mp
    change r ≤ (min (⌊r⌋₊+1) (m-1) : ℕ); rw [Nat.cast_min,le_min_iff]; constructor
    · simpa only [Nat.cast_add,Nat.cast_one] using (Nat.lt_floor_add_one r).le
    · exact rM

/-- **Attain the smallest possible union at fixed moments.** Take nonnegative weights $w$ and
natural hit counts $z$ on a finite space, with first hit moment $μ$ and ordered second moment $ν$,
and a natural number $k \ge 1$ with $(k-1)μ \le ν$ and $ν \le kμ$ (this includes
$μ = ν = 0$). Then there are nonnegative weights $u$ on three points with hit counts $0$, $k$ and
$k+1$ such that the total weight of $u$ equals that of $w$, $u$ has the same two moments,
$k(k+1)$ times the covered mass of $u$ equals $2kμ - ν$, and every finite table with nonnegative
weights and the same two moments has covered mass at least that of $u$.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.3, Theorem 2.34 and Algorithm 2.35, pp. 29–30, sample clause occurrences. This extremal
moment problem and its attaining table are proved here. -/
theorem sharp {X : Type*} [Fintype X] (w : X → ℝ) (hw : ∀ x, 0 ≤ w x) (z : X → ℕ)
    {k : ℕ} (hk : 0 < k) (lo : ((k : ℝ) - 1) * (moments w z).1 ≤ (moments w z).2)
    (hi : (moments w z).2 ≤ k * (moments w z).1) :
    let j : Fin 3 → ℕ := ![0,k,k+1]
    ∃ u : Fin 3 → ℝ, (∀ i, 0 ≤ u i) ∧ (∑ i, u i) = ∑ x, w x ∧
      moments u j = moments w z ∧
      (k:ℝ)*(k+1)*covered u j = 2*k*(moments w z).1 - (moments w z).2 ∧
      ∀ {Y : Type} [Fintype Y] (v : Y → ℝ) (t : Y → ℕ), (∀ y, 0 ≤ v y) →
        moments v t = moments w z → covered u j ≤ covered v t := by
  intro j
  let μ := (moments w z).1; let ν := (moments w z).2
  let a := (k*μ-ν)/k; let b := (ν-((k:ℝ)-1)*μ)/(k+1)
  have h : (0:ℝ) < k := by exact_mod_cast hk
  have ha : 0 ≤ a := div_nonneg (sub_nonneg.mpr hi) h.le
  have hb : 0 ≤ b := div_nonneg (sub_nonneg.mpr lo) (by positivity)
  have once : a*k + b*(k+1) = μ := by dsimp [a,b]; field_simp; ring
  have twice : a*k*((k:ℝ)-1)+b*(k+1)*k = ν := by dsimp [a,b]; field_simp; ring
  have opt : (k:ℝ)*(k+1)*(a+b) = 2*k*μ-ν := by linear_combination (2*(k:ℝ)) * once - twice
  have cover_le : covered w z ≤ ∑ x, w x := by
    apply sum_le_sum; intro x _; split_ifs <;> simp [hw]
  have c := certificate w hw z k
  change 2*k*μ-ν ≤ (k:ℝ)*(k+1)*covered w z at c
  have nonneg : 0 ≤ (∑ x, w x)-a-b := by
    have hl : a+b ≤ covered w z := le_of_mul_le_mul_left (opt.trans_le c) (by positivity)
    linarith
  let u : Fin 3 → ℝ := ![(∑ x, w x)-a-b,a,b]
  have jm : moments u j = moments w z := by
    apply Prod.ext
    · change _ = μ; simpa [moments,u,j,Fin.sum_univ_succ] using once
    · change _ = ν; simpa [moments,u,j,Fin.sum_univ_succ] using twice
  have ju : covered u j = a+b := by simp [covered,u,j,Fin.sum_univ_succ,hk.ne']
  refine ⟨u,?_,?_,jm,by simpa only [ju] using opt,?_⟩
  · intro i; fin_cases i <;> first | exact nonneg | exact ha | exact hb
  · simp [u,Fin.sum_univ_succ]
  · intro Y _ v t hv he; have H := certificate v hv t k; simp only [he] at H
    rw [ju]; exact le_of_mul_le_mul_left (opt.trans_le H) (by positivity)


/-- **Sharpness with the original number of event labels.** Take $m \ge 2$ event labels, a
finite space with nonnegative weights, and for each point the set of labels it hits. Assume the
first hit moment $μ$ (the weighted sum of the numbers of hits) is positive, and let $ν$ be the
ordered second moment. Then there are a natural number $k$ with $0 < k < m$, nonnegative weights
on three points and, for each of them, a set of labels among the same $m$, such that the total
weight, $μ$ and $ν$ are unchanged, $k(k+1)$ times the new covered mass equals $2kμ - ν$, and the
new covered mass is at most the original one.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.3, Theorem 2.34, pp. 29–30, estimates the number of distinct satisfying assignments. This
weighted realization with a fixed number of labels is constructed here; it is distinct from the
Dawson–Sankoff lower bound. -/
theorem realization {X : Type*} [Fintype X] {m : ℕ} (hm : 2 ≤ m) (w : X → ℝ)
    (hw : ∀ x, 0 ≤ w x) (hits : X → Finset (Fin m))
    (hp : 0 < (moments w (fun x ↦ (hits x).card)).1) :
    let z := fun x ↦ (hits x).card
    ∃ (k : ℕ) (u : Fin 3 → ℝ) (sets : Fin 3 → Finset (Fin m)),
      0 < k ∧ k < m ∧ (∀ i, 0 ≤ u i) ∧ (∑ i, u i) = ∑ x, w x ∧
      moments u (fun i ↦ (sets i).card) = moments w z ∧
      (k:ℝ)*(k+1)*covered u (fun i ↦ (sets i).card) =
        2*k*(moments w z).1 - (moments w z).2 ∧
      covered u (fun i ↦ (sets i).card) ≤ covered w z := by
  intro z
  have hz x : z x ≤ m := by simpa [z] using (hits x).card_le_univ
  obtain ⟨k,hk,km,lo,hi⟩ := bracket w hw z hm hz hp
  obtain ⟨u,hu,total,mom,eq,_⟩ := sharp w hw z hk lo hi
  let j : Fin 3 → ℕ := ![0,k,k+1]
  have jm (i : Fin 3) : j i ≤ m := by fin_cases i <;> simp [j] <;> omega
  let sets := fun i : Fin 3 ↦ (univ : Finset (Fin (j i))).map (Fin.castLEEmb (jm i))
  have same : (fun i ↦ (sets i).card) = j := by funext i; simp [sets]
  refine ⟨k,u,sets,hk,km,hu,total,?_,?_,?_⟩
  · simpa only [same] using mom
  · simpa only [same] using eq
  · rw [same]; apply le_of_mul_le_mul_left (a := (k:ℝ)*(k+1)) _ (by positivity)
    exact eq.trans_le (certificate w hw z k)

/-- **Zero first moment.** For nonnegative masses on a finite population, a vanishing first
hit moment is equivalent to zero covered mass, even when zero-weight points have many hits.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.3, Computational Problem 2.33, p. 29, includes the case of no satisfying assignments. This
weighted boundary identity is proved here. -/
theorem zero {X : Type*} [Fintype X] (w : X → ℝ) (hw : ∀ x, 0 ≤ w x) (z : X → ℕ) :
    (moments w z).1 = 0 ↔ covered w z = 0 := by
  dsimp [moments,covered]
  have hv (x : X) : 0 ≤ w x * z x := mul_nonneg (hw x) (by positivity)
  have ht (x : X) : 0 ≤ (if z x = 0 then 0 else w x) := by split_ifs <;> simp [hw]
  rw [sum_eq_zero_iff_of_nonneg (fun x _ ↦ hv x),sum_eq_zero_iff_of_nonneg (fun x _ ↦ ht x)]
  simp only [mem_univ, forall_const]; apply forall_congr'; intro x; by_cases h : z x = 0
  · simp [h]
  · simp [h]

end MathlibExt.Probability.UnionMomentCertificates
