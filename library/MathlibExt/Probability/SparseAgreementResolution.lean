/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic

/-!
# Resolve countable atom inventories from sparse noisy agreement orders

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.2.3, Theorem 2.21, p. 22.
-/

@[expose] public section

namespace MathlibExt.Probability.SparseAgreementResolution
open Finset Filter Topology

private noncomputable def score (p : ℕ → ℝ) (n : ℕ) := ∑' i, p i ^ (n+1)

private theorem summ {p : ℕ → ℝ} (nn : ∀ i, 0 ≤ p i) (s : Summable p) (mass : ∑' i, p i = 1)
    (n : ℕ) : Summable (fun i ↦ p i ^ (n+1)) := by
  apply Summable.of_nonneg_of_le (fun i ↦ pow_nonneg (nn i) _) _ s
  intro i; rw [pow_succ]
  have le : p i ≤ 1 := (s.le_tsum i (fun j _ ↦ nn j)).trans_eq mass
  simpa only [one_mul] using mul_le_mul_of_nonneg_right (pow_le_one₀ (nn i) le (n := n)) (nn i)

private theorem tail {p : ℕ → ℝ} (nn : ∀ i, 0 ≤ p i) (dec : Antitone p)
    (s : Summable p) (mass : ∑' i, p i = 1) (k n : ℕ) :
    (∑' i, p (i+k)^(n+1)) ≤ p k^n := by
  have sk := (summable_nat_add_iff k).mpr s
  have h := (summable_nat_add_iff k).mpr (summ nn s mass n)
  have le (i : ℕ) : p (i+k)^(n+1) ≤ p k^n*p (i+k) := by
    rw [pow_succ]; exact mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (nn _) (dec (by omega)) _) (nn _)
  have cmp := h.tsum_le_tsum le (sk.mul_left (p k^n))
  rw [tsum_mul_left] at cmp
  have z := s.sum_add_tsum_nat_add k
  have hi : (∑' i, p (i+k)) ≤ 1 := by
    rw [mass] at z; linarith only [z, sum_nonneg (s := range k) (fun i _ ↦ nn i)]
  exact cmp.trans ((mul_le_mul_of_nonneg_left hi (pow_nonneg (nn _) _)).trans_eq (mul_one _))

private theorem separate {p q : ℕ → ℝ} {ρ C : ℝ} (pn : ∀ i, 0 ≤ p i) (qn : ∀ i, 0 ≤ q i)
    (sp : Summable p) (sq : Summable q) (mp : ∑' i, p i = 1) (mq : ∑' i, q i = 1)
    (dq : Antitone q) (rp : 0 < ρ) (k : ℕ) (same : ∀ i < k, p i = q i)
    (big : q k < p k) (vis : ρ < p k) :
    ∀ᶠ n : ℕ in atTop, C*ρ^n < score p n - score q n := by
  have pk := rp.trans vis
  have lim₁ :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg (qn k) pk.le) ((div_lt_one pk).mpr big)
  have lim₂ :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg rp.le pk.le) ((div_lt_one pk).mpr vis)
  have lim : Tendsto (fun n : ℕ ↦ (q k/p k)^n+C*(ρ/p k)^n) atTop (𝓝 0) := by
    simpa using lim₁.add (lim₂.const_mul C)
  filter_upwards [lim.eventually_lt_const pk] with n hn
  simp only [div_pow] at hn
  have h : q k^n+C*ρ^n < p k^(n+1) := by
    rw [←mul_div_assoc,←add_div,div_lt_iff₀ (pow_pos pk n)] at hn
    rw [pow_succ]; linarith only [hn]
  have P := (summ pn sp mp n).sum_add_tsum_nat_add k
  have Q := (summ qn sq mq n).sum_add_tsum_nat_add k
  have pre : (∑ i ∈ range k,p i^(n+1)) = ∑ i ∈ range k,q i^(n+1) :=
    sum_congr rfl (fun i m ↦ by rw [same i (mem_range.mp m)])
  have s := (summable_nat_add_iff k).mpr (summ pn sp mp n)
  have low := s.le_tsum 0 (fun i _ ↦ pow_nonneg (pn (i+k)) (n+1))
  simp only [zero_add] at low
  dsimp [score]; linarith only [P,Q,pre,low,tail qn dq sq mq k n,h]

/-- **Sparse replica counts recover exactly the atom inventory above an exponential error floor.**
Take two countable probability laws listed in nonincreasing order of atom mass, with
zeros allowed. The agreement probability of $n+1$ independent replicas is the sum of
the $(n+1)$st powers of the masses. Fix a positive resolution $r$. The corresponding
masses agree at every rank where either one exceeds $r$ precisely when the absolute
agreement discrepancies are at most $C r^n$ at unboundedly many replica counts, for
one finite nonnegative constant $C$. This is also equivalent to the bound $r^n$ at
every count. No density or spacing condition is imposed on the successful counts.
The boundary mass $r$ itself need not be recovered. The resolution is informative
for $r<1$; the equivalences do not require this extra restriction.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.2.3, Theorem 2.21, p. 22. Vadhan uses independent repetitions to compare finite events. The
resolution criterion for countably many ranked agreement atoms and sparse readings is proved
here. -/
theorem inventory (p q : ℕ → ℝ) (pn : ∀ i, 0 ≤ p i) (qn : ∀ i, 0 ≤ q i)
    (sp : Summable p) (sq : Summable q) (mp : ∑' i, p i = 1) (mq : ∑' i, q i = 1)
    (dp : Antitone p) (dq : Antitone q) (r : ℝ) (rp : 0 < r) :
    let gap := fun n : ℕ ↦ |(∑' i, p i^(n+1)) - ∑' i, q i^(n+1)|
    let heavy := ∀ i, r < max (p i) (q i) → p i = q i
    ((∃ C : ℝ, 0 ≤ C ∧ ∀ k : ℕ, ∃ n ≥ k, gap n ≤ C*r^n) ↔ heavy) ∧
      (heavy ↔ ∀ n, gap n ≤ r^n) := by
  intro gap heavy
  have hard : (∃ C : ℝ, 0 ≤ C ∧ ∀ k : ℕ, ∃ n ≥ k, gap n ≤ C*r^n) → heavy := by
    rintro ⟨C,_,fit⟩ i
    induction i using Nat.strong_induction_on with
    | ind i ih =>
      intro vis
      have pre (j : ℕ) (hj : j < i) := ih j hj (vis.trans_le (max_le_max (dp hj.le) (dq hj.le)))
      rcases lt_trichotomy (p i) (q i) with l|e|g
      · have z := separate (C := C) qn pn sq sp mq mp dp rp i (fun j hj ↦ (pre j hj).symm) l
          (by rwa [max_eq_right l.le] at vis)
        obtain ⟨K,hK⟩ := eventually_atTop.mp z; obtain ⟨n,nK,c⟩ := fit K
        exact False.elim ((not_lt_of_ge c) ((hK n nK).trans_le (by
          change score q n-score p n≤|score p n-score q n|
          rw [abs_sub_comm]; exact le_abs_self _)))
      · exact e
      · have z := separate (C := C) pn qn sp sq mp mq dq rp i pre g
          (by rwa [max_eq_left g.le] at vis)
        obtain ⟨K,hK⟩ := eventually_atTop.mp z; obtain ⟨n,nK,c⟩ := fit K
        exact False.elim ((not_lt_of_ge c) ((hK n nK).trans_le (le_abs_self _)))
  have easy (h : heavy) (n : ℕ) : gap n ≤ r^n := by
    have upper {a b : ℕ → ℝ} (an : ∀ i, 0≤a i) (bn : ∀ i, 0≤b i) (s : Summable a)
        (t : Summable b) (am : ∑' i, a i=1) (bm : ∑' i, b i=1)
        (eq : ∀ i, r<a i → a i=b i) : score a n ≤ score b n+r^n := by
      have point (i) : a i^(n+1) ≤ b i^(n+1)+r^n*a i := by
        by_cases v : r<a i
        · rw [eq i v]; linarith only [mul_nonneg (pow_nonneg rp.le n) (bn i)]
        · rw [pow_succ]; exact (mul_le_mul_of_nonneg_right
            (pow_le_pow_left₀ (an i) (le_of_not_gt v) n) (an i)).trans
              (le_add_of_nonneg_left (pow_nonneg (bn _) _))
      have B := summ bn t bm n
      have z := (summ an s am n).tsum_le_tsum point (B.add (s.mul_left _))
      simpa only [score,B.tsum_add (s.mul_left _),tsum_mul_left,am,mul_one] using z
    change |score p n-score q n|≤_
    have l := upper pn qn sp sq mp mq (fun i e ↦ h i (e.trans_le (le_max_left ..)))
    have u := upper qn pn sq sp mq mp (fun i e ↦ (h i (e.trans_le (le_max_right ..))).symm)
    exact abs_le.mpr ⟨by linarith only [u],by linarith only [l]⟩
  have sparse (h : ∀ n, gap n ≤ r^n) : ∃ C : ℝ, 0 ≤ C ∧ ∀ k : ℕ, ∃ n ≥ k, gap n ≤ C*r^n :=
    ⟨1,zero_le_one,fun k ↦ ⟨k,le_rfl,by simpa only [one_mul] using h k⟩⟩
  exact ⟨⟨hard,fun h ↦ sparse (easy h)⟩,⟨easy,fun h ↦ hard (sparse h)⟩⟩

end MathlibExt.Probability.SparseAgreementResolution
