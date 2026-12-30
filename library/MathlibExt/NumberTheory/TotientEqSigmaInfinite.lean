/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Nat.Totient
public import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Nat.Choose.Factorization
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Choose
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.GCongr
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Int.CardIntervalMod
import Mathlib.NumberTheory.Primorial
import Mathlib.NumberTheory.EulerProduct.Basic
import Mathlib.NumberTheory.Harmonic.Bounds
import MathlibExt.NumberTheory.DuffinSchaeffer.Overlap.Mertens
import MathlibExt.NumberTheory.PrimeCounting.PrimeReciprocalBounds
import MathlibExt.NumberTheory.SelbergLambdaSquaredBound
import MathlibExt.NumberTheory.PrimeNumberTheoremAP
import MathlibExt.NumberTheory.TotientEqSigmaInfinite.PrimeModulusMean
import MathlibExt.NumberTheory.TotientEqSigmaInfinite.SmallModuli

/-!
# Common values of the totient and divisor-sum functions (Erdős Problem 48)

There are infinitely many pairs of positive integers `(n, m)` with `φ(n) = σ(m)`.
-/

@[expose] public section

namespace MathlibExt.NumberTheory.TotientEqualsSigmaErdosProblem48Wanted

/-!
Source: T. F. Bloom, Erdős Problems, Problem #48, https://www.erdosproblems.com/48 (status PROVED
(LEAN)). UnsolvedMath record UM-30006697 (`EP-48`), dataset ulamai/UnsolvedMath v1.8.0, CC BY 4.0.

Read as infinitely many pairs of positive integers `(n, m)`; this is equivalent to infinitely many
common values, since each value of `φ` is taken finitely often. Compared with the formal-conjectures
statement `ErdosProblems/48.lean` (the same up to the positivity of n and m; no code imported).
-/

/-- Erdős Problem 48: there are infinitely many pairs of positive integers `(n, m)` with
`φ(n) = σ(m)`. -/
def totientEqSigmaInfinite : Prop :=
  {nm : ℕ × ℕ | 0 < nm.1 ∧ 0 < nm.2 ∧ nm.1.totient = ArithmeticFunction.sigma 1 nm.2}.Infinite

end MathlibExt.NumberTheory.TotientEqualsSigmaErdosProblem48Wanted

namespace MathlibExt.NumberTheory.TotientEqSigmaInfinite

open ArithmeticFunction

/-- A positive integer `A` is the value of `φ` at some positive integer as soon as
`∏_{p ∣ A} (p - 1)` divides `A`. -/
private theorem exists_totient_eq_of_prod_sub_one_dvd {A : ℕ} (hA : 0 < A)
    (hdvd : (∏ p ∈ A.primeFactors, (p - 1)) ∣ A) :
    ∃ n, 0 < n ∧ n.totient = A := by
  set P := ∏ p ∈ A.primeFactors, p with hP
  set Q := ∏ p ∈ A.primeFactors, (p - 1) with hQ
  have hQpos : 0 < Q := Finset.prod_pos fun p hp => by
    have := (Nat.prime_of_mem_primeFactors hp).two_le
    omega
  have hPpos : 0 < P := Finset.prod_pos fun p hp => Nat.pos_of_mem_primeFactors hp
  have hAQpos : 0 < A / Q := Nat.div_pos (Nat.le_of_dvd hA hdvd) hQpos
  refine ⟨A / Q * P, Nat.mul_pos hAQpos hPpos, ?_⟩
  have hPf : P.primeFactors = A.primeFactors := Nat.primeFactors_prod_primeFactors A
  have hAQf : (A / Q).primeFactors ⊆ A.primeFactors :=
    Nat.primeFactors_mono (Nat.div_dvd_of_dvd hdvd) hA.ne'
  have hnf : (A / Q * P).primeFactors = A.primeFactors := by
    rw [Nat.primeFactors_mul hAQpos.ne' hPpos.ne', hPf]
    exact Finset.union_eq_right.mpr hAQf
  have key := Nat.totient_mul_prod_primeFactors (A / Q * P)
  rw [hnf, ← hP, ← hQ] at key
  have hAQ : A / Q * Q = A := Nat.div_mul_cancel hdvd
  apply Nat.eq_of_mul_eq_mul_right hPpos
  rw [key]
  calc A / Q * P * Q = A / Q * Q * P := by ring
    _ = A * P := by rw [hAQ]

/-- If infinitely many positive `m` have `σ(m)` a value of `φ` at a positive argument, then
there are infinitely many pairs. -/
private theorem of_infinite_sigma_mem_range_totient
    (h : {m : ℕ | 0 < m ∧ ∃ n, 0 < n ∧ n.totient = sigma 1 m}.Infinite) :
    TotientEqualsSigmaErdosProblem48Wanted.totientEqSigmaInfinite := by
  classical
  set S := {m : ℕ | 0 < m ∧ ∃ n, 0 < n ∧ n.totient = sigma 1 m}
  let f : ℕ → ℕ × ℕ := fun m =>
    if hm : m ∈ S then (Classical.choose hm.2, m) else (0, m)
  have hinj : Set.InjOn f S := by
    intro a _ b _ hab
    have := congrArg Prod.snd hab
    simpa [f, apply_dite Prod.snd] using this
  have himage : f '' S ⊆
      {nm : ℕ × ℕ | 0 < nm.1 ∧ 0 < nm.2 ∧ nm.1.totient = sigma 1 nm.2} := by
    rintro _ ⟨m, hm, rfl⟩
    have hspec := Classical.choose_spec hm.2
    simp only [f, hm, ↓reduceDIte]
    exact ⟨hspec.1, hm.1, hspec.2⟩
  exact Set.Infinite.mono himage (Set.Infinite.image hinj h)

/-- `σ` of a product of distinct primes is the product of the `q + 1`. -/
private theorem sigma_prod_primes (Q : Finset ℕ) (hQ : ∀ q ∈ Q, q.Prime) :
    sigma 1 (∏ q ∈ Q, q) = ∏ q ∈ Q, (q + 1) := by
  rw [IsMultiplicative.map_prod_of_prime isMultiplicative_sigma Q hQ]
  refine Finset.prod_congr rfl fun q hq => ?_
  have := sigma_one_apply_prime_pow (i := 1) (hQ q hq)
  simp only [pow_one] at this
  rw [this]
  simp [Finset.sum_range_succ, add_comm]

/-- Infinitely many positive `m` have `σ(m)` equal to `φ(n)` for some positive `n`, provided that
for every bound `N` there is a nonempty finite set `Q` of primes above `N` such that
`A = ∏_{q ∈ Q} (q + 1)` is divisible by `∏_{p ∣ A} (p - 1)`. -/
private theorem infinite_sigma_mem_range_totient_of_prime_finsets
    (h : ∀ N : ℕ, ∃ Q : Finset ℕ, Q.Nonempty ∧ (∀ q ∈ Q, q.Prime ∧ N < q) ∧
      (∏ p ∈ (∏ q ∈ Q, (q + 1)).primeFactors, (p - 1)) ∣ ∏ q ∈ Q, (q + 1)) :
    {m : ℕ | 0 < m ∧ ∃ n, 0 < n ∧ n.totient = sigma 1 m}.Infinite := by
  apply Set.infinite_of_forall_exists_gt
  intro N
  obtain ⟨Q, ⟨q₀, hq₀⟩, hQ, hdvd⟩ := h N
  have hpos : 0 < ∏ q ∈ Q, q := Finset.prod_pos fun q hq => (hQ q hq).1.pos
  have hApos : 0 < ∏ q ∈ Q, (q + 1) := Finset.prod_pos fun q _ => Nat.succ_pos q
  obtain ⟨n, hn, hφ⟩ := exists_totient_eq_of_prod_sub_one_dvd hApos hdvd
  refine ⟨∏ q ∈ Q, q, ⟨hpos, n, hn, ?_⟩, ?_⟩
  · rw [hφ, sigma_prod_primes Q fun q hq => (hQ q hq).1]
  · exact lt_of_lt_of_le (hQ q₀ hq₀).2 (Nat.le_of_dvd hpos (Finset.dvd_prod_of_mem _ hq₀))

open Finset

private noncomputable def mass (S : Finset ℕ) : ℝ := ∑ r ∈ S, (r : ℝ)⁻¹

private def smoothShift (Y q : ℕ) : Prop := ∀ p ∈ (q + 1).primeFactors, p ≤ Y

private instance decidableSmoothShift (Y q : ℕ) : Decidable (smoothShift Y q) := by
  unfold smoothShift
  infer_instance

private noncomputable def pool (N X Y : ℕ) : Finset ℕ :=
  (Ioo N X).filter fun q => q.Prime ∧ smoothShift Y q

private def hits (S : Finset ℕ) (r : ℕ) : Finset ℕ := S.filter fun q => r ∣ q + 1

private def closedAbove (F : Finset ℕ) (Y : ℕ) : Prop :=
  ∀ r ∈ F, ∀ p : ℕ, p.Prime → p ≤ Y → r ∣ p - 1 → p ∈ F

private theorem cover_of_hits (Q F : Finset ℕ) (Y : ℕ)
    (hF : closedAbove F Y)
    (hs : ∀ q ∈ Q, ∀ p ∈ (q + 1).primeFactors, p ≤ Y ∧ p ∉ F)
    (hc : ∀ r : ℕ, r.Prime → r ≤ Y → r ∉ F → 2 * Y ≤ r * (hits Q r).card) :
    (∏ p ∈ (∏ q ∈ Q, (q + 1)).primeFactors, (p - 1)) ∣ ∏ q ∈ Q, (q + 1) := by
  let A := ∏ q ∈ Q, (q + 1)
  have hA : 0 < A := prod_pos fun _ _ => Nat.succ_pos _
  have hs' (p : ℕ) (hp : p ∈ A.primeFactors) : p ≤ Y ∧ p ∉ F := by
    have ht := Nat.prime_of_mem_primeFactors hp
    obtain ⟨q, hq, hdiv⟩ := (ht.prime.dvd_finsetProd_iff (S := Q) (· + 1)).mp
      (Nat.dvd_of_mem_primeFactors hp)
    exact hs q hq p (Nat.mem_primeFactors.mpr ⟨ht, hdiv, Nat.succ_ne_zero _⟩)
  have hpos (p : ℕ) (hp : p ∈ A.primeFactors) : 0 < p - 1 :=
    Nat.sub_pos_of_lt (Nat.prime_of_mem_primeFactors hp).one_lt
  have hd : (∏ p ∈ A.primeFactors, (p - 1)) ∣ Y.factorial := by
    have ht : A.primeFactors.image (· - 1) ⊆ Ico 1 (Y + 1) := by
      intro k hk
      obtain ⟨p, hp, rfl⟩ := mem_image.mp hk
      exact mem_Ico.mpr ⟨hpos p hp, Nat.lt_succ_of_le ((Nat.sub_le _ _).trans (hs' p hp).1)⟩
    have hinj : Set.InjOn (fun p : ℕ => p - 1) (A.primeFactors : Set ℕ) := by
      intro p hp t ht h
      have := hpos p hp
      have := hpos t ht
      dsimp at h
      omega
    have hu := prod_dvd_prod_of_subset _ _ (fun n : ℕ => n) ht
    rwa [prod_image hinj, prod_Ico_id_eq_factorial] at hu
  have hd0 := (prod_pos hpos).ne'
  apply (Nat.factorization_prime_le_iff_dvd hd0 hA.ne').mp
  intro r hr
  by_cases hx : ∃ p ∈ A.primeFactors, r ∣ p - 1
  · obtain ⟨p, hp, h⟩ := hx
    obtain ⟨hle, hn⟩ := hs' p hp
    have hry := (Nat.le_of_dvd (hpos p hp) h).trans ((Nat.sub_le p 1).trans hle)
    have hrf : r ∉ F := fun hf => hn (hF r hf p (Nat.prime_of_mem_primeFactors hp) hle h)
    refine ((Nat.factorization_le_iff_dvd hd0 (Nat.factorial_pos Y).ne').mpr hd r).trans ?_
    refine (Nat.factorization_factorial_le_div_pred hr Y).trans
      (le_trans ?_ (b := (hits Q r).card) ?_)
    · apply Nat.le_of_mul_le_mul_left _ hr.pos
      have ht := Nat.div_mul_le_self Y (r - 1)
      have hu := Nat.mul_le_mul_left (Y / (r - 1)) (show r ≤ 2 * (r - 1) by
        have := hr.two_le
        omega)
      rw [mul_comm (Y / (r - 1)) r, mul_left_comm (Y / (r - 1))] at hu
      exact le_trans hu ((Nat.mul_le_mul_left 2 ht).trans (hc r hr hry hrf))
    · rw [hits, card_filter, Nat.factorization_prod_apply (fun q _ => Nat.succ_ne_zero q)]
      refine sum_le_sum fun q _ => ?_
      split_ifs with hdq
      · exact hr.factorization_pos_of_dvd (Nat.succ_ne_zero q) hdq
      · exact Nat.zero_le _
  · have hnd : ¬r ∣ ∏ p ∈ A.primeFactors, (p - 1) :=
      mt (hr.prime.dvd_finsetProd_iff _).mp hx
    rw [Nat.factorization_eq_zero_of_not_dvd hnd]
    exact Nat.zero_le _

private theorem remove_hits_bound (S F : Finset ℕ) (X r : ℕ)
    (hS : ∀ q ∈ S, q < X) (hp : ∀ p ∈ F, p.Prime) (hr : r.Prime) (h : r ∉ F) :
    let Q := S.filter fun q => ∀ p ∈ F, ¬ p ∣ q + 1
    (r : ℝ) * (hits S r).card ≤ r * ((hits Q r).card : ℝ) + (X : ℝ) * mass F := by
  let Q := S.filter fun q => ∀ p ∈ F, ¬ p ∣ q + 1
  have hbound (p : ℕ) (hpf : p ∈ F) :
      (r : ℝ) * (hits S (r * p)).card ≤ (X : ℝ) * (p : ℝ)⁻¹ := by
    have hpp := hp p hpf
    have hrp := Nat.mul_pos hr.pos hpp.pos
    have hle : (hits S (r * p)).card ≤ (Icc 1 (X / (r * p))).card := by
      apply card_le_card_of_injOn (fun q => (q + 1) / (r * p))
      · intro q hq
        obtain ⟨hs, hd⟩ := mem_filter.mp hq
        exact mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd (Nat.succ_pos _) hd) hrp,
          Nat.div_le_div_right (hS q hs)⟩
      · intro q hq k hk he
        have := congrArg (· * (r * p)) he
        dsimp at this
        rw [Nat.div_mul_cancel (mem_filter.mp hq).2,
          Nat.div_mul_cancel (mem_filter.mp hk).2] at this
        exact Nat.succ.inj this
    rw [Nat.card_Icc, Nat.add_sub_cancel] at hle
    rw [← div_eq_mul_inv, le_div_iff₀ (by exact_mod_cast hpp.pos : (0 : ℝ) < p)]
    have hd := Nat.mul_le_of_le_div _ _ _ hle
    rw [← mul_assoc, mul_comm _ r] at hd
    exact_mod_cast hd
  have hsub : hits S r ⊆ hits Q r ∪ F.biUnion (fun p => hits S (r * p)) := by
    intro q hq
    obtain ⟨hs, hd⟩ := mem_filter.mp hq
    by_cases hm : ∀ p ∈ F, ¬p ∣ q + 1
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_filter.mpr ⟨hs, hm⟩, hd⟩)
    push Not at hm
    obtain ⟨p, hpf, hpd⟩ := hm
    have hco := (Nat.coprime_primes hr (hp p hpf)).mpr (fun he => h (he ▸ hpf))
    exact mem_union_right _ (mem_biUnion.mpr
      ⟨p, hpf, mem_filter.mpr ⟨hs, hco.mul_dvd_of_dvd_of_dvd hd hpd⟩⟩)
  have hle := (card_le_card hsub).trans ((card_union_le _ _).trans
    (Nat.add_le_add_left card_biUnion_le _))
  have hcast := mul_le_mul_of_nonneg_left (Nat.cast_le (α := ℝ) |>.mpr hle) (Nat.cast_nonneg r)
  rw [Nat.cast_add, Nat.cast_sum, mul_add, Finset.mul_sum] at hcast
  unfold mass
  rw [Finset.mul_sum]
  exact hcast.trans (add_le_add le_rfl (sum_le_sum hbound))

private theorem prune_pool (N W Y : ℕ) (F : Finset ℕ) (hY : 2 ≤ Y) (h2 : 2 ∉ F)
    (hp : ∀ p ∈ F, p.Prime) (hF : closedAbove F Y)
    (hc : ∀ r : ℕ, r.Prime → r ≤ Y → r ∉ F →
      2 * (Y : ℝ) + W * mass F < ((hits (pool N (r * W) Y) r).card : ℝ)) :
    ∃ Q : Finset ℕ, Q.Nonempty ∧ (∀ q ∈ Q, q.Prime ∧ N < q) ∧
      (∏ p ∈ (∏ q ∈ Q, (q + 1)).primeFactors, (p - 1)) ∣ ∏ q ∈ Q, (q + 1) := by
  let Q := (pool N (Y * W) Y).filter fun q => ∀ p ∈ F, ¬p ∣ q + 1
  have hk (r : ℕ) (hr : r.Prime) (hry : r ≤ Y) (hrf : r ∉ F) :
      2 * Y ≤ r * (hits Q r).card := by
    let Q' := (pool N (r * W) Y).filter fun q => ∀ p ∈ F, ¬p ∣ q + 1
    have hsub : hits Q' r ⊆ hits Q r := by
      apply filter_subset_filter
      apply filter_subset_filter
      unfold pool
      apply filter_subset_filter
      exact Ioo_subset_Ioo (by rfl) (Nat.mul_le_mul_right W hry)
    have hl := mul_lt_mul_of_pos_left (hc r hr hry hrf) (show (0 : ℝ) < r by exact_mod_cast hr.pos)
    have hlt := hl.trans_le (remove_hits_bound (pool N (r * W) Y) F (r * W) r
      (fun _ hq => (mem_Ioo.mp (mem_filter.mp hq).1).2) hp hr hrf)
    rw [mul_add, Nat.cast_mul, mul_assoc (r : ℝ) (W : ℝ)] at hlt
    have hl' : (r : ℝ) * (2 * Y) ≤ r * ((hits Q' r).card : ℝ) := (lt_of_add_lt_add_right hlt).le
    have hl'' : r * (2 * Y) ≤ r * (hits Q' r).card := by exact_mod_cast hl'
    exact (Nat.le_mul_of_pos_left _ hr.pos).trans
      (hl''.trans (Nat.mul_le_mul_left r (card_le_card hsub)))
  refine ⟨Q, ?_, ?_, cover_of_hits Q F Y hF ?_ hk⟩
  · have hx := hk 2 Nat.prime_two hY h2
    obtain ⟨q, hq⟩ := card_pos.mp (show 0 < (hits Q 2).card by omega)
    exact ⟨q, (mem_filter.mp hq).1⟩
  · intro q hq
    obtain ⟨hi, hpr, _⟩ := mem_filter.mp (mem_filter.mp hq).1
    exact ⟨hpr, (mem_Ioo.mp hi).1⟩
  · intro q hq p hpm
    obtain ⟨hs, he⟩ := mem_filter.mp hq
    exact ⟨(mem_filter.mp hs).2.2 p hpm, fun hpf => he p hpf (Nat.dvd_of_mem_primeFactors hpm)⟩

open Filter Topology

private noncomputable def wt (a : ℝ) (p : ℕ) := (p : ℝ) ^ (-a - 1)

private lemma wt_nonneg (a : ℝ) (p : ℕ) : 0 ≤ wt a p := by unfold wt; positivity

private lemma mul_wt (a : ℝ) {d : ℕ} (h : 0 < d) :
    (d : ℝ) * wt a d = (d : ℝ) ^ (-a) := by
  have hd : (0 : ℝ) < d := by exact_mod_cast h
  unfold wt
  rw [Real.rpow_sub hd, Real.rpow_one]
  field_simp

private lemma contraction {a : ℝ} (ha : 0 < a) :
    ∃ M : ℕ, 2 ≤ M ∧ 2 ∣ M ∧ ∃ ρ : ℝ, 0 ≤ ρ ∧ ρ < 1 ∧ ∀ d : ℕ, 2 ≤ d →
      ∀ T : Finset ℕ, (∀ t ∈ T, 0 < t ∧ Nat.gcd (d * t) M = d) →
        (d : ℝ) ^ (-a) * (∑ t ∈ T, wt a t) ≤ ρ := by
  let u := (2 : ℝ) ^ (-a)
  have hu : u < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have hu0 : 0 < u := by unfold u; positivity
  let ρ := (1 + u) / 2
  have huρ : u < ρ := by unfold ρ; linarith
  have hρ : 0 < ρ := hu0.trans huρ
  have hsum : Summable (wt a) := Real.summable_nat_rpow.mpr (by linarith)
  obtain ⟨s, hs⟩ := summable_iff_vanishing.mp hsum (Set.Iio (ρ - u))
    (Iio_mem_nhds (sub_pos.mpr huρ))
  have hlim : Tendsto (fun n : ℕ => (n : ℝ) ^ (-a) * ∑' t, wt a t) atTop (𝓝 0) := by
    simpa using ((tendsto_rpow_neg_atTop ha).comp tendsto_natCast_atTop_atTop).mul_const
      (∑' t, wt a t)
  obtain ⟨B, hB⟩ := eventually_atTop.1 (hlim.eventually (gt_mem_nhds hρ))
  let K := B + s.sup id + 2
  have hK : 2 ≤ K := by unfold K; omega
  let M := (K * K).factorial
  have hm : 2 ∣ M := Nat.dvd_factorial (by decide) (by nlinarith)
  refine ⟨M, Nat.le_of_dvd (Nat.factorial_pos _) hm, hm, ρ, hρ.le, by unfold ρ; linarith, ?_⟩
  intro d hd T hT
  have hd0 : 0 < (d : ℝ) := by exact_mod_cast (show 0 < d by omega)
  by_cases hdk : K < d
  · have hh : (d : ℝ) ^ (-a) * (∑' t, wt a t) < ρ := hB d (by unfold K at hdk; omega)
    exact (mul_le_mul_of_nonneg_left (hsum.sum_le_tsum T fun i _ => wt_nonneg a i)
      (by positivity : 0 ≤ (d : ℝ) ^ (-a))).trans hh.le
  have hdis : Disjoint (T.erase 1) s := by
    refine disjoint_left.mpr fun t ht hts => ?_
    obtain ⟨hne, htT⟩ := mem_erase.mp ht
    obtain ⟨ht0, he⟩ := hT t htT
    have htk : t ≤ K := by
      have h : t ≤ s.sup id := le_sup (f := id) hts
      unfold K
      omega
    have hd' : 0 < d := by omega
    have hdvd : d * t ∣ M := Nat.dvd_factorial (by positivity) (Nat.mul_le_mul (by omega) htk)
    rw [Nat.gcd_eq_left hdvd] at he
    exact hne (Nat.eq_of_mul_eq_mul_left hd' (he.trans (mul_one d).symm))
  have htail : (∑ t ∈ T.erase 1, wt a t) < ρ - u := hs _ hdis
  have hfull : (∑ t ∈ T, wt a t) ≤ 1 + ∑ t ∈ T.erase 1, wt a t := by
    by_cases h1 : 1 ∈ T
    · rw [← add_sum_erase T (wt a) h1]
      simp [wt]
    · rw [erase_eq_of_notMem h1]; linarith
  have hd1 : (d : ℝ) ^ (-a) ≤ u := Real.rpow_le_rpow_of_nonpos (by norm_num)
    (by exact_mod_cast hd) (by linarith)
  calc
    _ ≤ u * (1 + ∑ t ∈ T.erase 1, wt a t) := mul_le_mul hd1 hfull
      (sum_nonneg (fun _ _ => wt_nonneg _ _)) hu0.le
    _ ≤ ρ := by
      have := mul_le_of_le_one_left (sum_nonneg (s := T.erase 1) (fun t _ => wt_nonneg a t)) hu.le
      linarith

private lemma chain_set {M Y : ℕ} {E : Finset ℕ}
    (he : ∀ e ∈ E, e.Prime ∧ M < e ∧ e ≤ Y) :
    ∃ F : Finset ℕ, E ⊆ F ∧ (∀ p ∈ F, p.Prime ∧ M < p ∧ p ≤ Y) ∧
      closedAbove F Y ∧ ∀ p ∈ F, p ∉ E → ∃ r ∈ F, r ∣ p - 1 := by
  let R (r p : ℕ) := p.Prime ∧ M < p ∧ p ≤ Y ∧ r ∣ p - 1
  let P (p : ℕ) := ∃ e ∈ E, Relation.ReflTransGen R e p
  classical
  let F := (Ioc M Y).filter P
  have hspec {p} (hp : P p) : p.Prime ∧ M < p ∧ p ≤ Y := by
    obtain ⟨e, he', h⟩ := hp
    cases h with
    | refl => exact he _ he'
    | tail _ h => exact ⟨h.1, h.2.1, h.2.2.1⟩
  have hmem {p} (hp : P p) : p ∈ F := mem_filter.mpr ⟨mem_Ioc.mpr (hspec hp).2, hp⟩
  refine ⟨F, fun e h => hmem ⟨e, h, .refl⟩, fun _ h => hspec (mem_filter.mp h).2, ?_, ?_⟩
  · intro r hr p hp hy hd
    have hmr := (mem_Ioc.mp (mem_filter.mp hr).1).1
    have hrp := Nat.le_of_dvd (Nat.sub_pos_of_lt hp.one_lt) hd
    obtain ⟨e, hE, h⟩ := (mem_filter.mp hr).2
    exact hmem ⟨e, hE, h.tail ⟨hp, by omega, hy, hd⟩⟩
  · intro p hp hn
    obtain ⟨e, hE, h⟩ := (mem_filter.mp hp).2
    cases h with
    | refl => exact (hn hE).elim
    | tail h h' => exact ⟨_, hmem ⟨e, hE, h⟩, h'.2.2.2⟩

private def classBound (a W : ℝ) (F : Finset ℕ) (M : ℕ) : Prop :=
  ∀ S ⊆ F, (∀ i ∈ S, ∀ j ∈ S, i ≡ j [MOD M]) → (∑ i ∈ S, wt a i) ≤ W

private lemma split_classes {a W : ℝ} {M d : ℕ} {F S : Finset ℕ}
    (hM : 0 < M) (hd : d ∣ M) (hW : classBound a W F M) (hs : S ⊆ F)
    (hc : ∀ i ∈ S, ∀ j ∈ S, i ≡ j [MOD M / d]) :
    (∑ i ∈ S, wt a i) ≤ d * W := by
  let n := M / d
  have hd0 := Nat.pos_of_dvd_of_pos hd hM
  have hn : 0 < n := Nat.div_pos (Nat.le_of_dvd hM hd) hd0
  have hdn : d * n = M := Nat.mul_div_cancel' hd
  have hnM : n ∣ M := ⟨d, by rw [mul_comm]; exact hdn.symm⟩
  let f (i : ℕ) := i % M / n
  have hf : ∀ i ∈ S, f i ∈ range d := by
    intro i _
    rw [mem_range, show f i = _ from rfl, Nat.div_lt_iff_lt_mul hn, hdn]
    exact Nat.mod_lt i hM
  rw [← sum_fiberwise_of_maps_to hf (wt a)]
  apply le_trans (b := ∑ _j ∈ range d, W) _ (by simp)
  refine sum_le_sum fun j _ => hW _ (Subset.trans (filter_subset _ _) hs) ?_
  intro i hi k hk
  obtain ⟨his, hfi⟩ := mem_filter.mp hi
  obtain ⟨hks, hfk⟩ := mem_filter.mp hk
  have he := hfi.trans hfk.symm
  change i % M / n = k % M / n at he
  have hc' : i % n = k % n := hc i his k hks
  have hi' := Nat.div_add_mod (i % M) n
  have hk' := Nat.div_add_mod (k % M) n
  rw [Nat.mod_mod_of_dvd _ hnM, he, hc'] at hi'
  rw [Nat.mod_mod_of_dvd _ hnM] at hk'
  exact hi'.symm.trans hk'

private lemma fixed_multiplier {a W : ℝ} {M d k : ℕ} {F S : Finset ℕ} (ha : 0 < a)
    (hM : 0 < M) (hg : Nat.gcd k M = d) (hW : classBound a W F M)
    (hc : ∀ i ∈ S, ∀ j ∈ S, i ≡ j [MOD M])
    (r : ℕ → ℕ) (hr : ∀ p ∈ S, r p ∈ F ∧ 0 < k * r p ∧ k * r p + 1 = p) :
    (∑ p ∈ S, wt a p) ≤ wt a k * (d * W) := by
  have hj : Set.InjOn r (S : Set ℕ) := by
    intro p hp q hq he
    exact (hr p hp).2.2.symm.trans ((congrArg (fun x => k * x + 1) he).trans (hr q hq).2.2)
  have hb : (∑ i ∈ S.image r, wt a i) ≤ d * W := by
    refine split_classes hM (hg ▸ Nat.gcd_dvd_right k M) hW ?_ ?_
    · intro i hi
      obtain ⟨p, hp, rfl⟩ := mem_image.mp hi
      exact (hr p hp).1
    · intro i hi j hj'
      obtain ⟨p, hp, rfl⟩ := mem_image.mp hi
      obtain ⟨q, hq, rfl⟩ := mem_image.mp hj'
      have h := hc p hp q hq
      rw [← (hr p hp).2.2, ← (hr q hq).2.2] at h
      rw [← hg, Nat.gcd_comm]
      exact Nat.ModEq.cancel_left_div_gcd hM (Nat.ModEq.add_right_cancel (Nat.ModEq.refl 1) h)
  rw [sum_image hj] at hb
  apply le_trans _ (mul_le_mul_of_nonneg_left hb (wt_nonneg a k))
  rw [Finset.mul_sum]
  refine sum_le_sum fun p hp => ?_
  obtain ⟨_, hkp, he⟩ := hr p hp
  unfold wt
  rw [← Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _), ← Nat.cast_mul]
  exact Real.rpow_le_rpow_of_nonpos (by exact_mod_cast hkp)
    (by exact_mod_cast (show k * r p ≤ p by omega)) (by linarith)

private lemma class_step {a ρ W : ℝ} {M Y : ℕ} {F S : Finset ℕ}
    (ha : 0 < a) (hρ : 0 ≤ ρ) (h0 : 0 ≤ W) (hW : classBound a W F M)
    (hM : 2 ≤ M) (h2 : 2 ∣ M)
    (hc : ∀ d : ℕ, 2 ≤ d → ∀ T : Finset ℕ, (∀ t ∈ T, 0 < t ∧ Nat.gcd (d * t) M = d) →
      (d : ℝ) ^ (-a) * (∑ t ∈ T, wt a t) ≤ ρ)
    (hf : ∀ p ∈ F, p.Prime ∧ M < p ∧ p ≤ Y) (hs : S ⊆ F)
    (hprev : ∀ p ∈ S, ∃ r ∈ F, r ∣ p - 1)
    (hcon : ∀ i ∈ S, ∀ j ∈ S, i ≡ j [MOD M]) :
    ∑ p ∈ S, wt a p ≤ ρ * W := by
  obtain h | ⟨b, hb⟩ := S.eq_empty_or_nonempty
  · rw [h, sum_empty]; exact mul_nonneg hρ h0
  have hM0 : 0 < M := by omega
  let d := Nat.gcd (b - 1) M
  obtain ⟨hbpr, hmb, _⟩ := hf b (hs hb)
  have hd : 2 ≤ d := by
    obtain ⟨j, hj⟩ := hbpr.odd_of_ne_two (by omega)
    exact Nat.le_of_dvd (Nat.gcd_pos_of_pos_right _ hM0)
      (Nat.dvd_gcd (show 2 ∣ b - 1 from ⟨j, by omega⟩) h2)
  have hex : ∀ p ∈ S, ∃ t r : ℕ, r ∈ F ∧ 0 < t ∧ (d * t).gcd M = d ∧
      0 < d * t * r ∧ d * t * r + 1 = p := by
    intro p hp
    have hpp := (hf p (hs hp)).1.one_lt
    obtain ⟨r, hr, k, hk⟩ := hprev p hp
    rw [mul_comm] at hk
    have hco := Nat.coprime_of_lt_prime hM0.ne' (hf r hr).2.1 (hf r hr).1
    have hg : k.gcd M = d := by
      rw [← hco.gcd_mul_right_cancel k, ← hk]
      exact ((hcon p hp b hb).sub_right hpp.le hbpr.one_lt.le).gcd_eq
    have hdk : d ∣ k := hg ▸ Nat.gcd_dvd_left k M
    obtain ⟨t, rfl⟩ := hdk
    have ht : 0 < t := Nat.pos_of_ne_zero (fun h => by simp [h] at hk; omega)
    exact ⟨t, r, hr, ht, hg, by omega, by omega⟩
  choose! t r ht using hex
  let T := S.image t
  have hT : ∀ u ∈ T, 0 < u ∧ (d * u).gcd M = d := by
    intro u hu
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hu
    exact ⟨(ht i hi).2.1, (ht i hi).2.2.1⟩
  rw [← sum_fiberwise_of_maps_to (g := t) (t := T) (fun i hi => mem_image_of_mem t hi) (wt a)]
  calc
    _ ≤ ∑ u ∈ T, wt a (d * u) * (d * W) := by
      refine sum_le_sum fun u hu => fixed_multiplier ha hM0 (hT u hu).2 hW ?_ r ?_
      · intro i hi j hj
        exact hcon i (mem_filter.mp hi).1 j (mem_filter.mp hj).1
      · intro p hp
        obtain ⟨hp', rfl⟩ := mem_filter.mp hp
        exact ⟨(ht p hp').1, (ht p hp').2.2.2⟩
    _ = (d : ℝ) ^ (-a) * (∑ u ∈ T, wt a u) * W := by
      rw [Finset.mul_sum, Finset.sum_mul]
      refine sum_congr rfl fun u _ => ?_
      have hu : wt a (d * u) = wt a d * wt a u := by
        simp only [wt, Nat.cast_mul, Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _)]
      rw [hu, ← mul_wt a (show 0 < d by omega)]
      ring
    _ ≤ ρ * W := mul_le_mul_of_nonneg_right (hc d hd T hT) h0

private lemma class_max {a : ℝ} {F : Finset ℕ} {M : ℕ} (hm : 0 < M) :
    ∃ (W : ℝ) (S : Finset ℕ), 0 ≤ W ∧ S ⊆ F ∧ (∀ i ∈ S, ∀ j ∈ S, i ≡ j [MOD M]) ∧
      W = ∑ p ∈ S, wt a p ∧ classBound a W F M ∧ (∑ p ∈ F, wt a p) ≤ M * W := by
  let A (b : ℕ) := F.filter fun p => p % M = b
  let w (b : ℕ) := ∑ p ∈ A b, wt a p
  obtain ⟨b, _, hb⟩ := exists_max_image (range M) w (nonempty_range_iff.mpr hm.ne')
  refine ⟨w b, A b, sum_nonneg fun i _ => wt_nonneg a i, filter_subset _ _, ?_, rfl, ?_, ?_⟩
  · intro i hi j hj
    exact (mem_filter.mp hi).2.trans (mem_filter.mp hj).2.symm
  · intro S hs hc
    obtain h | ⟨i, hi⟩ := S.eq_empty_or_nonempty
    · rw [h, sum_empty]; exact sum_nonneg fun _ _ => wt_nonneg a _
    apply le_trans _ (hb (i % M) (mem_range.mpr (Nat.mod_lt _ hm)))
    exact sum_le_sum_of_subset_of_nonneg (fun p hp => mem_filter.mpr ⟨hs hp, hc p hp i hi⟩)
      fun p _ _ => wt_nonneg _ p
  · rw [← sum_fiberwise_of_maps_to (g := (· % M)) (t := range M)
      (fun _ _ => mem_range.mpr (Nat.mod_lt _ hm)) (wt a)]
    exact (sum_le_sum hb).trans (by simp)

private theorem chain_bound {a : ℝ} (ha : 0 < a) :
    ∃ M : ℕ, 2 ≤ M ∧ ∃ C : ℝ, 1 ≤ C ∧ ∀ (Y : ℕ) (E : Finset ℕ),
      (∀ e ∈ E, e.Prime ∧ M < e ∧ e ≤ Y) →
      ∃ F : Finset ℕ, E ⊆ F ∧ (∀ p ∈ F, p.Prime ∧ M < p ∧ p ≤ Y) ∧
        closedAbove F Y ∧ mass F ≤ C * (Y : ℝ) ^ a * mass E := by
  obtain ⟨M, hm, h2, ρ, hρ0, hρ, hc⟩ := contraction ha
  have hM0 : 0 < M := by omega
  have hden : 0 < 1 - ρ := by linarith
  have hm' : (2 : ℝ) ≤ M := by exact_mod_cast hm
  refine ⟨M, hm, M / (1 - ρ), (le_div_iff₀ hden).mpr (by linarith), ?_⟩
  intro Y E he
  obtain ⟨F, hef, hf, hclosed, hprev⟩ := chain_set he
  refine ⟨F, hef, hf, hclosed, ?_⟩
  obtain ⟨W, S, h0, hs, hcon, hW, hw, hsum⟩ := class_max (F := F) (a := a) hM0
  have hstep : ∑ p ∈ S \ E, wt a p ≤ ρ * W := by
    apply class_step ha hρ0 h0 hw hm h2 hc hf (Subset.trans sdiff_subset hs)
    · intro p hp
      exact hprev p (hs (mem_sdiff.mp hp).1) (mem_sdiff.mp hp).2
    · intro i hi j hj
      exact hcon i (mem_sdiff.mp hi).1 j (mem_sdiff.mp hj).1
  have hseed : ∑ p ∈ S ∩ E, wt a p ≤ mass E := by
    apply le_trans (b := ∑ p ∈ E, wt a p)
    · exact sum_le_sum_of_subset_of_nonneg inter_subset_right fun p _ _ => wt_nonneg a p
    refine sum_le_sum fun p hp => ?_
    have hp1 : (1 : ℝ) < p := by exact_mod_cast (he p hp).1.one_lt
    rw [wt, Real.rpow_sub (by linarith : (0 : ℝ) < p), Real.rpow_one, div_eq_mul_inv]
    exact mul_le_of_le_one_left (by positivity)
      (Real.rpow_le_one_of_one_le_of_nonpos hp1.le (by linarith))
  have hwb : W ≤ mass E / (1 - ρ) := by
    rw [le_div_iff₀ hden]
    have hsplit := sum_inter_add_sum_sdiff S E (wt a)
    linarith
  have hres : mass F ≤ (Y : ℝ) ^ a * (∑ p ∈ F, wt a p) := by
    rw [mass, Finset.mul_sum]
    refine sum_le_sum fun p hp => ?_
    have hp0 : (0 : ℝ) < p := by exact_mod_cast (hf p hp).1.pos
    apply le_trans (b := (p : ℝ) ^ a * wt a p)
    · rw [wt, ← Real.rpow_add hp0, show a + (-a - 1) = -1 by ring, Real.rpow_neg_one]
    · exact mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow hp0.le (by exact_mod_cast (hf p hp).2.2) ha.le) (wt_nonneg a p)
  refine hres.trans (le_trans (mul_le_mul_of_nonneg_left
    (hsum.trans (mul_le_mul_of_nonneg_left hwb (Nat.cast_nonneg M))) (by positivity)) ?_)
  exact le_of_eq (by ring)

section Sift

open MathlibExt.SelbergSieve Real

private def largePart (H Z : ℕ) := ∏ p ∈ Z.primesLE \ H.primesLE, p

private def quad (r H Z t : ℕ) :=
  (r * (t + 1) - 1) * (primorial H * (t + 1) + largePart H Z)

private def quadRoots (r H Z d : ℕ) [NeZero d] : Finset (ZMod d) :=
  univ.filter fun t => (r * (t + 1) - 1) * (primorial H * (t + 1) + largePart H Z) = 0

private noncomputable def localRate (r H Z : ℕ) : ArithmeticFunction ℝ where
  toFun d := if hd : d = 0 then 0 else by
    let : NeZero d := ⟨hd⟩
    exact ((quadRoots r H Z d).card : ℝ) / d
  map_zero' := by simp

private lemma localRate_val (r H Z d : ℕ) [NeZero d] :
    localRate r H Z d = ((quadRoots r H Z d).card : ℝ) / d := by
  simp [localRate, NeZero.ne d]

private lemma localRate_mul (r H Z : ℕ) : (localRate r H Z).IsMultiplicative := by
  refine ⟨?_, ?_⟩
  · have h : quadRoots r H Z 1 = univ := by simp [quadRoots, Subsingleton.elim (_ : ZMod 1) 0]
    simp [localRate_val, h]
  intro m n h
  by_cases hm : m = 0
  · simp [hm]
  by_cases hn : n = 0
  · simp [hn]
  let : NeZero m := ⟨hm⟩
  let : NeZero n := ⟨hn⟩
  have he : (quadRoots r H Z (m * n)).card =
      ((quadRoots r H Z m) ×ˢ (quadRoots r H Z n)).card := by
    let e := ZMod.chineseRemainder h
    refine card_equiv e.toEquiv fun t => ?_
    simp only [quadRoots, mem_product, mem_filter, mem_univ, true_and]
    rw [← e.map_eq_zero_iff]
    simp [Prod.ext_iff]
  rw [localRate_val, he, card_product, localRate_val, localRate_val, Nat.cast_mul,
    Nat.cast_mul, div_mul_div_comm]

private lemma largePart_dvd {H Z p : ℕ} (hp : p.Prime) (hz : p ≤ Z) :
    p ∣ largePart H Z ↔ H < p := by
  refine ⟨fun hd => ?_, fun h => dvd_prod_of_mem (fun n : ℕ => n)
    (mem_sdiff.mpr ⟨Nat.mem_primesLE.mpr ⟨hz,hp⟩, fun hh => h.not_ge (Nat.mem_primesLE.mp hh).1⟩)⟩
  obtain ⟨q, hq, h⟩ := (hp.prime.dvd_finsetProd_iff _).mp hd
  obtain ⟨hq, hn⟩ := mem_sdiff.mp hq
  have := (Nat.prime_dvd_prime_iff_eq hp (Nat.mem_primesLE.mp hq).2).mp h
  subst q
  exact lt_of_not_ge fun h => hn (Nat.mem_primesLE.mpr ⟨h, hp⟩)

private lemma localRate_prime {r H Z p : ℕ} (hr : r.Prime) (hp : p.Prime)
    (hne : p ≠ r) (hz : p ≤ Z) :
    localRate r H Z p = (if p ≤ H then 1 else 2) / (p : ℝ) := by
  let : Fact p.Prime := ⟨hp⟩
  have hu : (r : ZMod p) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff, Nat.prime_dvd_prime_iff_eq hp hr]
    exact hne
  have h₁ (t : ZMod p) : (r : ZMod p) * (t + 1) - 1 = 0 ↔ t = (r : ZMod p)⁻¹ - 1 := by
    rw [sub_eq_zero, eq_sub_iff_add_eq]
    exact ⟨fun h => mul_left_cancel₀ hu (h.trans (mul_inv_cancel₀ hu).symm),
      fun h => by rw [h, mul_inv_cancel₀ hu]⟩
  rw [localRate_val]
  split_ifs with h
  · have ha : (primorial H : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr
      (hp.dvd_primorial_iff.mpr h)
    have hb : (largePart H Z : ZMod p) ≠ 0 := by
      rw [Ne, ZMod.natCast_eq_zero_iff, largePart_dvd hp hz]; exact not_lt.mpr h
    have he : quadRoots r H Z p = {(r : ZMod p)⁻¹ - 1} := by
      ext t
      simp only [quadRoots, mem_filter, mem_univ, true_and, mul_eq_zero, h₁, ha,
        zero_mul, zero_add, hb, or_false, mem_singleton]
    simp [he]
  · have ha : (primorial H : ZMod p) ≠ 0 := by
      rw [Ne, ZMod.natCast_eq_zero_iff, hp.dvd_primorial_iff]; exact h
    have hb : (largePart H Z : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr
      ((largePart_dvd hp hz).mpr (not_le.mp h))
    have he : quadRoots r H Z p = {(r : ZMod p)⁻¹ - 1, -1} := by
      ext t
      simp only [quadRoots, mem_filter, mem_univ, true_and, mul_eq_zero, h₁, hb,
        add_zero, ha, false_or, eq_neg_iff_add_eq_zero, mem_insert, mem_singleton]
    have ht : (r : ZMod p)⁻¹ - 1 ≠ -1 := by
      rw [Ne, sub_eq_iff_eq_add, neg_add_cancel]; exact inv_ne_zero hu
    simp [he, ht]

private def sievePrimes (r Z : ℕ) := Z.primesLE.erase r

private lemma prime_in_sieve {p r Z : ℕ} (hp : p.Prime)
    (hd : p ∣ ∏ l ∈ sievePrimes r Z, l) : p ≠ r ∧ p ≤ Z := by
  obtain ⟨q, hq, h⟩ := (hp.prime.dvd_finsetProd_iff _).mp hd
  obtain ⟨hne, hq⟩ := mem_erase.mp hq
  obtain ⟨hz, hq⟩ := Nat.mem_primesLE.mp hq
  exact (Nat.prime_dvd_prime_iff_eq hp hq).mp h ▸ ⟨hne, hz⟩

private lemma rate_range {r H Z p : ℕ} (hr : r.Prime) (hH : 2 ≤ H) (hp : p.Prime)
    (hd : p ∣ ∏ l ∈ sievePrimes r Z, l) :
    0 < localRate r H Z p ∧ localRate r H Z p < 1 := by
  obtain ⟨hne, hz⟩ := prime_in_sieve hp hd
  rw [localRate_prime hr hp hne hz]
  have hpos : (0 : ℝ) < p := by exact_mod_cast hp.pos
  rw [div_lt_one hpos]
  split_ifs with hh
  · exact ⟨by positivity, by exact_mod_cast hp.one_lt⟩
  · exact ⟨by positivity, by exact_mod_cast (show 2 < p by omega)⟩

private noncomputable def quadSieve (r H Z W : ℕ) (hr : r.Prime) (hH : 2 ≤ H) :
    BoundingSieve where
  support := (range W).image (quad r H Z)
  prodPrimes := ∏ p ∈ sievePrimes r Z, p
  prodPrimes_squarefree := Squarefree.squarefree_of_dvd
    (prod_dvd_prod_of_subset _ _ (fun p => p) (erase_subset r Z.primesLE)) (squarefree_primorial Z)
  weights _ := 1
  weights_nonneg _ := by norm_num
  totalMass := W
  nu := localRate r H Z
  nu_mult := localRate_mul r H Z
  nu_pos_of_prime _ hp hd := (rate_range hr hH hp hd).1
  nu_lt_one_of_prime _ hp hd := (rate_range hr hH hp hd).2

private lemma quad_inj {r : ℕ} (hr : r.Prime) (H Z : ℕ) : Function.Injective (quad r H Z) := by
  suffices StrictMono (quad r H Z) from this.injective
  intro i j hij
  have hi : 0 < r * (i + 1) := Nat.mul_pos hr.pos (Nat.succ_pos _)
  have hij' : r * (i + 1) < r * (j + 1) := Nat.mul_lt_mul_of_pos_left (by omega) hr.pos
  have hpos := primorial_pos H
  unfold quad
  exact lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right (by omega : r * (i + 1) - 1 < r * (j + 1) - 1)
    (show 0 < primorial H * (i + 1) + largePart H Z by positivity))
    (Nat.mul_le_mul_left _ (Nat.add_le_add_right (Nat.mul_le_mul_left _ (by omega)) _))

private lemma quad_error {r H Z W : ℕ} (hr : r.Prime) (hH : 2 ≤ H) {d : ℕ}
    (hd : d ∣ (quadSieve r H Z W hr hH).prodPrimes) :
    |(quadSieve r H Z W hr hH).rem d| ≤ (d : ℝ) := by
  have hd0 := Nat.pos_of_dvd_of_pos hd
    (Nat.pos_of_ne_zero (BoundingSieve.prodPrimes_ne_zero (s := quadSieve r H Z W hr hH)))
  let : NeZero d := ⟨hd0.ne'⟩
  let A := quadRoots r H Z d
  let S := (range W).filter fun n => d ∣ quad r H Z n
  have hmem (n : ℕ) : (n : ZMod d) ∈ A ↔ d ∣ quad r H Z n := by
    have hp : 1 ≤ r * (n + 1) := Nat.mul_pos hr.pos (Nat.succ_pos _)
    rw [← ZMod.natCast_eq_zero_iff]
    simp only [A, quadRoots, mem_filter, mem_univ, true_and, quad, Nat.cast_mul, Nat.cast_sub hp,
      Nat.cast_add, Nat.cast_one]
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd0
  have hcnt (z : ZMod d) (hz : z ∈ A) :
      |((S.filter fun n : ℕ => (n : ZMod d) = z).card : ℝ) - (W : ℝ) / d| ≤ 1 := by
    have he : (S.filter fun n : ℕ => (n : ZMod d) = z) =
        (range W).filter (fun n => n ≡ z.val [MOD d]) := by
      ext n
      simp only [S, mem_filter, ← hmem, ← ZMod.natCast_eq_natCast_iff, ZMod.natCast_zmod_val]
      exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, h.2.symm ▸ hz⟩, h.2⟩⟩
    have hlow : ((W / d : ℕ) : ℝ) ≤ (W : ℝ) / d := Nat.cast_div_le
    have hhigh : (W : ℝ) / d < ((W / d : ℕ) : ℝ) + 1 := by
      rw [div_lt_iff₀ hd']
      exact_mod_cast (Nat.div_lt_iff_lt_mul hd0).mp (Nat.lt_succ_self (W / d))
    rw [he, ← Nat.count_eq_card_filter_range, Nat.count_modEq_card W hd0]
    split_ifs <;> push_cast <;> rw [abs_le] <;> constructor <;> linarith
  have hmass : (quadSieve r H Z W hr hH).multSum d = (S.card : ℝ) := by
    simp only [BoundingSieve.multSum, quadSieve, sum_image (quad_inj hr H Z).injOn, S, sum_boole]
  have ht : S.card = ∑ z ∈ A, (S.filter fun n : ℕ => (n : ZMod d) = z).card :=
    card_eq_sum_card_fiberwise (f := fun n : ℕ => (n : ZMod d))
      (fun n hn => (hmem n).mpr (mem_filter.mp hn).2)
  rw [BoundingSieve.rem, hmass, ht, Nat.cast_sum]
  change |(_ : ℝ) - localRate r H Z d * W| ≤ _
  rw [localRate_val, div_mul_eq_mul_div, mul_div_assoc]
  change |(_ : ℝ) - (A.card : ℝ) * (W / (d : ℝ))| ≤ _
  rw [← nsmul_eq_mul, ← sum_const, ← sum_sub_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  refine (sum_le_sum hcnt).trans ?_
  simpa using (Nat.cast_le (α := ℝ)).mpr ((card_le_univ A).trans_eq (ZMod.card d))

private lemma quad_upper {r H Z W : ℕ} (hr : r.Prime) (hH : 2 ≤ H) (hz : 1 < Z) :
    let s := quadSieve r H Z W hr hH
    s.siftedSum ≤ (W : ℝ) / levelSum s (Z ^ 32) + (Z : ℝ) ^ 384 := by
  let s := quadSieve r H Z W hr hH
  have hν (d : ℕ) (hd : d ∣ s.prodPrimes) : 1 ≤ (d : ℝ) * s.nu d := by
    have hsf := Squarefree.squarefree_of_dvd hd s.prodPrimes_squarefree
    rw [← BoundingSieve.prod_primeFactors_nu hd]
    conv_rhs => lhs; rw [← Nat.prod_primeFactors_of_squarefree hsf, Nat.cast_prod]
    rw [← prod_mul_distrib]
    apply one_le_prod₀
    intro p hp
    have hpd := (Nat.dvd_of_mem_primeFactors hp).trans hd
    have hpr := Nat.prime_of_mem_primeFactors hp
    obtain ⟨hn, hle⟩ := prime_in_sieve hpr hpd
    change 1 ≤ (p : ℝ) * localRate r H Z p
    rw [localRate_prime hr hpr hn hle, mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hpr.ne_zero)]
    split_ifs <;> norm_num
  have hl := Nat.one_le_pow 32 Z (by omega)
  have he := levelWeights_errSum_le s _ hl hν (fun _ hd => quad_error hr hH hd)
  rw [Nat.cast_pow, ← pow_mul] at he
  exact (siftedSum_le_totalMass_div_levelSum_add_errSum s _ hl).trans (add_le_add le_rfl he)

private lemma sieve_moment (S : Finset ℕ) (g v : ℕ → ℝ)
    (hg : ∀ p ∈ S, g p = v p * (1 + g p)) :
    (∑ T ∈ S.powerset, (∏ p ∈ T, g p) * (∑ p ∈ T, log p)) =
      (∏ p ∈ S, (1 + g p)) * ∑ p ∈ S, v p * log p := by
  have hex (T : Finset ℕ) (ht : T ∈ S.powerset) :
      (∏ p ∈ T, g p) * (∑ p ∈ T, log p) =
        ∑ p ∈ S, if p ∈ T then (∏ q ∈ T, g q) * log p else 0 := by
    rw [← sum_filter, filter_mem_eq_inter, inter_eq_right.mpr (mem_powerset.mp ht), mul_sum]
  rw [sum_congr rfl hex, sum_comm, mul_sum]
  refine sum_congr rfl fun p hp => ?_
  conv_lhs => rw [← insert_erase hp, sum_powerset_insert (notMem_erase p S)]
  have he (T : Finset ℕ) (ht : T ∈ (S.erase p).powerset) : p ∉ T :=
    fun h => notMem_erase p S (mem_powerset.mp ht h)
  rw [sum_eq_zero fun T ht => ite_eq_right (he T ht), zero_add,
    prod_eq_mul_prod_sdiff_singleton_of_mem hp]
  simp only [sdiff_singleton_eq_erase, mem_insert_self, ite_true]
  rw [prod_one_add, mul_sum, sum_mul]
  refine sum_congr rfl fun T ht => ?_
  rw [prod_insert (he T ht)]
  conv_lhs => lhs; lhs; rw [hg p hp]
  ring

private lemma sieve_level {Z : ℕ} (hz : 1 < Z) (s : BoundingSieve) (S : Finset ℕ)
    (hs : S ⊆ Z.primesLE) (hP : s.prodPrimes = ∏ p ∈ S, p)
    (hν : ∀ p ∈ S, s.nu p ≤ 2 / (p : ℝ)) :
    (∏ p ∈ S, (1 - s.nu p)⁻¹) ≤ 2 * levelSum s (Z ^ 32) := by
  let g (p : ℕ) := s.nu p * (1 - s.nu p)⁻¹
  have hp (p : ℕ) (h : p ∈ S) : p.Prime := Nat.prime_of_mem_primesLE (hs h)
  have hpd (p : ℕ) (h : p ∈ S) : p ∣ s.prodPrimes := hP.symm ▸ dvd_prod_of_mem _ h
  have hpos (p : ℕ) (h : p ∈ S) := s.nu_pos_of_prime p (hp p h) (hpd p h)
  have hlt (p : ℕ) (h : p ∈ S) := sub_pos.mpr (s.nu_lt_one_of_prime p (hp p h) (hpd p h))
  have hgn (p : ℕ) (h : p ∈ S) : 0 ≤ g p := (mul_pos (hpos p h) (inv_pos.mpr (hlt p h))).le
  have hge (p : ℕ) (h : p ∈ S) : (1 - s.nu p)⁻¹ = 1 + g p := by
    have := hlt p h
    unfold g
    field_simp
    ring
  rw [prod_congr rfl hge]
  let w (T : Finset ℕ) := ∏ p ∈ T, g p
  let D := S.powerset.filter fun T => (∏ p ∈ T, p) ≤ Z ^ 32
  have hlev : levelSum s (Z ^ 32) = ∑ T ∈ D, w T := by
    have hdiv (n) (hn : n ∈ levelSet s (Z ^ 32)) := (Nat.mem_divisors.mp (mem_filter.mp hn).1).1
    have hprod (n) (hn : n ∈ levelSet s (Z ^ 32)) :=
      Nat.prod_primeFactors_of_squarefree
        (Squarefree.squarefree_of_dvd (hdiv n hn) s.prodPrimes_squarefree)
    refine sum_bij' (fun n _ => n.primeFactors) (fun T _ => ∏ p ∈ T, p) ?_ ?_ hprod ?_ ?_
    · intro n hn
      have hx := Nat.primeFactors_mono (hdiv n hn) s.prodPrimes_ne_zero
      rw [hP, Nat.primeFactors_prod hp] at hx
      exact mem_filter.mpr ⟨mem_powerset.mpr hx, (hprod n hn).symm ▸ (mem_filter.mp hn).2⟩
    · intro T ht
      obtain ⟨ha, hb⟩ := mem_filter.mp ht
      exact mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hP.symm ▸ prod_dvd_prod_of_subset _ _
        (fun p => p) (mem_powerset.mp ha), s.prodPrimes_ne_zero⟩, hb⟩
    · intro T ht
      exact Nat.primeFactors_prod fun p h => hp p ((mem_powerset.mp (mem_filter.mp ht).1) h)
    · intro n hn
      rw [BoundingSieve.selbergTerms_apply, ← BoundingSieve.prod_primeFactors_nu (hdiv n hn),
        ← prod_mul_distrib]
  have hm := sieve_moment S g s.nu (fun p h => by rw [← hge p h])
  have hav : (∑ p ∈ S, s.nu p * log p) ≤ 16 * log Z := by
    calc
      _ ≤ ∑ p ∈ S, 2 * (log p / p) := by
        refine sum_le_sum fun p h => ?_
        rw [mul_div_assoc', ← div_mul_eq_mul_div]
        exact mul_le_mul_of_nonneg_right (hν p h) (log_natCast_nonneg p)
      _ ≤ 2 * (8 * log Z) := by
        rw [← mul_sum]
        refine mul_le_mul_of_nonneg_left ((sum_le_sum_of_subset_of_nonneg hs
          (fun p _ _ => div_nonneg (log_natCast_nonneg _) (Nat.cast_nonneg _))).trans
          (Nat.sum_primesLE_log_div_le Z)) (by norm_num)
      _ = _ := by ring
  have hz0 := log_pos (show (1 : ℝ) < Z by exact_mod_cast hz)
  have hbad : 32 * log Z * ((∑ T ∈ S.powerset, w T) - (∑ T ∈ D, w T)) ≤
      ∑ T ∈ S.powerset, w T * (∑ p ∈ T, log p) := by
    unfold D
    rw [sum_filter, ← sum_sub_distrib, mul_sum]
    refine sum_le_sum fun T ht => ?_
    have hsub := mem_powerset.mp ht
    have hwt : 0 ≤ w T := prod_nonneg fun p h => hgn p (hsub h)
    split_ifs with h
    · rw [sub_self, mul_zero]
      exact mul_nonneg hwt (sum_nonneg fun p _ => log_natCast_nonneg p)
    · rw [sub_zero, mul_comm]
      apply mul_le_mul_of_nonneg_left _ hwt
      have hl := log_le_log (by positivity : (0 : ℝ) < ((Z ^ 32 : ℕ) : ℝ))
        (Nat.cast_le.mpr (le_of_not_ge h))
      rw [Nat.cast_pow, log_pow, Nat.cast_prod, log_prod (fun p h => Nat.cast_ne_zero.mpr
        (hp p (hsub h)).ne_zero)] at hl
      norm_num at hl
      exact hl
  have hnn := prod_nonneg (s := S) (fun p h => add_nonneg zero_le_one (hgn p h))
  change 32 * log Z * ((∑ T ∈ S.powerset, ∏ p ∈ T, g p) - _) ≤
    ∑ T ∈ S.powerset, (∏ p ∈ T, g p) * _ at hbad
  rw [hm, ← prod_one_add] at hbad
  rw [hlev]
  apply le_of_mul_le_mul_left _ hz0
  linarith only [hbad, mul_le_mul_of_nonneg_left hav hnn]

private noncomputable def em (p : ℕ) : ℝ := (p : ℝ) / (p - 1 : ℝ)

private lemma em_bounds {p : ℕ} (hp : p.Prime) : 1 ≤ em p ∧ em p ≤ 2 := by
  have hp' : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  unfold em
  rw [le_div_iff₀ (by linarith : 0 < (p : ℝ) - 1), div_le_iff₀ (by linarith)]
  constructor <;> linarith

private lemma em_id {p : ℕ} (hp : p.Prime) : (1 - (p : ℝ)⁻¹)⁻¹ = em p := by
  have hp0 := (show (1 : ℝ) < p by exact_mod_cast hp.one_lt)
  have : 0 < (p : ℝ) := by linarith
  unfold em
  rw [← one_div, ← div_self (by linarith : (p : ℝ) ≠ 0)]
  field_simp

private lemma log_lower (Z : ℕ) : log Z ≤ ∏ p ∈ Z.primesLE, em p := by
  by_cases hz : Z = 0
  · simp [hz]
  let f : ℕ →* ℝ := { toFun := fun n => (n : ℝ)⁻¹, map_one' := by simp,
                      map_mul' := by intros; simp [mul_comm] }
  have hnorm : ∀ {p : ℕ}, p.Prime → ‖f p‖ < 1 := by
    intro p hp
    change ‖(p : ℝ)⁻¹‖ < 1
    rw [Real.norm_of_nonneg (by positivity)]
    exact inv_lt_one_of_one_lt₀ (by exact_mod_cast hp.one_lt)
  have hsum := (EulerProduct.summable_and_hasSum_smoothNumbers_prod_primesBelow_geometric
    hnorm (Z + 1)).2
  have hinc : ∀ n ∈ Icc 1 Z, n ∈ Nat.smoothNumbers (Z + 1) := fun n hn =>
    Nat.mem_smoothNumbers_of_lt (mem_Icc.mp hn).1 (Nat.lt_succ_of_le (mem_Icc.mp hn).2)
  have h := sum_le_hasSum ((Icc 1 Z).subtype (Membership.mem (Nat.smoothNumbers (Z + 1))))
    (fun i _ => show 0 ≤ f i.val from inv_nonneg.mpr (Nat.cast_nonneg _)) hsum
  rw [sum_subtype_of_mem f hinc] at h
  have he : ∏ p ∈ Z.primesLE, em p = ∏ p ∈ (Z + 1).primesBelow, (1 - f p)⁻¹ := by
    exact prod_congr (by rfl) fun p hp => (em_id (Nat.prime_of_mem_primesLE hp)).symm
  rw [he]
  apply le_trans _ h
  have h₁ := log_add_one_le_harmonic Z
  rw [harmonic_eq_sum_Icc] at h₁
  push_cast at h₁
  exact (log_le_log (by positivity : (0 : ℝ) < Z) (le_add_of_nonneg_right zero_le_one)).trans h₁

private lemma deleted_lower (r Z : ℕ) (hr : r.Prime) :
    log Z ≤ 2 * ∏ p ∈ sievePrimes r Z, em p := by
  refine (log_lower Z).trans ?_
  have h0 : 0 ≤ ∏ p ∈ sievePrimes r Z, em p := prod_nonneg fun p hp =>
    zero_le_one.trans (em_bounds (Nat.prime_of_mem_primesLE (mem_erase.mp hp).2)).1
  by_cases h : r ∈ Z.primesLE
  · calc
      _ = em r * ∏ p ∈ sievePrimes r Z, em p := (mul_prod_erase _ em h).symm
      _ ≤ _ := mul_le_mul_of_nonneg_right (em_bounds hr).2 h0
  · simp only [sievePrimes, erase_eq_of_notMem h] at h0 ⊢
    linarith

private lemma denominator {r H Z W : ℕ} {C : ℝ} (hr : r.Prime) (hH : 2 ≤ H) (hz : 1 < Z)
    (hc : (∏ p ∈ H.primesLE, em p) ≤ C * log H) :
    log Z ^ 2 ≤ 8 * (C * log H) * levelSum (quadSieve r H Z W hr hH) (Z ^ 32) := by
  let s := quadSieve r H Z W hr hH
  let S := sievePrimes r Z
  have hpp (p : ℕ) (hp : p ∈ S) := Nat.prime_of_mem_primesLE (mem_erase.mp hp).2
  have hrate (p : ℕ) (hp : p ∈ S) : s.nu p = (if p ≤ H then 1 else 2) / (p : ℝ) :=
    localRate_prime hr (hpp _ hp) (mem_erase.mp hp).1
      (Nat.mem_primesLE.mp (mem_erase.mp hp).2).1
  have hle := sieve_level hz s S (erase_subset _ _) rfl (fun p hp => by
    rw [hrate p hp]; apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _); split <;> norm_num)
  let c (p : ℕ) := if p ≤ H then em p else 1
  have hcost : (∏ p ∈ S, c p) ≤ C * log H := by
    unfold c
    rw [← prod_filter]
    refine le_trans (prod_le_prod_of_subset_of_one_le₀ ?_ ?_ ?_) hc
    · intro p hp
      exact Nat.mem_primesLE.mpr ⟨(mem_filter.mp hp).2, hpp p (mem_filter.mp hp).1⟩
    · exact fun p hp => zero_le_one.trans (em_bounds (hpp p (mem_filter.mp hp).1)).1
    · exact fun p hp _ => (em_bounds (Nat.prime_of_mem_primesLE hp)).1
  have hn (p : ℕ) (hp : p ∈ S) := sub_pos.mpr (s.nu_lt_one_of_prime p (hpp p hp)
    (show p ∣ ∏ l ∈ S, l from dvd_prod_of_mem _ hp))
  have hcomp : (∏ p ∈ S, em p) ^ 2 ≤
      (∏ p ∈ S, c p) * ∏ p ∈ S, (1 - s.nu p)⁻¹ := by
    rw [← prod_pow, ← prod_mul_distrib]
    refine prod_le_prod₀ (fun _ _ => sq_nonneg _) fun p hp => ?_
    have ha := hn p hp
    rw [hrate p hp] at ha ⊢
    unfold c
    split_ifs with h
    · rw [one_div, em_id (hpp p hp), sq]
    · rw [one_mul, ← em_id (hpp p hp), inv_pow]
      rw [ite_eq_right h] at ha
      apply inv_anti₀ ha
      rw [div_eq_mul_inv]
      nlinarith [sq_nonneg (p : ℝ)⁻¹]
  have hnn : 0 ≤ ∏ p ∈ S, (1 - s.nu p)⁻¹ := prod_nonneg fun p hp => (inv_pos.mpr (hn p hp)).le
  have hcn : 0 ≤ C * log H := le_trans (prod_nonneg fun p hp =>
    zero_le_one.trans (em_bounds (Nat.prime_of_mem_primesLE hp)).1) hc
  have hx := mul_le_mul hcost hle hnn hcn
  have hh := pow_le_pow_left₀ (log_natCast_nonneg Z) (deleted_lower r Z hr) 2
  rw [mul_pow] at hh
  exact hh.trans ((mul_le_mul_of_nonneg_left (hcomp.trans hx) (sq_nonneg 2)).trans
    (le_of_eq (by change (2 : ℝ)^2 * (C * log H * (2 * levelSum s (Z ^ 32))) =
      8 * (C * log H) * levelSum s (Z ^ 32); ring)))

private def aps (r W Z : ℕ) :=
  (range W).filter fun t => (r * (t + 1) - 1).Prime ∧ Z < r * (t + 1) - 1

private lemma nonsmooth_sifted {r H Y Z W t : ℕ} (hr : r.Prime) (hrY : r ≤ Y)
    (hz : Z ≤ Y) (hw : W ≤ Y * H) (ht : t ∈ aps r W Z)
    (hbad : ¬smoothShift Y (r * (t + 1) - 1)) :
    (∏ p ∈ sievePrimes r Z, p).Coprime (quad r H Z t) := by
  obtain ⟨htw, hq, hqz⟩ := mem_filter.mp ht
  have hrt : 1 ≤ r * (t + 1) := Nat.mul_pos hr.pos (Nat.succ_pos _)
  unfold smoothShift at hbad
  rw [Nat.sub_add_cancel hrt] at hbad
  push Not at hbad
  obtain ⟨p, hp, hyp⟩ := hbad
  have hpp := Nat.prime_of_mem_primeFactors hp
  have hpt : p ∣ t + 1 := (hpp.dvd_mul.mp (Nat.dvd_of_mem_primeFactors hp)).resolve_left
    (fun h => hyp.not_ge (((Nat.prime_dvd_prime_iff_eq hpp hr).mp h).le.trans hrY))
  refine Nat.coprime_prod_left_iff.mpr fun l hl => ?_
  obtain ⟨hlr, hl⟩ := mem_erase.mp hl
  obtain ⟨hlz, hlp⟩ := Nat.mem_primesLE.mp hl
  rw [hlp.coprime_iff_not_dvd, quad, hlp.dvd_mul]
  refine not_or.mpr
    ⟨fun hd => (hlz.trans_lt hqz).ne ((Nat.prime_dvd_prime_iff_eq hlp hq).mp hd), ?_⟩
  intro hd
  by_cases h : l ≤ H
  · have h₀ : l ∣ primorial H * (t + 1) := dvd_mul_of_dvd_left (hlp.dvd_primorial_iff.mpr h) _
    exact (not_lt.mpr h) ((largePart_dvd hlp hlz).mp ((Nat.dvd_add_right h₀).mp hd))
  have h₀ := (largePart_dvd (H := H) hlp hlz).mpr (not_le.mp h)
  have hlt := (hlp.dvd_mul.mp ((Nat.dvd_add_left h₀).mp hd)).resolve_left
    (mt hlp.dvd_primorial_iff.mp h)
  have hco := (Nat.coprime_primes hpp hlp).mpr ((hlz.trans hz).trans_lt hyp).ne'
  have hh := Nat.le_of_dvd (Nat.succ_pos t) (hco.mul_dvd_of_dvd_of_dvd hpt hlt)
  have hf := Nat.mul_lt_mul_of_pos_left (not_le.mp h) hpp.pos
  exact (not_le.mpr hf) (hh.trans (((show t + 1 ≤ W from mem_range.mp htw).trans hw).trans
    (Nat.mul_le_mul_right H hyp.le)))

private lemma shifted_upper {r H Y Z W N : ℕ} {C : ℝ} (hr : r.Prime) (hrY : r ≤ Y)
    (hH : 2 ≤ H) (hz : 1 < Z) (hzy : Z ≤ Y) (hw : W ≤ Y * H) (hn : N ≤ Z)
    (hc : (∏ p ∈ H.primesLE, em p) ≤ C * log H) :
    ((aps r W Z).card : ℝ) ≤ ((hits (pool N (r * W) Y) r).card : ℝ) +
      (W * (8 * (C * log H)) / (log Z)^2 + (Z : ℝ)^384) := by
  let s := quadSieve r H Z W hr hH
  let q (t : ℕ) := r * (t + 1) - 1
  let A := aps r W Z
  let B := A.filter fun t => smoothShift Y (q t)
  let D := A.filter fun t => ¬smoothShift Y (q t)
  have hgood : B.card ≤ (hits (pool N (r * W) Y) r).card := by
    apply card_le_card_of_injOn q
    · intro t ht
      obtain ⟨ht, hs⟩ := mem_filter.mp ht
      obtain ⟨ht, hp, hl⟩ := mem_filter.mp ht
      have hpos := Nat.mul_pos hr.pos (Nat.succ_pos t)
      have htw := Nat.mul_le_mul_left r (show t + 1 ≤ W from mem_range.mp ht)
      have hqe : q t + 1 = r * (t + 1) := Nat.sub_add_cancel hpos
      refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Ioo.mpr ⟨hn.trans_lt hl, ?_⟩, hp, hs⟩, ?_⟩
      · omega
      · rw [hqe]; exact dvd_mul_right _ _
    · intro i _ j _ h
      have hi := Nat.mul_pos hr.pos (Nat.succ_pos i)
      have hj := Nat.mul_pos hr.pos (Nat.succ_pos j)
      unfold q at h
      have hm := congrArg (· + 1) h
      rw [Nat.sub_add_cancel hi, Nat.sub_add_cancel hj] at hm
      exact Nat.succ.inj (Nat.eq_of_mul_eq_mul_left hr.pos hm)
  have hbad : (D.card : ℝ) ≤ s.siftedSum := by
    have hin : D ⊆ (range W).filter (fun t => s.prodPrimes.Coprime (quad r H Z t)) := by
      intro t ht
      obtain ⟨ht, hns⟩ := mem_filter.mp ht
      exact mem_filter.mpr ⟨(mem_filter.mp ht).1, nonsmooth_sifted hr hrY hzy hw ht hns⟩
    unfold BoundingSieve.siftedSum
    rw [show s.support = (range W).image (quad r H Z) from rfl,
      sum_image (quad_inj hr H Z).injOn]
    change (D.card : ℝ) ≤ ∑ i ∈ range W, if s.prodPrimes.Coprime (quad r H Z i) then (1 : ℝ) else 0
    rw [sum_boole]
    exact Nat.cast_le.mpr (card_le_card hin)
  have hg : 0 < levelSum s (Z^32) := zero_lt_one.trans_le
    (levelSum_ge_one s _ (Nat.one_le_pow _ _ hz.le))
  have hd : (W : ℝ) / levelSum s (Z^32) ≤ W * (8 * (C * log H)) / (log Z)^2 := by
    rw [div_le_div_iff₀ hg (sq_pos_of_pos (log_pos (by exact_mod_cast hz))), mul_assoc]
    exact mul_le_mul_of_nonneg_left (denominator hr hH hz hc) (Nat.cast_nonneg _)
  have he : (A.card : ℝ) = (B.card : ℝ) + D.card := by
    exact_mod_cast (card_filter_add_card_filter_not (s := A) (fun t => smoothShift Y (q t))).symm
  rw [show aps r W Z = A from rfl, he]
  exact add_le_add (Nat.cast_le.mpr hgood)
    (hbad.trans ((quad_upper hr hH hz).trans (add_le_add hd le_rfl)))

end Sift

open Real

private def classPrimes (r X : ℕ) :=
  (range (X + 1)).filter fun p => p.Prime ∧ Nat.ModEq r p (r - 1)

private noncomputable def freq (r X : ℕ) :=
  ((classPrimes r X).card : ℝ) * log X / (X : ℝ)

private noncomputable def avg (X : ℕ) :=
  (X.primeCounting : ℝ) * log X / (X : ℝ)

private def scarce (r X : ℕ) : Prop := freq r X < (3 / 4 : ℝ) / r

private def exceptional (D : ℕ) (δ : ℝ) (H : ℕ) : Set ℕ :=
  {r | r.Prime ∧ (r : ℝ) ≤ (H : ℝ)^δ ∧ ∃ X, H ≤ X ∧ X ≤ H ^ D ∧ scarce r X}

private lemma fixed_frequency (r : ℕ) (hr : r.Prime) :
    Tendsto (freq r) atTop (𝓝 (1 / (r.totient : ℝ))) :=
  PrimeNumberTheoremAPWanted.prime_number_theorem_arithmetic_progression _ _ hr.two_le
    ((Nat.coprime_self_sub_left hr.one_le).mpr (Nat.coprime_one_left _))

private lemma fixed_not_scarce (r : ℕ) (hr : r.Prime) : ∀ᶠ X : ℕ in atTop, ¬scarce r X := by
  have hpos : (0 : ℝ) < r := by exact_mod_cast hr.pos
  have h : (3 / 4 : ℝ) / r < 1 / (r.totient : ℝ) := by
    apply lt_of_lt_of_le (b := 1 / (r : ℝ))
    · exact div_lt_div_of_pos_right (by norm_num) hpos
    · exact one_div_le_one_div_of_le (by exact_mod_cast Nat.totient_pos.mpr hr.pos)
        (by exact_mod_cast Nat.totient_le r)
  filter_upwards [(fixed_frequency r hr).eventually (lt_mem_nhds h)] with X hx
  exact not_lt.mpr (le_of_lt hx)

private lemma avg_lower : ∀ᶠ X : ℕ in atTop, 7 / 8 ≤ avg X := by
  have h : (7 / 8 : ℝ) < 1 / ((2 : ℕ).totient : ℝ) := by
    rw [Nat.totient_prime Nat.prime_two]; norm_num
  filter_upwards [(fixed_frequency 2 Nat.prime_two).eventually (lt_mem_nhds h)] with X hx
  have hsub : classPrimes 2 X ⊆ X.primesLE := by
    intro p hp
    obtain ⟨hp, hpr, _⟩ := mem_filter.mp hp
    exact Nat.mem_primesLE.mpr ⟨Nat.le_of_lt_succ (mem_range.mp hp), hpr⟩
  have hcard := card_le_card hsub
  rw [Nat.primesLE_card_eq_primeCounting] at hcard
  exact (le_of_lt hx).trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr hcard) (log_natCast_nonneg X)) (Nat.cast_nonneg _))

private lemma not_scarce_of_bounds {P c L X ρ r : ℝ} (hL : 0 < L) (hX : 0 < X) (hρ : 0 < ρ)
    (hρr : ρ ≤ r) (havg : 7 / 8 ≤ P * L / X) (hlX : L ≤ X / 16)
    (hc : (P - 1 / 16 * X / L - 1) / ρ ≤ c) : (3 / 4) / r ≤ c * L / X := by
  have hLX : 0 < L / X := div_pos hL hX
  have hl16 : L / X ≤ 1 / 16 := by rw [div_le_iff₀ hX]; linarith
  have e : (P - 1 / 16 * X / L - 1) / ρ * (L / X) = (P * L / X - 1 / 16 - L / X) / ρ := by
    field_simp
  calc (3 / 4 : ℝ) / r ≤ (3 / 4) / ρ := div_le_div_of_nonneg_left (by norm_num) hρ hρr
    _ ≤ (P * L / X - 1 / 16 - L / X) / ρ := div_le_div_of_nonneg_right (by linarith) hρ.le
    _ = (P - 1 / 16 * X / L - 1) / ρ * (L / X) := e.symm
    _ ≤ c * (L / X) := mul_le_mul_of_nonneg_right hc hLX.le
    _ = c * L / X := by ring

private theorem unique_small_exception (D : ℕ) (hD : 1 ≤ D) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ H : ℕ in atTop, (exceptional (2 * D) δ H).Subsingleton := by
  obtain ⟨B, hB, hc⟩ := classCount_lower (1 / 16) (by norm_num)
  have hB0 : 0 < B := by linarith
  have hlog : ∀ᶠ X : ℕ in atTop, log X ≤ (X : ℝ) / 16 := by
    have ht := (isLittleO_log_rpow_atTop (show (0 : ℝ) < 1 by norm_num)).def
      (show (0 : ℝ) < 1 / 16 by norm_num)
    filter_upwards [eventually_gt_atTop 1, tendsto_natCast_atTop_atTop.eventually ht] with n hn h
    have hn' : (1 : ℝ) < n := by exact_mod_cast hn
    rw [Real.norm_of_nonneg (log_pos hn').le, rpow_one,
      Real.norm_of_nonneg (Nat.cast_nonneg _)] at h
    linarith
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hlog.and avg_lower)
  have hT : Tendsto (fun H : ℕ => (H : ℝ) ^ (1 / B)) atTop atTop :=
    (tendsto_rpow_atTop (by positivity)).comp tendsto_natCast_atTop_atTop
  refine ⟨1 / B, by positivity, ?_⟩
  filter_upwards [hT.eventually (hc (2 * D * B)), eventually_ge_atTop (max N 2)] with H hH hHN
  obtain ⟨r₁, hr₁⟩ := hH
  refine (Set.subsingleton_singleton (a := r₁)).anti ?_
  rintro r ⟨hr, hrT, X, hHX, hXH, hs⟩
  by_contra hne
  have hX2 : 2 ≤ X := (le_max_right N 2).trans (hHN.trans hHX)
  obtain ⟨hlX, havg⟩ := hN X ((le_max_left N 2).trans (hHN.trans hHX))
  have h1 : ((H : ℝ) ^ (1 / B)) ^ B ≤ (X : ℝ) := by
    rw [← Real.rpow_mul (Nat.cast_nonneg _), one_div_mul_cancel hB0.ne', Real.rpow_one]
    exact_mod_cast hHX
  have h2 : (X : ℝ) ≤ ((H : ℝ) ^ (1 / B)) ^ (2 * (D : ℝ) * B) := by
    rw [← Real.rpow_mul (Nat.cast_nonneg _),
      show 1 / B * (2 * (D : ℝ) * B) = ((2 * D : ℕ) : ℝ) by push_cast; field_simp,
      Real.rpow_natCast]
    exact_mod_cast hXH
  have hcount := hr₁ r hr hrT (fun h => hne (Set.mem_singleton_iff.mpr h)) X h1 h2
  have hrr : (2 : ℝ) ≤ r := by exact_mod_cast hr.two_le
  have hX0 : (0 : ℝ) < X := by exact_mod_cast (show 0 < X by omega)
  have hL : 0 < log (X : ℝ) := log_pos (by exact_mod_cast (show 1 < X by omega))
  unfold avg at havg
  exact absurd hs (not_lt.mpr (not_scarce_of_bounds hL hX0 (by linarith) (by linarith) havg hlX
    hcount))

private lemma small_good_scales (D : ℕ) (hD : 1 ≤ D) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ᶠ H : ℕ in atTop, exceptional D δ H = ∅ := by
  obtain ⟨δ, hδ, hu⟩ := unique_small_exception D hD
  refine ⟨δ / 2, by positivity, ?_⟩
  by_contra hf
  have hne := not_frequently.mp hf
  obtain ⟨H₀, h₀⟩ := eventually_atTop.mp (hu.and (hne.and (eventually_ge_atTop 2)))
  obtain ⟨p, hp⟩ := Set.nonempty_iff_ne_empty.mpr (h₀ H₀ le_rfl).2.1
  have halways : ∀ H ≥ H₀, p ∈ exceptional D (δ / 2) H := by
    intro H hH
    induction H, hH using Nat.le_induction with
    | base => exact hp
    | succ H hH ih =>
      obtain ⟨uniq, _, h2⟩ := h₀ H hH
      obtain ⟨q, hq⟩ := Set.nonempty_iff_ne_empty.mpr (h₀ (H + 1) (by omega)).2.1
      have incl (n : ℕ) (hl : H ≤ n) (hh : n ≤ H ^ 2) :
          exceptional D (δ / 2) n ⊆ exceptional (2 * D) δ H := by
        rintro r ⟨hr, hnr, X, hx, hxn, hs⟩
        refine ⟨hr, hnr.trans ?_, X, hl.trans hx, hxn.trans ?_, hs⟩
        · have hm : (n : ℝ) ≤ (H : ℝ)^2 := by exact_mod_cast hh
          refine (rpow_le_rpow (Nat.cast_nonneg n) hm (by positivity : 0 ≤ δ / 2)).trans ?_
          rw [← rpow_natCast_mul (Nat.cast_nonneg H), Nat.cast_ofNat, show 2 * (δ / 2) = δ by ring]
        · rw [pow_mul]; exact Nat.pow_le_pow_left hh _
      have heq : p = q := uniq (incl H le_rfl (by nlinarith) ih)
        (incl (H+1) (by omega) (by nlinarith) hq)
      exact heq.symm ▸ hq
  obtain ⟨T, ht⟩ := eventually_atTop.mp (fixed_not_scarce p hp.1)
  obtain ⟨X, hx, _, hbad⟩ := (halways (max H₀ T) (le_max_left _ _)).2.2
  exact ht X ((le_max_right _ _).trans hx) hbad

private lemma classPrimes_bound {r W : ℕ} (hr : r.Prime) (Z : ℕ) :
    (classPrimes r (r * W)).card ≤ Z + (aps r W Z).card := by
  have hin : classPrimes r (r * W) ⊆ Icc 1 Z ∪ (aps r W Z).image (fun t => r * (t + 1) - 1) := by
    intro p hp
    obtain ⟨hx, hpr, he⟩ := mem_filter.mp hp
    by_cases hz : p ≤ Z
    · exact mem_union_left _ (mem_Icc.mpr ⟨hpr.pos, hz⟩)
    have hu := he.add_right 1
    rw [Nat.sub_add_cancel hr.one_le] at hu
    have hd : r ∣ p + 1 := Nat.modEq_zero_iff_dvd.mp
      (hu.trans (Nat.modEq_zero_iff_dvd.mpr (dvd_refl r)))
    obtain ⟨k, hk⟩ := hd
    obtain ⟨t, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show k ≠ 0 by
      intro h; rw [h, mul_zero] at hk; omega)
    have ht : t < W := by
      by_contra! h
      have hle := Nat.mul_le_mul_left r h
      rw [Nat.mul_succ] at hk
      have := hr.two_le
      have := mem_range.mp hx
      omega
    have heq : r * (t + 1) - 1 = p := by rw [← hk, Nat.add_sub_cancel]
    exact mem_union_right _ (mem_image.mpr ⟨t,
      mem_filter.mpr ⟨mem_range.mpr ht, heq.symm ▸ hpr, heq.symm ▸ not_le.mp hz⟩, heq⟩)
  have h := (card_le_card hin).trans (card_union_le _ _)
  rw [Nat.card_Icc, Nat.add_sub_cancel] at h
  exact h.trans (Nat.add_le_add_left card_image_le _)

private lemma plentiful_aps {r W B H Y Z : ℕ} (hr : r.Prime) (hB : 1 ≤ B) (hH : 2 ≤ H)
    (hZ : Z = H ^ B) (hY : Z ≤ Y) (hW : W = Y * H) (hX : r * W ≤ H ^ (1537 * B))
    (hl : (49152 * B : ℝ) * log H < (H : ℝ)) (hg : ¬scarce r (r * W)) :
    (W : ℝ) / (4096 * B * log H) ≤ ((aps r W Z).card : ℝ) := by
  have hb : (0 : ℝ) < B := by exact_mod_cast hB
  have hh : (1 : ℝ) < H := by exact_mod_cast (show 1 < H by omega)
  have hlog := log_pos hh
  have hr0 : (0 : ℝ) < r := by exact_mod_cast hr.pos
  have hz0 : 0 < Z := by rw [hZ]; exact Nat.pow_pos (by omega)
  have hy : (0 : ℝ) < Y := by exact_mod_cast hz0.trans_le hY
  have hw : (W : ℝ) = Y * (H : ℝ) := by rw [hW, Nat.cast_mul]
  have hx0 : (0 : ℝ) < (r * W : ℕ) := by rw [Nat.cast_mul, hw]; positivity
  have lx := log_le_log hx0 (Nat.cast_le.mpr hX)
  rw [Nat.cast_pow, log_pow, Nat.cast_mul 1537 B, Nat.cast_ofNat] at lx
  have hu := mul_le_mul (Nat.cast_le (α := ℝ) |>.mpr (classPrimes_bound (W := W) hr Z))
    lx (log_natCast_nonneg _) (Nat.cast_nonneg _)
  rw [Nat.cast_add, Nat.cast_mul r W] at hu
  unfold scarce freq at hg
  have hx := (le_div_iff₀ hx0).mp (le_of_not_gt hg)
  rw [Nat.cast_mul r W, ← mul_assoc, div_mul_cancel₀ _ hr0.ne'] at hx
  have hsmall := mul_lt_mul_of_pos_left hl hy
  have hzy := mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ) |>.mpr hY)
    (show 0 ≤ (1537 * B : ℝ) * log H by positivity)
  rw [div_le_iff₀ (by positivity)]
  have hpos : 0 ≤ (aps r W Z).card * (B : ℝ) * log H := by positivity
  linarith only [hw, hu, hx, hsmall, hzy, hpos, Nat.cast_nonneg (α := ℝ) W]

private lemma eventually_large {a : ℝ} (ha : 0 < a) (D : ℝ) (hD : 0 < D) :
    ∀ᶠ n : ℕ in atTop, D * log n < (n : ℝ) ^ a := by
  have ht := (isLittleO_log_rpow_atTop ha).def (show 0 < (2 * D)⁻¹ by positivity)
  filter_upwards [eventually_gt_atTop 1, tendsto_natCast_atTop_atTop.eventually ht] with n hn h
  have hn' : (1 : ℝ) < n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  rw [Real.norm_of_nonneg (log_pos hn').le, Real.norm_of_nonneg (by positivity)] at h
  have hl := mul_le_mul_of_nonneg_left h hD.le
  have he : D * ((2 * D)⁻¹ * (n : ℝ) ^ a) = (n : ℝ) ^ a / 2 := by field_simp
  linarith [rpow_pos_of_pos hn0 a]

private theorem progressions_at_scales (B : ℕ) (hB : 1 ≤ B) :
    ∃ a : ℝ, 0 < a ∧ ∃ᶠ H : ℕ in atTop,
      let Z := H ^ B
      let Y := Z ^ 768
      let W := Y * H
      ∃ E : Finset ℕ, (∀ e ∈ E, e.Prime ∧ e ≤ Y) ∧ mass E ≤ (Y : ℝ) ^ (-a - a) ∧
        ∀ r : ℕ, r.Prime → r ≤ Y → r ∉ E →
          (W : ℝ) / (4096 * B * log H) ≤ ((aps r W Z).card : ℝ) := by
  let d := 768 * B
  let D := 1537 * B
  obtain ⟨δ, hδ, hs⟩ := small_good_scales D (by unfold D; omega)
  obtain ⟨a, ha, hmean⟩ := scarce_mass_bound d (by unfold d; omega) δ hδ
  obtain ⟨T, hT⟩ := eventually_atTop.mp avg_lower
  have hgrowth : ∀ᶠ n : ℕ in atTop, (49152 * B : ℝ) * log n < (n : ℝ) := by
    simpa only [rpow_one] using eventually_large one_pos (49152 * B) (by positivity)
  refine ⟨a, ha, ?_⟩
  apply (hs.and_eventually (hmean.and ((eventually_ge_atTop 2).and
    ((eventually_ge_atTop T).and hgrowth)))).mono
  rintro H ⟨hg, hmean, hH, hHT, hl⟩
  let Z := H ^ B
  dsimp only
  generalize hscale : (H ^ B) ^ 768 = Y
  let W := Y * H
  have hH0 : 0 < H := by omega
  have hyd : Y = H ^ d := by unfold d; rw [← hscale, mul_comm 768, pow_mul]
  have hy : 0 < Y := hyd ▸ Nat.pow_pos hH0
  have hhw : H ≤ W := Nat.le_mul_of_pos_left _ hy
  have hX (r : ℕ) (hp : r.Prime) (hry : r ≤ Y) : H ≤ r * W ∧ r * W ≤ H ^ D := by
    refine ⟨hhw.trans (Nat.le_mul_of_pos_left _ hp.pos), ?_⟩
    calc
      _ ≤ Y * (Y * H) := Nat.mul_le_mul_right _ hry
      _ = H ^ (d + d + 1) := by rw [pow_succ, pow_add, ← hyd, mul_assoc]
      _ ≤ H ^ D := Nat.pow_le_pow_right hH0 (by unfold d D; omega)
  classical
  let E := Y.primesLE.filter fun r => scarce r (r * W)
  have hE (r : ℕ) (hr : r ∈ E) : r.Prime ∧ r ≤ Y ∧ (H : ℝ)^δ < r ∧ scarce r (r * W) := by
    obtain ⟨hr', h⟩ := mem_filter.mp hr
    obtain ⟨hry, hp⟩ := Nat.mem_primesLE.mp hr'
    refine ⟨hp, hry, lt_of_not_ge ?_, h⟩
    intro hle
    have hm : r ∈ exceptional D δ H :=
      ⟨hp, hle, r * W, (hX r hp hry).1, (hX r hp hry).2, h⟩
    rw [hg] at hm
    exact hm
  refine ⟨E, fun r hr => ⟨(hE r hr).1, (hE r hr).2.1⟩, ?_, ?_⟩
  · have hm := hmean E (fun r hr => by rw [← hyd]; exact hE r hr)
    rw [← hyd] at hm
    exact hm
  · intro r hp hry hn
    have hzy : Z ≤ Y := by
      rw [← hscale]
      apply Nat.le_self_pow
      decide
    exact plentiful_aps hp hB hH rfl hzy
      rfl (hX r hp hry).2 hl (fun h => hn (mem_filter.mpr ⟨Nat.mem_primesLE.mpr ⟨hry,hp⟩, h⟩))

private lemma sieve_budget {B H Y W Z : ℕ} {K C a : ℝ} (hH : 2 ≤ H) (hB : 0 < B)
    (hZ : Z = H ^ B) (hY : Y = Z ^ 768) (hW : W = Y * H)
    (ha : 0 < a) (hC : 1 ≤ C) (hk : 131072 * K < B)
    (hl : (49152 * B : ℝ) * log H < (H : ℝ))
    (hl' : (16384 * B * C : ℝ) * log H < (H : ℝ) ^ a)
    (E : Finset ℕ) (he : mass E ≤ (Y : ℝ) ^ (-a - a)) :
    2 * (Y : ℝ) + W * (C * (Y : ℝ) ^ a * mass E) +
      (W * (8 * (K * log H)) / (log Z)^2 + (Z : ℝ)^384) <
        (W : ℝ) / (4096 * B * log H) := by
  have hp : (1 : ℝ) < H := by exact_mod_cast (show 1 < H by omega)
  have hp0 : (0 : ℝ) < H := by linarith
  have hb : (0 : ℝ) < B := by exact_mod_cast hB
  have hc : 0 < C := by linarith
  have hz : H ≤ Z := by rw [hZ]; exact Nat.le_self_pow hB.ne' _
  have hzy : Z ≤ Y := by
    rw [hY]
    apply Nat.le_self_pow
    decide
  have hhy : (H : ℝ) ≤ Y := by exact_mod_cast hz.trans hzy
  have hy : (0 : ℝ) < Y := hp0.trans_le hhy
  have hw : (W : ℝ) = Y * (H : ℝ) := by rw [hW, Nat.cast_mul]
  have hw0 : (0 : ℝ) < W := by rw [hw]; positivity
  have hlog := log_pos hp
  let D := 4096 * (B : ℝ) * log H
  have hd : 0 < D := by unfold D; positivity
  have hYsmall : 3 * (Y : ℝ) < W / D / 4 := by
    rw [lt_div_iff₀ (by norm_num), lt_div_iff₀ hd, hw]
    unfold D
    linarith only [mul_lt_mul_of_pos_left hl hy]
  have hZsmall : (Z : ℝ)^384 ≤ Y := by
    rw [hY, Nat.cast_pow]
    exact pow_le_pow_right₀ (by exact_mod_cast (show 1 ≤ Z by omega)) (by decide)
  have hsieve : W * (8 * (K * log H)) / (log Z)^2 < (W : ℝ) / D / 4 := by
    rw [hZ, Nat.cast_pow, log_pow]
    unfold D
    field_simp
    linarith
  have he' : (Y : ℝ)^a * mass E ≤ ((Y : ℝ)^a)⁻¹ := by
    apply (mul_le_mul_of_nonneg_left he (rpow_pos_of_pos hy a).le).trans
    rw [← rpow_add hy, show a + (-a - a) = -a by ring, rpow_neg hy.le]
  have hc' : 4 * D * C < (Y : ℝ)^a := by
    refine lt_of_lt_of_le ?_ (rpow_le_rpow hp0.le hhy ha.le)
    unfold D
    linarith
  have hmass : W * (C * (Y : ℝ)^a * mass E) < (W : ℝ) / D / 4 := by
    rw [mul_assoc C]
    apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left he' hc.le) hw0.le)
    have hy' := rpow_pos_of_pos hy a
    field_simp
    linarith
  change _ < (W : ℝ) / D
  linarith only [hYsmall, hZsmall, hsieve, hmass, div_pos hw0 hd]

private theorem shifted_prime_supply :
    ∃ a : ℝ, 0 < a ∧ ∀ (N M : ℕ) (C : ℝ), 1 ≤ C →
      ∃ (W Y : ℕ) (E : Finset ℕ), 2 ≤ Y ∧ (∀ e ∈ E, e.Prime ∧ M < e ∧ e ≤ Y) ∧
        ∀ r : ℕ, r.Prime → r ≤ Y → r ∉ E →
          2 * (Y : ℝ) + W * (C * (Y : ℝ) ^ a * mass E) <
            ((hits (pool N (r * W) Y) r).card : ℝ) := by
  obtain ⟨K, hK, hk⟩ := DuffinSchaeffer.prod_primesLE_div_sub_one_le_mul_log
  obtain ⟨B, hb⟩ := exists_nat_gt (131072 * K)
  have hbr : (0 : ℝ) < B := by linarith
  have hB : 0 < B := by exact_mod_cast hbr
  obtain ⟨a, ha, hs⟩ := progressions_at_scales B hB
  refine ⟨a, ha, ?_⟩
  intro N M C hc
  have hc0 : 0 < C := by linarith
  have hl := eventually_large (show (0 : ℝ) < 1 by norm_num) (49152 * B) (by positivity)
  have hl' := eventually_large ha (16384 * B * C) (by positivity)
  have htm := ((tendsto_rpow_atTop (show 0 < a + a by linarith)).comp
    tendsto_natCast_atTop_atTop).eventually (eventually_gt_atTop (M : ℝ))
  obtain ⟨H, ⟨E, hE, he, hrr⟩, hH, hn, hl, hl', hm⟩ :=
    (hs.and_eventually ((eventually_ge_atTop 2).and ((eventually_ge_atTop N).and
      (hl.and (hl'.and htm))))).exists
  let Z := H ^ B
  generalize hscale : (H ^ B) ^ 768 = Y at hE he hrr
  let W := Y * H
  have hz : H ≤ Z := Nat.le_self_pow hB.ne' _
  have hzy : Z ≤ Y := by
    rw [← hscale]
    apply Nat.le_self_pow
    decide
  have hy := hz.trans hzy
  have hY := hH.trans hy
  have hp : (0 : ℝ) < Y := by exact_mod_cast (show 0 < Y by omega)
  have hh : (M : ℝ) < (Y : ℝ) ^ (a + a) := lt_of_lt_of_le hm
    (rpow_le_rpow (Nat.cast_nonneg H) (Nat.cast_le.mpr hy) (by linarith))
  refine ⟨W, Y, E, hY, ?_, ?_⟩
  · intro e hee
    obtain ⟨hep, hey⟩ := hE e hee
    refine ⟨hep, ?_, hey⟩
    have him : (e : ℝ)⁻¹ ≤ mass E := single_le_sum (f := fun i : ℕ => (i : ℝ)⁻¹)
      (fun i _ => by positivity) hee
    have hu := him.trans he
    rw [show -a - a = -(a+a) by ring, rpow_neg hp.le,
      inv_le_inv₀ (by exact_mod_cast hep.pos : (0 : ℝ) < e) (rpow_pos_of_pos hp _)] at hu
    exact_mod_cast hh.trans_le hu
  intro r hr hry hrf
  rw [rpow_one] at hl
  have hbudget := sieve_budget (Y := Y) (W := W) (Z := H ^ B) hH hB rfl hscale.symm rfl
    ha hc hb hl hl' E he
  have hupper := shifted_upper (W := W) hr hry hH (show 1 < Z by omega) hzy le_rfl
    (hn.trans hz) (hk H hH)
  exact lt_of_add_lt_add_right (hbudget.trans_le ((hrr r hr hry hrf).trans hupper))

private theorem infinite_sigma_mem_range_totient :
    {m : ℕ | 0 < m ∧ ∃ n, 0 < n ∧ n.totient = sigma 1 m}.Infinite := by
  apply infinite_sigma_mem_range_totient_of_prime_finsets
  intro N
  obtain ⟨a, ha, hs⟩ := shifted_prime_supply
  obtain ⟨M, hM, C, hC, h⟩ := chain_bound ha
  obtain ⟨X, Y, E, hY, hE, hc⟩ := hs N M C hC
  obtain ⟨F, hef, hf, hF, hm⟩ := h Y E hE
  refine prune_pool N X Y F hY (fun h2 => (hf 2 h2).2.1.not_ge hM)
    (fun p hp => (hf p hp).1) hF ?_
  intro r hr hry hrf
  exact lt_of_le_of_lt (add_le_add le_rfl (mul_le_mul_of_nonneg_left hm (Nat.cast_nonneg X)))
    (hc r hr hry (fun hre => hrf (hef hre)))

end MathlibExt.NumberTheory.TotientEqSigmaInfinite

namespace MathlibExt.NumberTheory.TotientEqualsSigmaErdosProblem48Wanted

/--
Resolved true: Ford, Luca and Pomerance proved that there are infinitely many pairs of positive
integers `(n, m)` with `φ(n) = σ(m)`. Their bound, at least `exp((log log x) ^ c)` integers `a ≤ x`
of the form `a = φ(n) = σ(m)` for an absolute `c > 0`, is stronger than this statement and is not
proved here. Source: T. F. Bloom, Erdős Problems, Problem #48, https://www.erdosproblems.com/48
(status PROVED (LEAN)); resolution: K. Ford, F. Luca and C. Pomerance, Common values of the
arithmetic functions φ and σ, Bull. Lond. Math. Soc. (2010), 478-488, erdosproblems.com/48: at least
exp((log log x)^c) values a ≤ x with a = φ(n) = σ(m), https://www.erdosproblems.com/48.
-/
public theorem totientEqSigmaInfinite_holds : totientEqSigmaInfinite :=
  TotientEqSigmaInfinite.of_infinite_sigma_mem_range_totient
    TotientEqSigmaInfinite.infinite_sigma_mem_range_totient

end MathlibExt.NumberTheory.TotientEqualsSigmaErdosProblem48Wanted
