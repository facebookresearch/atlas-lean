/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.LinearRecurrence
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.NumberTheory.ArithmeticFunction.Misc
public import MathlibExt.NumberTheory.RoughNumberSieve
public import MathlibExt.NumberTheory.Recurrences.EulerFunctionLinearRecurrence
import
  MathlibExt.NumberTheory.Recurrences.EulerFunctionLinearRecurrenceCardDivisorsSigmaGtExpSqrtLogLe
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.NumberTheory.NumberField.House
import Mathlib.NumberTheory.NumberField.InfinitePlace.Embeddings
import Mathlib.FieldTheory.SplittingField.Construction
import Mathlib.Algebra.Group.ForwardDiff
import Mathlib.RingTheory.Polynomial.Pochhammer
import Mathlib.Topology.Algebra.Order.Polynomial
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Exceptional indices for the totient and divisor sum along a linear recurrence

Let `U` be an integer sequence satisfying a nondegenerate linear recurrence of minimal order.
Suppose that `|U n|` does not eventually agree with any rational polynomial in `n`.
Then `MetaMathlibExt.card_totient_sigma_inequality_fails_le_div_log` bounds the number of
indices `1 ≤ n ≤ x` where `|U (φ n)| ≤ φ (|U n|)` fails by `O(x / log x)`. The same bound holds
for failures of `σ (|U n|) ≤ |U (σ n)|`.

We factor the characteristic polynomial over a number field and use short shifts to bound
`|U n|` from below outside a sparse set. Counting the preimages of this set under `σ` lets us
apply the lower bound at both `n` and `σ n`. The gaps `n - φ n` and `σ n - n` then give the
two inequalities outside a common exceptional set.
-/

namespace MetaMathlibExt

open Filter Finset Polynomial NumberField Real

noncomputable section

variable {K : Type} [Field K]

/-- One linear factor of the characteristic polynomial acting on sequences. -/
private def diff (a : K) (u : ℕ → K) (n : ℕ) := u (n + 1) - a * u n

/-- Apply the factors indexed by a list, retaining multiplicities. -/
private def reduceSeq : List K → (ℕ → K) → ℕ → K
  | [], u => u
  | a :: l, u => reduceSeq l (diff a u)

private lemma reduce_comm (l : List K) (a : K) (u : ℕ → K) :
    reduceSeq l (diff a u) = diff a (reduceSeq l u) := by
  induction l generalizing u with
  | nil => rfl
  | cons b l ih =>
    have e : diff b (diff a u) = diff a (diff b u) := by
      funext n
      simp only [diff]
      ring
    rw [reduceSeq, e, ih, reduceSeq]

private lemma reduce_perm {l m : List K} (h : l.Perm m) (u : ℕ → K) :
    reduceSeq l u = reduceSeq m u := by
  induction h generalizing u with
  | nil => rfl
  | cons _ _ ih => exact ih _
  | swap a b l =>
    simp only [reduceSeq]
    congr 1
    funext n
    simp only [diff]
    ring
  | trans _ _ ih jk => exact (ih u).trans (jk u)

/-- Shift a sequence forward by one index. -/
private def shiftOp : Module.End K (ℕ → K) where
  toFun u n := u (n + 1)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private lemma red_prod (l : List K) (u : ℕ → K) :
    aeval shiftOp (l.map (fun a => X - C a)).prod u = reduceSeq l u := by
  induction l with
  | nil => simp [reduceSeq]
  | cons a l ih =>
    rw [List.map_cons, List.prod_cons, map_mul, mul_apply_eq_comp, ih, map_sub,
      aeval_X, aeval_C, reduceSeq, reduce_comm]
    rfl

private lemma start_list [CharZero K] (E : LinearRecurrence ℤ)
    (hs : (E.charPoly.map (Int.castRingHom K)).Splits)
    (U : ℕ → ℤ) (hU : E.IsSolution (fun n => U (n + 1))) :
    ∃ l : List K, (∀ a ∈ l, (E.charPoly.map (Int.castRingHom K)).IsRoot a) ∧
      reduceSeq l (fun n => (U (n + 1) : K)) = 0 := by
  let p := E.charPoly.map (Int.castRingHom K)
  refine ⟨p.roots.toList, fun a ha => (mem_roots
    (E.charPoly_monic.map _).ne_zero).mp (Multiset.mem_toList.mp ha), ?_⟩
  have hp : (p.roots.toList.map (fun a => X - C a)).prod = p := by
    simpa using (hs.eq_prod_roots_of_monic (E.charPoly_monic.map _)).symm.trans
      (show E.charPoly.map (Int.castRingHom K) = p from rfl)
  have hpow (k : ℕ) (u : ℕ → K) (n : ℕ) : (shiftOp ^ k) u n = u (n + k) := by
    induction k generalizing n with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', mul_apply_eq_comp]
      change (shiftOp ^ k) u (n + 1) = _
      rw [ih, Nat.add_right_comm, Nat.add_assoc]
  rw [← red_prod, hp]
  funext n
  simp only [p, LinearRecurrence.charPoly, ← C_mul_X_pow_eq_monomial, Polynomial.map_sub,
    Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow,
    Polynomial.map_X, map_sub, map_sum, map_mul, aeval_C, aeval_X, map_pow,
    mul_apply_eq_comp, Algebra.algebraMap_eq_smul_one, LinearMap.sub_apply,
    LinearMap.sum_apply, LinearMap.smul_apply, one_apply_eq_self, Pi.sub_apply,
    Pi.smul_apply, Finset.sum_apply, hpow, smul_eq_mul, Int.coe_castRingHom, Pi.zero_apply]
  simpa [sub_eq_zero] using congrArg (Int.cast : ℤ → K) (hU n)

private lemma polynomial_of_differences (v : ℕ → ℚ) (d : ℕ)
    (hd : (fwdDiff 1)^[d] v = 0) :
    ∃ P : ℚ[X], ∀ᶠ n : ℕ in atTop, |v n| = P.eval (n : ℚ) := by
  let P := ∑ k ∈ range d, descPochhammer ℚ k *
    C (((fwdDiff 1)^[k] v 0) / (k.factorial : ℚ))
  have he (n : ℕ) : v n = P.eval (n : ℚ) := by
    have h := shift_eq_sum_fwdDiff_iter 1 v n 0
    simp only [nsmul_eq_mul, Nat.cast_id, mul_one, zero_add] at h
    rw [h]
    simp only [P, eval_finsetSum, eval_mul, eval_C, Nat.cast_choose_eq_descPochhammer_div]
    apply sum_congr_of_eq_on_inter
    · intro k hk hk'
      have hk0 : d ≤ k := by simpa using hk'
      obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hk0
      rw [Function.iterate_add_apply, hd, Function.iterate_fixed
        (show fwdDiff 1 (0 : ℕ → ℚ) = 0 by ext; simp [fwdDiff])]
      simp
    · intro k hk hk'
      have hk0 : n < k := by simp at hk'; omega
      rw [← mul_div_assoc, ← div_mul_eq_mul_div, ← Nat.cast_choose_eq_descPochhammer_div,
        Nat.choose_eq_zero_of_lt hk0]
      simp
    · intros; ring
  have hs : (∀ᶠ n in atTop, 0 ≤ v n) ∨ (∀ᶠ n in atTop, v n ≤ 0) := by
    simp_rw [he]
    rcases le_or_gt P.degree 0 with h | h
    · rw [eq_C_of_degree_le_zero h]
      simp only [eval_C]
      exact (le_total 0 _).imp (fun e => Eventually.of_forall fun _ => e)
        (fun e => Eventually.of_forall fun _ => e)
    rcases le_total 0 P.leadingCoeff with hp | hp
    · exact Or.inl ((P.tendsto_atTop_of_leadingCoeff_nonneg h hp).comp
        tendsto_natCast_atTop_atTop |>.eventually (eventually_ge_atTop 0))
    · exact Or.inr ((P.tendsto_atBot_of_leadingCoeff_nonpos h hp).comp
        tendsto_natCast_atTop_atTop |>.eventually (eventually_le_atBot 0))
  rcases hs with hs | hs
  · exact ⟨P, hs.mono fun n hn => (abs_of_nonneg hn).trans (he n)⟩
  · exact ⟨-P, hs.mono fun n hn => by rw [abs_of_nonpos hn, he, eval_neg]⟩

/- When every root in the list equals the same sign, twisting by its powers converts the
recurrence into vanishing ordinary differences without changing the absolute values. -/
private lemma unit_case [NumberField K] (U : ℕ → ℤ) (b : K) (hb : b ^ 2 = 1)
    (l : List K) (hl : ∀ a ∈ l, a = b)
    (hu : reduceSeq l (fun n => (U (n + 1) : K)) = 0) :
    ∃ P : ℚ[X], ∀ᶠ n in atTop, ((|U n| : ℤ) : ℚ) = P.eval (n : ℚ) := by
  obtain ⟨z, hz, he⟩ : ∃ z : ℚ, |z| = 1 ∧ (z : K) = b := by
    rcases sq_eq_one_iff.mp hb with h | h
    · exact ⟨1, by simp, by simp [h]⟩
    · exact ⟨-1, by simp, by simp [h]⟩
  have aux (l : List K) (hl : ∀ a ∈ l, a = b) (u : ℕ → K) (v : ℕ → ℚ) (c : K)
      (hv : ∀ n, (v n : K) = b ^ n * c * u n) (hr : reduceSeq l u = 0) :
      (fwdDiff 1)^[l.length] v = 0 := by
    induction l generalizing u v c with
    | nil =>
      funext n
      change u = 0 at hr
      change v n = 0
      exact_mod_cast (show (v n : K) = 0 by simp [hv, hr])
    | cons a l ih =>
      rw [List.length_cons, Function.iterate_succ_apply]
      have ha := hl a (by simp)
      subst a
      refine ih (fun a ha => hl a (by simp [ha])) (diff b u) _ (b * c) ?_ hr
      intro n
      simp only [fwdDiff, Rat.cast_sub, hv, diff, pow_succ]
      linear_combination (b ^ n * c * u n) * hb
  let v (n : ℕ) := z ^ n * (U (n + 1) : ℚ)
  obtain ⟨P, hP⟩ := polynomial_of_differences v l.length
    (aux l hl _ v 1 (fun n => by simp [v, he]) hu)
  refine ⟨P.comp (X - 1), ?_⟩
  obtain ⟨N, hN⟩ := eventually_atTop.mp hP
  filter_upwards [eventually_ge_atTop (N + 1)] with n hn
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  simpa [eval_comp, v, abs_mul, abs_pow, hz] using hN m (by omega)

/-- The nondegeneracy condition on a characteristic polynomial over the complex numbers. -/
private def Regular (p : ℤ[X]) : Prop :=
  ∀ a b : ℂ, (p.map (Int.castRingHom ℂ)).IsRoot a →
    (p.map (Int.castRingHom ℂ)).IsRoot b →
    a ≠ 0 ∧ (a ≠ b → ∀ m : ℕ, 0 < m → (a / b) ^ m ≠ 1)

/-- A root after extending the coefficients to the chosen number field. -/
private def Root [NumberField K] (p : ℤ[X]) (a : K) :=
  (p.map (Int.castRingHom K)).IsRoot a

variable [NumberField K] {p : ℤ[X]}

private lemma root_map {a : K} (ha : Root p a) (σ : K →+* ℂ) :
    (p.map (Int.castRingHom ℂ)).IsRoot (σ a) := by
  have h := IsRoot.map σ ha
  rwa [Polynomial.map_map, show σ.comp (Int.castRingHom K) = Int.castRingHom ℂ by ext; simp] at h

private lemma root_int (hp : p.Monic) {a : K} (ha : Root p a) : IsIntegral ℤ a :=
  ⟨p, hp, by rw [Polynomial.eval₂_eq_eval_map]; exact ha⟩

private lemma regular_pow (hr : Regular p) {a b : K} (ha : Root p a) (hb : Root p b)
    (m : ℕ) (hm : 0 < m) (e : a ^ m = b ^ m) : a = b := by
  let σ : K →+* ℂ := Classical.arbitrary _
  apply σ.injective
  by_contra h
  apply (hr _ _ (root_map ha σ) (root_map hb σ)).2 h m hm
  rw [div_pow, ← map_pow, e, map_pow, div_self (pow_ne_zero _
    (hr _ _ (root_map hb σ) (root_map hb σ)).1)]

private lemma regular_ne (hr : Regular p) {a : K} (ha : Root p a) : a ≠ 0 := by
  let σ : K →+* ℂ := Classical.arbitrary _
  exact fun h => (hr _ _ (root_map ha σ) (root_map ha σ)).1 (by simp [h])

open scoped ComplexConjugate in
private lemma regular_sq (hr : Regular p) {b : K} (hb : Root p b)
    {m : ℕ} (hm : 0 < m) (e : b ^ m = 1) : b ^ 2 = 1 := by
  let σ : K →+* ℂ := Classical.arbitrary _
  let τ := (starRingEnd ℂ).comp σ
  have eq : σ b = conj (σ b) := by
    change σ b = τ b
    by_contra h
    apply (hr _ _ (root_map hb σ) (root_map hb τ)).2 h m hm
    rw [div_pow, ← map_pow, ← map_pow, e, map_one, map_one, div_one]
  apply σ.injective
  rw [map_pow, map_one, sq]
  exact (show σ b * σ b = 1 by
    calc
      _ = σ b * conj (σ b) := by rw [← eq]
      _ = 1 := by rw [Complex.mul_conj', Complex.norm_eq_one_of_pow_eq_one
        (by rw [← map_pow, e, map_one] : σ b ^ m = 1) hm.ne']; simp)

/- Remove one root of maximum modulus from a shortest annihilating list. What remains
produces a nonzero geometric progression. If no embedding gives modulus greater than one,
Kronecker’s theorem and nondegeneracy reduce the list to the case of a single sign. -/
private lemma active_root (hr : Regular p) (hp : p.Monic) (U : ℕ → ℤ)
    (hpoly : ¬ ∃ P : ℚ[X], ∀ᶠ n in atTop, ((|U n| : ℤ) : ℚ) = P.eval (n : ℚ))
    (h : ∃ l : List K, (∀ a ∈ l, Root p a) ∧ reduceSeq l (fun n => (U (n + 1) : K)) = 0) :
    ∃ (σ : K →+* ℂ) (b c : K) (l : List K), Root p b ∧ 1 < ‖σ b‖ ∧ c ≠ 0 ∧
      (∀ a ∈ l, Root p a ∧ ‖σ a‖ ≤ ‖σ b‖) ∧
      ∀ n, reduceSeq l (fun j => (U (j + 1) : K)) n = c * b ^ n := by
  classical
  let u (n : ℕ) := (U (n + 1) : K)
  have hex : ∃ d, ∃ l : List K, l.length = d ∧ (∀ a ∈ l, Root p a) ∧ reduceSeq l u = 0 := by
    obtain ⟨l, hl⟩ := h
    exact ⟨_, l, rfl, hl⟩
  obtain ⟨l, hlen, hl, hu⟩ := Nat.find_spec hex
  have hn : l ≠ [] := by
    intro he
    subst l
    exact hpoly (unit_case U (1 : K) (by simp) [] (by simp) hu)
  obtain ⟨⟨b, σ⟩, hbσ, hmax⟩ := exists_max_image (l.toFinset ×ˢ (univ : Finset (K →+* ℂ)))
    (fun z => ‖z.2 z.1‖) (((List.toFinset_nonempty_iff _).mpr hn).product univ_nonempty)
  have hb : b ∈ l := List.mem_toFinset.mp (mem_product.mp hbσ).1
  have hm (a : K) (ha : a ∈ l) (τ : K →+* ℂ) : ‖τ a‖ ≤ ‖σ b‖ :=
    hmax (a, τ) (by simp [ha])
  have hbig : 1 < ‖σ b‖ := by
    by_contra! hsmall
    have hs (a : K) (ha : a ∈ l) : a ^ 2 = 1 := by
      obtain ⟨m, hm', he⟩ := Embeddings.pow_eq_one_of_norm_le_one K ℂ
        (regular_ne hr (hl a ha)) (root_int hp (hl a ha)) (fun τ => (hm a ha τ).trans hsmall)
      exact regular_sq hr (hl a ha) hm' he
    exact hpoly (unit_case U b (hs b hb) l (fun a ha =>
      regular_pow hr (hl a ha) (hl b hb) 2 (by decide) ((hs a ha).trans (hs b hb).symm)) hu)
  let v := reduceSeq (l.erase b) u
  have hd : diff b v = 0 := by
    rw [← reduce_comm]
    exact (reduce_perm (List.perm_cons_erase hb) u).symm.trans hu
  have hv (n : ℕ) : v n = v 0 * b ^ n := by
    induction n with
    | zero => simp
    | succ n ih =>
      have e : v (n + 1) - b * v n = 0 := congrFun hd n
      rw [sub_eq_zero.mp e, ih, pow_succ]
      ring
  refine ⟨σ, b, v 0, l.erase b, hl b hb, hbig, ?_, fun a ha =>
    ⟨hl a (List.mem_of_mem_erase ha), hm a (List.mem_of_mem_erase ha) σ⟩, hv⟩
  intro hz
  have hle := Nat.find_min' hex ⟨l.erase b, rfl, fun a ha => hl a (List.mem_of_mem_erase ha),
    show v = 0 by funext n; rw [hv, hz, zero_mul]; rfl⟩
  have := (List.perm_cons_erase hb).length_eq
  rw [List.length_cons] at this
  omega

/-- The multiplier produced when a shift of length `h` removes the factor associated to `a`. -/
private def geo (b a : K) (h : ℕ) := ∑ i ∈ range h, b ^ i * a ^ (h - 1 - i)

/- The geometric sum is a nonzero algebraic integer, even for repeated roots. Its norm
bounds one conjugate from below once we bound the others from above. -/
private lemma geo_lower (hr : Regular p) (hp : p.Monic) {a b : K}
    (ha : Root p a) (hb : Root p b) (σ : K →+* ℂ) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ h : ℕ, 0 < h → 1 ≤ ‖σ (geo b a h)‖ * exp (D * h) := by
  let M := 1 + house a + house b
  have ha0 := house_nonneg a
  have hb0 := house_nonneg b
  have hM : 1 ≤ M := by unfold M; linarith
  let d := Module.finrank ℚ K - 1
  refine ⟨(1 + log M) * d, mul_nonneg (by linarith [log_nonneg hM]) (by positivity), ?_⟩
  intro h hh
  have hne : geo b a h ≠ 0 := by
    intro e
    have eq : b = a := regular_pow hr hb ha h hh (by
      rw [← sub_eq_zero, ← geom_sum₂_mul, ← geo, e, zero_mul])
    subst a
    rw [geo, geom_sum₂_self] at e
    exact (mul_ne_zero (Nat.cast_ne_zero.mpr hh.ne') (pow_ne_zero _ (regular_ne hr hb))) e
  have hi : IsIntegral ℤ (geo b a h) :=
    IsIntegral.sum _ fun i _ => ((root_int hp hb).pow i).mul ((root_int hp ha).pow _)
  have hn : 1 ≤ ‖Algebra.norm ℚ (geo b a h)‖ := by
    obtain ⟨z, hz⟩ := IsIntegrallyClosed.isIntegral_iff.mp (Algebra.isIntegral_norm ℚ hi)
    have hnz := (Algebra.norm_ne_zero_iff (R := ℚ)).mpr hne
    rw [← hz, eq_intCast] at hnz ⊢
    rw [Int.norm_cast_rat, Int.norm_eq_abs]
    exact_mod_cast Int.one_le_abs (by exact_mod_cast hnz : z ≠ 0)
  refine hn.trans ((norm_norm_le_norm_mul_house_pow _ σ).trans
    (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)))
  have hg : house (geo b a h) ≤ exp ((1 + log M) * h) := by
    calc
      _ ≤ ∑ i ∈ range h, house (b ^ i * a ^ (h - 1 - i)) := house_sum_le_sum_house _ _
      _ ≤ ∑ _i ∈ range h, M ^ h := by
        refine sum_le_sum fun i hi => (house_mul_le _ _).trans ?_
        rw [house_pow, house_pow]
        have hi' := mem_range.mp hi
        exact (mul_le_mul (pow_le_pow_left₀ hb0 (show house b ≤ M by unfold M; linarith) _)
          (pow_le_pow_left₀ ha0 (show house a ≤ M by unfold M; linarith) _)
          (by positivity) (by positivity)).trans (by rw [← pow_add]; gcongr; omega)
      _ = (h : ℝ) * M ^ h := by simp
      _ ≤ _ := by
        rw [add_mul, one_mul, exp_add, mul_comm (log M), exp_nat_mul, exp_log (by linarith)]
        gcongr
        linarith [add_one_le_exp (h : ℝ)]
  rw [show (1 + log M) * d * h = d * ((1 + log M) * h) by ring, exp_nat_mul]
  exact pow_le_pow_left₀ (house_nonneg _) hg _

/- Every element either starts a pair at distance at most `H`, or has room for a disjoint
interval of length `H` among the remaining elements. -/
private lemma count_pairs (s : Finset ℕ) (H Y B : ℕ) (hHY : H ≤ Y)
    (hs : ∀ n ∈ s, n < Y)
    (hb : ∀ h : ℕ, 0 < h → h ≤ H →
      (s.filter (fun n => n + h ∈ s)).card * H ^ 2 ≤ B) :
    s.card * H ≤ B + 2 * Y := by
  let t := (Icc 1 H).biUnion (fun h => s.filter (fun n => n + h ∈ s))
  have ht : t.card * H ≤ B := by
    by_cases hH : H = 0
    · simp [hH]
    apply le_of_mul_le_mul_right _ (Nat.pos_of_ne_zero hH)
    rw [mul_assoc, ← sq]
    refine le_trans (Nat.mul_le_mul_right _ (card_biUnion_le : t.card ≤ _)) ?_
    rw [sum_mul]
    exact (sum_le_sum (s := Icc 1 H) fun h hh =>
      hb h (mem_Icc.mp hh).1 (mem_Icc.mp hh).2).trans (by simp [mul_comm])
  have gap (n m : ℕ) (hn : n ∈ s \ t) (hm : m ∈ s \ t) (e : n < m) : n + H < m := by
    by_contra! he
    exact (mem_sdiff.mp hn).2 (mem_biUnion.mpr ⟨m - n, mem_Icc.mpr ⟨by omega, by omega⟩,
      mem_filter.mpr ⟨(mem_sdiff.mp hn).1, by rw [Nat.add_sub_of_le e.le]; exact
        (mem_sdiff.mp hm).1⟩⟩)
  have hi : ((s \ t) ×ˢ range H).card ≤ (range (2 * Y)).card := by
    apply card_le_card_of_injOn (fun z => z.1 + z.2)
    · rintro ⟨n, i⟩ h
      obtain ⟨hn, hi⟩ := mem_product.mp h
      have := hs n (mem_sdiff.mp hn).1
      have := mem_range.mp hi
      exact mem_range.mpr (by dsimp; omega)
    · rintro ⟨n, i⟩ hn ⟨m, j⟩ hm e
      obtain ⟨hn, hi⟩ := mem_product.mp hn
      obtain ⟨hm, hj⟩ := mem_product.mp hm
      have := mem_range.mp hi
      have := mem_range.mp hj
      dsimp at e
      rcases lt_trichotomy n m with h | h | h
      · have := gap n m hn hm h; omega
      · exact Prod.ext h (by dsimp; omega)
      · have := gap m n hm hn h; omega
  rw [card_product, card_range, card_range] at hi
  refine le_trans (Nat.mul_le_mul_right H (card_le_card_sdiff_add_card (s := s) (t := t))) ?_
  rw [add_mul, add_comm]
  exact Nat.add_le_add ht hi

omit [NumberField K] in
private lemma red_jump (l : List K) (a : K) (u : ℕ → K) (h n : ℕ) :
    reduceSeq l (fun j => u (j + h) - a ^ h * u j) n =
      reduceSeq l u (n + h) - a ^ h * reduceSeq l u n := by
  induction l generalizing u with
  | nil => rfl
  | cons b l ih =>
    have e : diff b (fun j => u (j + h) - a ^ h * u j) =
        fun j => diff b u (j + h) - a ^ h * diff b u j := by
      funext j
      simp only [diff, Nat.add_right_comm j 1 h]
      ring
    rw [reduceSeq, e, ih, reduceSeq]

omit [NumberField K] in
private lemma jump (l : List K) (a b c : K) (u : ℕ → K)
    (he : ∀ n, reduceSeq (a :: l) u n = c * b ^ n) (h n : ℕ) :
    reduceSeq l (fun j => u (j + h) - a ^ h * u j) n = c * geo b a h * b ^ n := by
  rw [red_jump]
  induction h with
  | zero => simp [geo]
  | succ h ih =>
    have e := he (n + h)
    rw [reduceSeq, reduce_comm, diff, pow_add] at e
    rw [geo, Nat.succ_sub_one, geom_sum₂_succ_eq, pow_succ, ← Nat.add_assoc]
    rw [geo] at ih
    linear_combination e + a * ih

/- For each short distance `h`, pairs of small values give small values of a sequence
with one fewer factor. Squaring the shift bound at each step pays for all choices of `h`. -/
private lemma few_small (hr : Regular p) (hp : p.Monic) (σ : K →+* ℂ)
    {b : K} (hb : Root p b) (r : ℝ) (hr0 : 0 < r) (hrb : ‖σ b‖ = exp r)
    (l : List K) (hl : ∀ a ∈ l, Root p a ∧ ‖σ a‖ ≤ ‖σ b‖) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (u : ℕ → K) (c : K), (∀ n, reduceSeq l u n = c * b ^ n) →
      ∀ (H Y : ℕ), 1 ≤ H → H ^ (2 ^ l.length) ≤ Y →
      ∀ s : Finset ℕ, (∀ n ∈ s, n < Y ∧
        ‖σ (u n)‖ < ‖σ c‖ * exp (r * n - C * (H : ℝ) ^ (2 ^ l.length))) →
      s.card * H ≤ (2 * l.length) * Y := by
  induction l with
  | nil =>
    refine ⟨0, le_rfl, fun u c he H Y _ _ s hs => ?_⟩
    have hem : s = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro n hn
      have h : u n = c * b ^ n := he n
      simpa [h, norm_mul, norm_pow, hrb, ← exp_nat_mul, mul_comm r] using (hs n hn).2
    simp [hem]
  | cons a l ih =>
    obtain ⟨ha, hab⟩ := hl a (by simp)
    obtain ⟨D, hd, hD⟩ := geo_lower hr hp ha hb σ
    obtain ⟨C, hc, hC⟩ := ih fun z hz => hl z (by simp [hz])
    refine ⟨C + D + r + 1, by positivity, fun u c he H Y hH hY s hs => ?_⟩
    have hHY : H ≤ H ^ (2 ^ (a :: l).length) := Nat.le_self_pow (by positivity) H
    rw [List.length_cons, mul_add, mul_one, add_mul]
    apply count_pairs s H Y _ (hHY.trans hY) (fun n hn => (hs n hn).1)
    intro h hh hhH
    have heq : (H ^ 2) ^ (2 ^ l.length) = H ^ (2 ^ (l.length + 1)) := by
      rw [← pow_mul, pow_succ' 2 l.length]
    refine hC _ _ (jump l a b c u he h) (H ^ 2) Y (by exact one_le_pow₀ hH) (heq.le.trans hY) _
      (fun n hn => ?_)
    obtain ⟨hn, hnh⟩ := mem_filter.mp hn
    refine ⟨(hs n hn).1, ?_⟩
    let L := (H : ℝ) ^ (2 ^ (l.length + 1))
    have hhL : (h : ℝ) ≤ L := by unfold L; exact_mod_cast hhH.trans hHY
    have hL : 1 ≤ L := (show (1 : ℝ) ≤ h by exact_mod_cast hh).trans hhL
    let A := r * n - (C + D + r + 1) * L
    have h1 : ‖σ (u (n + h))‖ < ‖σ c‖ * exp (A + r * h) := by
      convert (hs _ hnh).2 using 3
      simp only [A, L, List.length_cons, Nat.cast_add]
      ring
    have h2 : ‖σ (a ^ h * u n)‖ ≤ ‖σ c‖ * exp (A + r * h) := by
      rw [map_mul, map_pow, norm_mul, norm_pow, exp_add, mul_comm r (h : ℝ), exp_nat_mul,
        ← hrb, ← mul_assoc, mul_comm _ (‖σ b‖ ^ h)]
      exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hab _) (hs _ hn).2.le
        (norm_nonneg _) (by positivity)
    rw [map_sub, map_mul σ c, norm_mul, ← Nat.cast_pow, heq, Nat.cast_pow]
    refine (norm_sub_le _ _).trans_lt ((add_lt_add_of_lt_of_le h1 h2).trans_le ?_)
    calc
      _ = ‖σ c‖ * (2 * exp (A + r * h)) := by ring
      _ ≤ ‖σ c‖ * ((‖σ (geo b a h)‖ * exp (D * h)) * exp (A + r * h + 1)) := by
        apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
        rw [exp_add _ 1, mul_comm 2]
        exact (mul_le_mul_of_nonneg_left (by linarith [add_one_le_exp 1] : 2 ≤ exp 1)
          (exp_pos _).le).trans (le_mul_of_one_le_left (by positivity) (hD h hh))
      _ ≤ _ := by
        rw [← mul_assoc, ← mul_assoc, mul_assoc _ (exp _), ← exp_add]
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        apply exp_le_exp.mpr
        change _ ≤ r * n - C * L
        unfold A
        nlinarith

private lemma growth (σ : K →+* ℂ) (b : K) (r : ℝ) (hr : 0 < r) (hrb : ‖σ b‖ = exp r)
    (l : List K) (u : ℕ → K) (c : K) (he : ∀ n, reduceSeq l u n = c * b ^ n)
    (hl : ∀ a ∈ l, ‖σ a‖ ≤ ‖σ b‖) :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ n : ℕ, ‖σ (u n)‖ ≤ A * (n + 1 : ℝ) ^ l.length * exp (r * n) := by
  induction l generalizing u with
  | nil =>
    refine ⟨max 1 ‖σ c‖, le_max_left .., fun n => ?_⟩
    have e : u n = c * b ^ n := he n
    simp only [e, map_mul, map_pow, norm_mul, norm_pow, hrb, List.length_nil, pow_zero,
      mul_one, mul_comm r, exp_nat_mul]
    gcongr
    exact le_max_right ..
  | cons a l ih =>
    obtain ⟨A, hA, h⟩ := ih (diff a u) he (fun z hz => hl z (by simp [hz]))
    let B := A + ‖σ (u 0)‖
    have hB : A ≤ B := le_add_of_nonneg_right (norm_nonneg _)
    refine ⟨B, hA.trans hB, ?_⟩
    intro n
    induction n with
    | zero => simpa using (show ‖σ (u 0)‖ ≤ B by unfold B; linarith)
    | succ n ih =>
      have he' : u (n + 1) = diff a u n + a * u n := by simp [diff]
      have hb := hl a (by simp)
      rw [hrb] at hb
      rw [he', map_add, map_mul, Nat.cast_succ, mul_add r, mul_one, exp_add, List.length_cons]
      rw [List.length_cons] at ih
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul]
      refine (add_le_add (h n) (mul_le_mul hb ih (norm_nonneg _) (exp_pos _).le)).trans ?_
      calc
        _ ≤ B * (n + 1 : ℝ) ^ l.length * exp (r * n) * exp r +
            exp r * (B * (n + 1 : ℝ) ^ (l.length + 1) * exp (r * n)) := by
          apply add_le_add_left
          have hB0 : 0 ≤ B := by linarith
          exact le_trans (by gcongr : A * _ * _ ≤ B * _ * _)
            (le_mul_of_one_le_right (by positivity)
              (one_le_exp_iff.mpr hr.le))
        _ = B * ((n + 1 : ℝ) ^ l.length * (n + 1 + 1)) * (exp (r * n) * exp r) := by ring
        _ ≤ _ := by
          rw [pow_succ]
          have : 0 ≤ B := by linarith
          gcongr
          linarith

open ArithmeticFunction

private lemma gaps (n : ℕ) (hn : n ≠ 1) (hn0 : n ≠ 0) :
    n.totient + n / n.minFac ≤ n ∧ n + n / n.minFac ≤ sigma 1 n := by
  have hp := Nat.minFac_prime hn
  have he := Nat.mul_div_cancel' (Nat.minFac_dvd n)
  let m := n / n.minFac
  have hm : 0 < m := Nat.pos_of_ne_zero (by
    intro hz
    exact hn0 (by rw [← he, show n / n.minFac = 0 from hz, mul_zero]))
  constructor
  · have hi : m ≤ ((range n).filter (fun a => ¬n.Coprime a)).card := by
      rw [← card_range m]
      refine card_le_card_of_injOn (fun a => n.minFac * a) ?_ (fun i _ j _ e =>
        Nat.eq_of_mul_eq_mul_left hp.pos e)
      intro a ha
      refine mem_filter.mpr ⟨mem_range.mpr ((Nat.mul_lt_mul_of_pos_left (mem_range.mp ha)
        hp.pos).trans_eq he), ?_⟩
      exact fun hc => hp.not_dvd_one (hc.gcd_eq_one ▸
        Nat.dvd_gcd (Nat.minFac_dvd n) (dvd_mul_right _ a))
    rw [Nat.totient_eq_card_coprime]
    exact (Nat.add_le_add_left hi _).trans (by rw [card_filter_add_card_filter_not, card_range])
  · have hmn : m < n := (lt_mul_of_one_lt_left hm hp.one_lt).trans_eq he
    have hsub : ({n, m} : Finset ℕ) ⊆ n.divisors := by
      intro i hi
      rcases mem_insert.mp hi with rfl | h
      · exact Nat.mem_divisors.mpr ⟨dvd_rfl, hn0⟩
      rw [mem_singleton.mp h]
      exact Nat.mem_divisors.mpr ⟨⟨n.minFac, (mul_comm _ _ |>.trans he).symm⟩, hn0⟩
    rw [sigma_one_apply]
    simpa [hmn.ne'] using sum_le_sum_of_subset hsub (f := id)

/- For a prime power exactly dividing `n`, its exponent and its divisor sum determine
the prime. The latter sum divides `m`, leaving at most `k * m.divisors.card` choices. -/
private lemma fibre_cover (m k : ℕ) (hm : m ≠ 0) :
    ∃ s : Finset ℕ, s.card ≤ (1 + k * m.divisors.card) ^ k ∧
      ∀ n : ℕ, n ≠ 0 → cardFactors n ≤ k → sigma 1 n ∣ m → n ∈ s := by
  classical
  induction k with
  | zero =>
    refine ⟨{1}, by simp, fun n hn hk _ => ?_⟩
    exact mem_singleton.mpr ((cardFactors_eq_zero_iff_eq_zero_or_one.mp
      (Nat.eq_zero_of_le_zero hk)).resolve_left hn)
  | succ k ih =>
    obtain ⟨s, hs, h⟩ := ih
    let F (e p : ℕ) := ∑ j ∈ range (e + 1), p ^ j
    let f (z : (ℕ × ℕ) × ℕ) := (Function.invFun (F z.1.1) z.1.2) ^ z.1.1 * z.2
    let t := (Icc 1 (k + 1) ×ˢ m.divisors) ×ˢ s
    refine ⟨insert 1 (t.image f), ?_, ?_⟩
    · let B := 1 + (k + 1) * m.divisors.card
      have hB : 1 ≤ B ^ k := one_le_pow₀ (by unfold B; omega)
      have hs' : s.card ≤ B ^ k := hs.trans (by unfold B; gcongr; omega)
      calc
        _ ≤ t.card + 1 := (card_insert_le ..).trans (Nat.add_le_add_right card_image_le _)
        _ = (k + 1) * m.divisors.card * s.card + 1 := by simp [t]
        _ ≤ (k + 1) * m.divisors.card * B ^ k + B ^ k := by gcongr
        _ = B ^ (k + 1) := by rw [pow_succ']; ring_nf; unfold B; ring
    intro n hn hk hdiv
    by_cases hn1 : n = 1
    · simp [hn1]
    let p := n.minFac
    have hp : p.Prime := Nat.minFac_prime hn1
    obtain ⟨e, a, ha, he⟩ := Nat.exists_eq_pow_mul_and_not_dvd hn p hp.ne_one
    have he0 : 0 < e := Nat.pos_of_ne_zero (by
      intro hz
      have hpn : p ∣ n := Nat.minFac_dvd n
      rw [he, hz, pow_zero, one_mul] at hpn
      exact ha hpn)
    have ha0 : a ≠ 0 := by rintro rfl; simp at ha
    have hco := (hp.coprime_iff_not_dvd.mpr ha).pow_left e
    rw [he, cardFactors_mul (pow_ne_zero e hp.ne_zero) ha0, cardFactors_apply_prime_pow hp] at hk
    rw [he, isMultiplicative_sigma.map_mul_of_coprime hco, sigma_one_apply_prime_pow hp] at hdiv
    have hi : StrictMono (F e) := by
      intro x y hxy
      exact sum_lt_sum (fun j _ => Nat.pow_le_pow_left hxy.le _)
        ⟨1, mem_range.mpr (by omega), by simpa⟩
    refine mem_insert_of_mem (mem_image.mpr ⟨((e, F e p), a), mem_product.mpr
      ⟨mem_product.mpr ⟨mem_Icc.mpr ⟨he0, by dsimp; omega⟩, Nat.mem_divisors.mpr
        ⟨dvd_of_mul_right_dvd hdiv, hm⟩⟩, h a ha0 (by omega) (dvd_of_mul_left_dvd hdiv)⟩, ?_⟩)
    simpa [f, Function.leftInverse_invFun hi.injective p] using he.symm

private lemma rate (a : ℝ) (ha : 0 < a) (k : ℕ) (B : ℝ) :
    ∀ᶠ t : ℝ in atTop, B * t ^ k ≤ exp (a * t) := by
  have hB : 0 < |B| + 1 := by positivity
  filter_upwards [(isLittleO_pow_exp_pos_mul_atTop k ha).bound (inv_pos.mpr hB),
    eventually_ge_atTop (0 : ℝ)] with t ht ht0
  rw [Real.norm_of_nonneg (by positivity : 0 ≤ t ^ k), Real.norm_of_nonneg (exp_pos _).le,
    ← div_eq_inv_mul, le_div_iff₀ hB] at ht
  exact (mul_le_mul_of_nonneg_right (by linarith [le_abs_self B] : B ≤ |B| + 1)
    (by positivity)).trans (by rw [mul_comm]; exact ht)

private lemma fibre_rate {δ : ℝ} (hδ : 0 < δ) (hd : δ ≤ 1) :
    ∀ᶠ t : ℝ in atTop, (1 + (⌊10 * log t⌋₊ : ℝ) * exp (√t)) ^ ⌊10 * log t⌋₊ ≤
      exp (δ * t) := by
  have h := (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).bound
    (show 0 < δ / 20 by positivity)
  filter_upwards [h, eventually_ge_atTop (1 : ℝ)] with t ht ht1
  have ht0 : 0 ≤ t := by linarith
  rw [Real.norm_of_nonneg (log_nonneg ht1),
    Real.norm_of_nonneg (by positivity : 0 ≤ t ^ (1 / 2 : ℝ)),
    ← Real.sqrt_eq_rpow] at ht
  let k := ⌊10 * log t⌋₊
  have hk : (k : ℝ) ≤ δ / 2 * √t := (Nat.floor_le
    (mul_nonneg (by norm_num) (log_nonneg ht1))).trans (by linarith)
  have hs := Real.sq_sqrt ht0
  have he := add_one_le_exp (√t)
  have h1 : (1 : ℝ) ≤ exp (√t) := by linarith [Real.sqrt_nonneg t]
  have hk' : (k : ℝ) ≤ √t := by nlinarith [Real.sqrt_nonneg t]
  calc
    _ ≤ (exp (2 * √t)) ^ k := by
      apply pow_le_pow_left₀ (by positivity)
      rw [two_mul, exp_add]
      nlinarith
    _ = exp (k * (2 * √t)) := (exp_nat_mul _ _).symm
    _ ≤ _ := exp_le_exp.mpr (by nlinarith [mul_le_mul_of_nonneg_right hk (sqrt_nonneg t)])

private lemma arith_rate {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ t : ℝ in atTop, ∀ m : ℕ, (m : ℝ) ≤ exp (exp (2 * t)) →
      (m : ℝ) ≤ m.totient * exp (δ * t) ∧ (sigma 1 m : ℝ) ≤ m * exp (δ * t) := by
  obtain ⟨⟨a, ha, hφ⟩, b, hσ⟩ := totient_div_gg_and_sigma_div_ll_log_log
  filter_upwards [rate δ hδ 1 (2 / a), rate δ hδ 1 (2 * |b|),
    rate δ hδ 0 4, eventually_ge_atTop (1 : ℝ)] with t ht hu hv ht1
  rw [pow_one] at ht hu
  rw [pow_zero, mul_one] at hv
  intro m hm
  by_cases hm3 : 3 ≤ m
  · have hm1 : 1 < (m : ℝ) := by exact_mod_cast (by omega : 1 < m)
    have hm0 : 0 < (m : ℝ) := by linarith
    have hl : log (log m) ≤ 2 * t :=
      (log_le_iff_le_exp (log_pos hm1)).mpr ((log_le_iff_le_exp hm0).mpr hm)
    have hl0 : 0 < log (log m) := log_pos ((lt_log_iff_exp_lt hm0).mpr
      (Real.exp_one_lt_three.trans_le (by exact_mod_cast hm3)))
    constructor
    · have h := (div_le_div_iff₀ hl0 hm0).mp (hφ m hm3)
      calc
        _ ≤ (m.totient : ℝ) * (2 / a * t) := by
          field_simp
          nlinarith [mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg (α := ℝ) m.totient)]
        _ ≤ _ := by gcongr
    · rw [mul_comm, ← div_le_iff₀ hm0]
      refine (hσ m hm3).trans (le_trans ?_ hu)
      rw [mul_comm 2, mul_assoc]
      exact mul_le_mul (le_abs_self b) hl hl0.le (abs_nonneg _)
  have hsm := sigma_le_pow_succ 1 m
  have hs : (sigma 1 m : ℝ) ≤ (m : ℝ) ^ 2 := by exact_mod_cast hsm
  interval_cases m <;> norm_num [Nat.totient_two] at hs ⊢
  · exact mul_nonneg hδ.le (by linarith)
  · have hs2 : ((sigma 1 2 : ℕ) : ℝ) ≤ 4 := by exact_mod_cast hs
    constructor <;> linarith

/-- Growth estimates at scale `x = exp t`. The lower bound extends to `x^(1+δ)` to accommodate
the divisor sum. The factor `exp (δ * t)` allows for the size of each fibre. -/
private def Profile (U : ℕ → ℤ) (r δ t : ℝ) : Prop :=
  (∀ j : ℕ, 1 ≤ j → (j : ℝ) ≤ exp t → ((U j).natAbs : ℝ) ≤ exp (r * j + t ^ 2)) ∧
    ∃ S : Finset ℕ, (S.card : ℝ) * exp (δ * t) ≤ exp t / t ∧
      ∀ j : ℕ, 1 ≤ j → (j : ℝ) ≤ exp (t + δ * t) → j ∉ S →
        exp (r * j - exp (t / 3)) ≤ ((U j).natAbs : ℝ)

private lemma profile_upper {r A : ℝ} (hr : 0 < r) (hA : 1 ≤ A) (k : ℕ)
    (U : ℕ → ℤ) (hg : ∀ n : ℕ, ((U (n + 1)).natAbs : ℝ) ≤
      A * (n + 1 : ℝ) ^ k * exp (r * n)) :
    ∀ᶠ t : ℝ in atTop, ∀ j : ℕ, 1 ≤ j → (j : ℝ) ≤ exp t →
      ((U j).natAbs : ℝ) ≤ exp (r * j + t ^ 2) := by
  filter_upwards [eventually_ge_atTop (log A), eventually_ge_atTop ((k : ℝ) + 1)]
    with t ht hu j hj hjt
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
  rw [Nat.cast_succ] at hjt ⊢
  refine (hg n).trans ?_
  calc
    _ ≤ exp t * (exp t) ^ k * exp (r * n) := by
      have hA' : A ≤ exp t := (log_le_iff_le_exp (by linarith)).mp ht
      gcongr
    _ ≤ _ := by
      rw [← exp_nat_mul, ← exp_add, ← exp_add, exp_le_exp]
      nlinarith

private lemma profile_lower {r δ C z : ℝ} (k d : ℕ)
    (hδ : 0 < δ) (hk : 4 * δ * k ≤ 1 / 4) (hC : 0 ≤ C) (hz : 0 < z) (U : ℕ → ℤ)
    (hf : ∀ H Y : ℕ, 1 ≤ H → H ^ k ≤ Y → ∀ s : Finset ℕ, (∀ n ∈ s, n < Y ∧
      ((U (n + 1)).natAbs : ℝ) < z * exp (r * n - C * (H : ℝ) ^ k)) →
      s.card * H ≤ d * Y) :
    ∀ᶠ t : ℝ in atTop, ∃ S : Finset ℕ, (S.card : ℝ) * exp (δ * t) ≤ exp t / t ∧
      ∀ j : ℕ, 1 ≤ j → (j : ℝ) ≤ exp (t + δ * t) → j ∉ S →
        exp (r * j - exp (t / 3)) ≤ ((U j).natAbs : ℝ) := by
  filter_upwards [eventually_ge_atTop (0 : ℝ), rate δ hδ 1 d, rate δ hδ 0 2,
    rate (1 / 12) (by norm_num) 0 (C + |r - log z|), eventually_gt_atTop (0 : ℝ)]
    with t ht hd h2 hc ht0
  rw [pow_one] at hd
  rw [pow_zero, mul_one] at h2 hc
  let H := ⌈exp (3 * δ * t)⌉₊
  let Y := ⌊exp (t + δ * t)⌋₊
  have hH : 1 ≤ H := Nat.one_le_ceil_iff.mpr (exp_pos _)
  have hH' : exp (3 * δ * t) ≤ (H : ℝ) := Nat.le_ceil _
  have hHk : (H : ℝ) ^ k ≤ exp (t / 4) := by
    have h' : (H : ℝ) ≤ exp (4 * δ * t) := by
      rw [show 4 * δ * t = 3 * δ * t + δ * t by ring, exp_add]
      have hle : 1 ≤ exp (3 * δ * t) := one_le_exp_iff.mpr (by positivity)
      exact (Nat.ceil_lt_add_one (exp_pos _).le).le.trans (by nlinarith)
    refine (pow_le_pow_left₀ (by positivity) h' k).trans ?_
    rw [← exp_nat_mul, exp_le_exp]
    linarith [mul_le_mul_of_nonneg_right hk ht]
  have hHY : H ^ k ≤ Y := by
    apply Nat.le_floor
    rw [Nat.cast_pow]
    exact hHk.trans (exp_le_exp.mpr (by nlinarith))
  have hlarge : C * (H : ℝ) ^ k + (r - log z) ≤ exp (t / 3) := by
    rw [show t / 3 = 1 / 12 * t + t / 4 by ring, exp_add]
    have h1 : 1 ≤ exp (t / 4) := one_le_exp_iff.mpr (by positivity)
    nlinarith [le_abs_self (r - log z), mul_le_mul_of_nonneg_right hc (exp_pos (t / 4)).le,
      le_mul_of_one_le_right (abs_nonneg (r - log z)) h1]
  let s := (range Y).filter fun n =>
    ((U (n + 1)).natAbs : ℝ) < z * exp (r * n - C * (H : ℝ) ^ k)
  refine ⟨s.image (· + 1), ?_, ?_⟩
  · have hs : (s.card : ℝ) * H ≤ d * (Y : ℝ) := by
      exact_mod_cast hf H Y hH hHY s (fun n hn =>
        ⟨mem_range.mp (mem_filter.mp hn).1, (mem_filter.mp hn).2⟩)
    rw [le_div_iff₀ ht0]
    apply le_of_mul_le_mul_right _ (exp_pos (3 * δ * t))
    calc
      _ ≤ ((s.card : ℝ) * H) * (exp (δ * t) * t) := by
        rw [show ((s.card : ℝ) * H) * (exp (δ * t) * t) =
          s.card * exp (δ * t) * t * H by ring]
        have hi : (s.image (· + 1)).card ≤ s.card := card_image_le
        exact mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (Nat.cast_le.mpr hi) (exp_pos _).le) ht) hH' (exp_pos _).le (by positivity)
      _ ≤ ((d : ℝ) * exp (t + δ * t)) * (exp (δ * t) * t) := by
        have hY : (Y : ℝ) ≤ exp (t + δ * t) := Nat.floor_le (by positivity)
        exact mul_le_mul_of_nonneg_right (hs.trans (by gcongr)) (by positivity)
      _ = (d * t) * (exp (t + δ * t) * exp (δ * t)) := by ring
      _ ≤ exp (δ * t) * (exp (t + δ * t) * exp (δ * t)) := by gcongr
      _ = _ := by rw [← exp_add, ← exp_add, ← exp_add]; congr 1; ring
  · intro j hj hjt hjS
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
    have hn : n ∉ s := fun h => hjS (mem_image_of_mem _ h)
    have hny : n < Y := Nat.le_floor hjt
    have hle : z * exp (r * n - C * (H : ℝ) ^ k) ≤ ((U (n + 1)).natAbs : ℝ) :=
      le_of_not_gt (fun e => hn (mem_filter.mpr ⟨mem_range.mpr hny, e⟩))
    refine le_trans ?_ hle
    rw [← exp_log hz, ← exp_add, exp_le_exp, Nat.cast_succ]
    linarith

private lemma recurrence_profile (E : LinearRecurrence ℤ) (U : ℕ → ℤ)
    (hU : E.IsSolution (fun n => U (n + 1))) (hr : Regular E.charPoly)
    (hpoly : ¬ ∃ P : ℚ[X], ∀ᶠ n in atTop, ((|U n| : ℤ) : ℚ) = P.eval (n : ℚ)) :
    ∃ r δ : ℝ, 0 < r ∧ 0 < δ ∧ δ ≤ 1 ∧ ∀ᶠ t in atTop, Profile U r δ t := by
  let q := E.charPoly.map (Int.castRingHom ℚ)
  let L := q.SplittingField
  let instL : NumberField L := ⟨⟩
  have hsplit : (E.charPoly.map (Int.castRingHom L)).Splits := by
    have h := SplittingField.splits q
    unfold q at h
    rw [Polynomial.map_map] at h
    convert h using 2
    ext
    simp
  obtain ⟨σ, b, c, l, hb, hbig, hc, hl, he⟩ :=
    active_root hr E.charPoly_monic U hpoly (start_list E hsplit U hU)
  let r := log ‖σ b‖
  have hr0 : 0 < r := log_pos hbig
  have hrb : ‖σ b‖ = exp r := (exp_log (by linarith : 0 < ‖σ b‖)).symm
  obtain ⟨A, hA, hg⟩ := growth σ b r hr0 hrb l _ c he (fun a ha => (hl a ha).2)
  obtain ⟨C, hC, hf⟩ := few_small hr E.charPoly_monic σ hb r hr0 hrb l hl
  let k : ℕ := 2 ^ l.length
  let δ : ℝ := 1 / (16 * (k + 1 : ℝ))
  have hδ : 0 < δ := by unfold δ; positivity
  have hδ1 : δ ≤ 1 := by unfold δ; rw [div_le_iff₀ (by positivity)]; linarith
  have hk : 4 * δ * k ≤ 1 / 4 := by
    unfold δ
    field_simp
    linarith
  have hnorm (n : ℕ) : ‖σ (U (n + 1) : L)‖ = ((U (n + 1)).natAbs : ℝ) := by simp
  have hz : 0 < ‖σ c‖ := norm_pos_iff.mpr ((_root_.map_ne_zero σ).mpr hc)
  refine ⟨r, δ, hr0, hδ, hδ1, Eventually.and (profile_upper hr0 hA l.length U ?_)
    (profile_lower (r := r) k (2 * l.length) hδ hk hC hz U ?_)⟩
  · intro n
    rw [← hnorm]
    exact hg n
  · intro H Y hH hY s hs
    apply hf _ c he H Y hH hY s
    intro n hn
    rw [hnorm]
    exact hs n hn

private lemma preimage_bound (S T : Finset ℕ) (k : ℕ) (D : ℝ) (hD : 0 ≤ D)
    (hT : ∀ n ∈ T, n ≠ 0 ∧ cardFactors n ≤ k ∧ sigma 1 n ∈ S ∧
      ((sigma 1 n).divisors.card : ℝ) ≤ D) :
    (T.card : ℝ) ≤ S.card * (1 + k * D) ^ k := by
  have hm : Set.MapsTo (sigma 1) (T : Set ℕ) (S : Set ℕ) := fun n hn => (hT n hn).2.2.1
  rw [card_eq_sum_card_fiberwise hm, Nat.cast_sum]
  rw [← nsmul_eq_mul, ← sum_const]
  refine sum_le_sum fun m _ => ?_
  rcases (T.filter fun n => sigma 1 n = m).eq_empty_or_nonempty with h | ⟨n, hn⟩
  · rw [h, card_empty, Nat.cast_zero]
    positivity
  obtain ⟨hnT, rfl⟩ := mem_filter.mp hn
  obtain ⟨s, hs, h⟩ := fibre_cover _ k (sigma_pos 1 n (hT n hnT).1).ne'
  have hsub : (T.filter fun j => sigma 1 j = sigma 1 n) ⊆ s := by
    intro j hj
    obtain ⟨hj, he⟩ := mem_filter.mp hj
    exact h j (hT j hj).1 (hT j hj).2.1 (dvd_of_eq he)
  refine le_trans (Nat.cast_le.mpr ((card_le_card hsub).trans hs)) ?_
  push_cast
  have := (hT n hnT).2.2.2
  gcongr

private lemma union_bound {S T : Finset ℕ} {a b : ℝ}
    (hS : (S.card : ℝ) ≤ a) (hT : (T.card : ℝ) ≤ b) :
    ((S ∪ T).card : ℝ) ≤ a + b := by
  refine le_trans ?_ (add_le_add hS hT)
  exact_mod_cast card_union_le S T

/- Discard indices up to `x^(3/4)` and those with least prime factor above `x^(1/4)`.
The quotient is then at least `√x`. Two further exclusions control the size of each fibre. -/
private lemma sieve_bound :
    ∃ C : ℝ, ∀ᶠ t : ℝ in atTop, ∃ T : Finset ℕ, (T.card : ℝ) ≤ C * exp t / t ∧
      ∀ n ∈ Icc 1 ⌊exp t⌋₊, n ∉ T →
        1 < n ∧ exp (t / 2) ≤ ((n / n.minFac : ℕ) : ℝ) ∧
        cardFactors n ≤ ⌊10 * log t⌋₊ ∧ ((sigma 1 n).divisors.card : ℝ) ≤ exp (√t) := by
  obtain ⟨a, ha⟩ := card_minFac_gt_le_div_log
  obtain ⟨b, hb⟩ := card_cardFactors_ge_ten_log_log_le
  obtain ⟨c, hc⟩ := card_divisors_sigma_gt_exp_sqrt_log_le
  refine ⟨1 + 4 * a + |b| + |c|, ?_⟩
  filter_upwards [eventually_ge_atTop (10 : ℝ), rate (1 / 4) (by norm_num) 1 1]
    with t ht hrate
  have ht0 : 0 < t := by linarith
  have hx : 10 ≤ exp t := by linarith [add_one_le_exp t]
  have hy : 2 ≤ exp (t / 4) := by linarith [add_one_le_exp (t / 4)]
  have hxy : exp (t / 4) ≤ exp t := exp_le_exp.mpr (by linarith)
  let I := Icc 1 ⌊exp t⌋₊
  let A := Icc 1 ⌊exp (3 * t / 4)⌋₊
  let B := I.filter fun n => exp (t / 4) < (n.minFac : ℝ)
  let F := I.filter fun n => 10 * log t ≤ (cardFactors n : ℝ)
  let G := I.filter fun n => exp (√t) < ((sigma 1 n).divisors.card : ℝ)
  have hA : (A.card : ℝ) ≤ exp t / t := by
    rw [le_div_iff₀ ht0]
    have hle : (A.card : ℝ) ≤ exp (3 * t / 4) := by
      simpa [A] using (Nat.floor_le (exp_pos (3 * t / 4)).le)
    rw [pow_one, one_mul] at hrate
    refine (mul_le_mul hle hrate ht0.le (exp_pos _).le).trans ?_
    rw [← exp_add, exp_le_exp]
    linarith
  have hB : (B.card : ℝ) ≤ 4 * a * exp t / t := by
    have h := ha _ _ hy hxy
    rw [log_exp] at h
    convert h using 1
    ring
  have weaken (d : ℝ) : d * exp t / t ^ 2 ≤ |d| * exp t / t := by
    exact div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_right (le_abs_self d) (exp_pos _).le)
      ht0 (by nlinarith)
  have hF : (F.card : ℝ) ≤ |b| * exp t / t := by
    have h := hb _ hx
    rw [log_exp] at h
    exact h.trans (weaken b)
  have hG : (G.card : ℝ) ≤ |c| * exp t / t := by
    have h := hc _ hx
    rw [log_exp] at h
    exact h.trans (weaken c)
  refine ⟨A ∪ B ∪ F ∪ G, (union_bound (union_bound (union_bound hA hB) hF) hG).trans
    (by apply le_of_eq; ring), ?_⟩
  intro n hn h
  simp only [mem_union, not_or] at h
  obtain ⟨⟨⟨hnA, hnB⟩, hnF⟩, hnG⟩ := h
  have hn' : exp (3 * t / 4) < (n : ℝ) := by
    contrapose! hnA
    exact mem_Icc.mpr ⟨(mem_Icc.mp hn).1, Nat.le_floor hnA⟩
  have hmin : (n.minFac : ℝ) ≤ exp (t / 4) :=
    le_of_not_gt (fun he => hnB (mem_filter.mpr ⟨hn, he⟩))
  refine ⟨?_, ?_, Nat.le_floor (le_of_not_ge (fun he => hnF (mem_filter.mpr ⟨hn, he⟩))),
    le_of_not_gt (fun he => hnG (mem_filter.mpr ⟨hn, he⟩))⟩
  · exact_mod_cast (one_le_exp_iff.mpr (by positivity : 0 ≤ 3 * t / 4)).trans_lt hn'
  · apply le_of_mul_le_mul_left _ (exp_pos (t / 4))
    calc
      _ = exp (3 * t / 4) := by rw [← exp_add]; congr 1; ring
      _ ≤ (n : ℝ) := hn'.le
      _ = (n.minFac : ℝ) * ((n / n.minFac : ℕ) : ℝ) := by
        exact_mod_cast (Nat.mul_div_cancel' (Nat.minFac_dvd n)).symm
      _ ≤ _ := by gcongr

private lemma avoid_small {δ : ℝ} (hδ : 0 < δ) (hd : δ ≤ 1) :
    ∃ C : ℝ, ∀ᶠ t : ℝ in atTop, ∀ S : Finset ℕ, (S.card : ℝ) * exp (δ * t) ≤ exp t / t →
      ∃ T : Finset ℕ, (T.card : ℝ) ≤ C * exp t / t ∧
        ∀ n ∈ Icc 1 ⌊exp t⌋₊, n ∉ T →
          1 < n ∧ exp (t / 2) ≤ ((n / n.minFac : ℕ) : ℝ) ∧ n ∉ S ∧ sigma 1 n ∉ S := by
  obtain ⟨C, hC⟩ := sieve_bound
  refine ⟨C + 2, ?_⟩
  filter_upwards [hC, fibre_rate hδ hd, eventually_ge_atTop (0 : ℝ)] with t ht hf ht0 S hS
  obtain ⟨A, hA, ha⟩ := ht
  let B := (Icc 1 ⌊exp t⌋₊).filter fun n => n ∉ A ∧ sigma 1 n ∈ S
  have hB : (B.card : ℝ) ≤ exp t / t := by
    refine le_trans (preimage_bound S B ⌊10 * log t⌋₊ (exp (√t)) (exp_pos _).le ?_)
      ((mul_le_mul_of_nonneg_left hf (Nat.cast_nonneg _)).trans hS)
    intro n hn
    obtain ⟨hin, hnA, hnS⟩ := mem_filter.mp hn
    obtain ⟨hn1, _, hk, hdv⟩ := ha n hin hnA
    exact ⟨by omega, hk, hnS, hdv⟩
  have hS' : (S.card : ℝ) ≤ exp t / t :=
    (le_mul_of_one_le_right (Nat.cast_nonneg _) (one_le_exp_iff.mpr
      (mul_nonneg hδ.le ht0))).trans hS
  refine ⟨A ∪ S ∪ B, (union_bound (union_bound hA hS') hB).trans (by apply le_of_eq; ring), ?_⟩
  intro n hn h
  simp only [mem_union, not_or] at h
  obtain ⟨⟨hnA, hnS⟩, hnB⟩ := h
  obtain ⟨hn1, hgap, _⟩ := ha n hn hnA
  exact ⟨hn1, hgap, hnS, fun he => hnB (mem_filter.mpr ⟨hn, hnA, he⟩)⟩

private lemma error_bounds {r : ℝ} (hr : 0 < r) (δ : ℝ) :
    ∀ᶠ t : ℝ in atTop, t ^ 2 + δ * t + exp (t / 3) ≤ r * exp (t / 2) ∧
      r * exp t + t ^ 2 ≤ exp (2 * t) := by
  filter_upwards [rate (1 / 3) (by norm_num) 2 1, rate (1 / 3) (by norm_num) 1 δ,
    rate (1 / 6) (by norm_num) 0 (3 / r), eventually_ge_atTop (0 : ℝ),
    eventually_ge_atTop r] with t hs hd hq ht hr'
  rw [one_mul, show (1 : ℝ) / 3 * t = t / 3 by ring] at hs
  rw [pow_one, show (1 : ℝ) / 3 * t = t / 3 by ring] at hd
  rw [pow_zero, mul_one, div_le_iff₀ hr] at hq
  constructor
  · calc
      _ ≤ 3 * exp (t / 3) := by linarith
      _ ≤ exp (1 / 6 * t) * r * exp (t / 3) := by gcongr
      _ = _ := by
        rw [mul_comm _ r, mul_assoc, ← exp_add, show (1 : ℝ) / 6 * t + t / 3 = t / 2 by ring]
  · have hle := hs.trans (exp_le_exp.mpr (show t / 3 ≤ t by linarith))
    rw [two_mul, exp_add]
    nlinarith [add_one_le_exp t, exp_pos t]

private lemma good_indices (U : ℕ → ℤ) {r δ : ℝ}
    (hr : 0 < r) (hδ : 0 < δ) (hd : δ ≤ 1) (hp : ∀ᶠ t in atTop, Profile U r δ t) :
    ∃ C : ℝ, ∀ᶠ t : ℝ in atTop, ∃ T : Finset ℕ, (T.card : ℝ) ≤ C * exp t / t ∧
      ∀ n ∈ Icc 1 ⌊exp t⌋₊, n ∉ T →
        (U n.totient).natAbs ≤ (U n).natAbs.totient ∧
        sigma 1 (U n).natAbs ≤ (U (sigma 1 n)).natAbs := by
  obtain ⟨C, hC⟩ := avoid_small hδ hd
  refine ⟨C, ?_⟩
  filter_upwards [hp, hC, error_bounds hr δ, arith_rate hδ, eventually_ge_atTop (0 : ℝ)]
    with t hprof havoid herr har ht
  obtain ⟨hu, S, hS, hl⟩ := hprof
  obtain ⟨T, hT, hgood⟩ := havoid S hS
  refine ⟨T, hT, ?_⟩
  intro n hn hnT
  obtain ⟨hn1, hgap, hnS, hσS⟩ := hgood n hn hnT
  have hn0 : n ≠ 0 := by omega
  have hnx : (n : ℝ) ≤ exp t :=
    (Nat.cast_le.mpr (mem_Icc.mp hn).2).trans (Nat.floor_le (exp_pos _).le)
  have hUn := hu n hn1.le hnx
  have hUn' : ((U n).natAbs : ℝ) ≤ exp (exp (2 * t)) := by
    refine hUn.trans (exp_le_exp.mpr (le_trans ?_ herr.2))
    gcongr
  obtain ⟨hφ, hσ⟩ := har _ hUn'
  have hσx : (sigma 1 n : ℝ) ≤ exp (t + δ * t) := by
    have hn' := hnx.trans (exp_le_exp.mpr (show t ≤ exp (2 * t) by
      linarith [add_one_le_exp (2 * t)]))
    rw [exp_add]
    exact (har n hn').2.trans (by gcongr)
  have hnx' : (n : ℝ) ≤ exp (t + δ * t) :=
    hnx.trans (exp_le_exp.mpr (le_add_of_nonneg_right (by positivity)))
  obtain ⟨h₁, h₂⟩ := gaps n hn1.ne' hn0
  have h₁' : (n.totient : ℝ) + exp (t / 2) ≤ n :=
    (add_le_add le_rfl hgap).trans (by exact_mod_cast h₁)
  have h₂' : (n : ℝ) + exp (t / 2) ≤ sigma 1 n :=
    (add_le_add le_rfl hgap).trans (by exact_mod_cast h₂)
  have compare (i j : ℕ) (hij : (i : ℝ) + exp (t / 2) ≤ j)
      (hi : 1 ≤ i) (hix : (i : ℝ) ≤ exp t)
      (hj : 1 ≤ j) (hjx : (j : ℝ) ≤ exp (t + δ * t)) (hjS : j ∉ S) :
      ((U i).natAbs : ℝ) * exp (δ * t) ≤ ((U j).natAbs : ℝ) := by
    refine (mul_le_mul_of_nonneg_right (hu i hi hix) (exp_pos _).le).trans
      (le_trans ?_ (hl j hj hjx hjS))
    rw [← exp_add, exp_le_exp]
    linarith only [herr.1, mul_le_mul_of_nonneg_left hij hr.le]
  constructor
  · have h := compare _ _ h₁' (Nat.totient_pos.mpr (by omega))
      ((Nat.cast_le.mpr (Nat.totient_le n)).trans hnx) hn1.le hnx' hnS
    exact_mod_cast le_of_mul_le_mul_right (h.trans hφ) (exp_pos _)
  · exact_mod_cast hσ.trans (compare _ _ h₂' hn1.le hnx (sigma_pos 1 n hn0) hσx hσS)

end

@[expose] public section

/-- **Euler's function and the sum of divisors along a linear recurrence.** Let
$(U_n)_{n \ge 1}$ be a sequence of integers satisfying
$U_{m+k} = c_0 U_m + c_1 U_{m+1} + \dots + c_{k-1} U_{m+k-1}$ for all $m \ge 1$, with integer
coefficients $c_i$, where the order $k$ of this recurrence is minimal among all linear recurrences
with integer coefficients satisfied by $(U_n)_{n \ge 1}$. Suppose the recurrence is nondegenerate:
no complex root of its characteristic polynomial $X^k - c_{k-1} X^{k-1} - \dots - c_0$ is $0$, and
no quotient of two distinct complex roots is a root of unity. Suppose also that there is no
polynomial $P$ with rational coefficients such that $|U_n| = P(n)$ for all sufficiently large $n$.
Let $\varphi$ be Euler's totient function and $\sigma(m)$ the sum of the positive divisors of $m$,
with $\varphi(0) = \sigma(0) = 0$. Then there are real constants $x_0$ and $C$ such that for every
real $x \ge x_0$, the number of integers $1 \le n \le x$ with $\varphi(|U_n|) < |U_{\varphi(n)}|$
is at most $C x / \log x$, and the number of integers $1 \le n \le x$ with
$|U_{\sigma(n)}| < \sigma(|U_n|)$ is at most $C x / \log x$.

Source: Florian Luca and Makoko Campbell Manape, *On the Euler Function of Linearly Recurrence
Sequences*, Fibonacci Quarterly 62 (2024), Article 62-4/luca09162024rev2,
Theorem 1 (`fq-2024-luca09162024rev2-thm-1`). -/
public theorem card_totient_sigma_inequality_fails_le_div_log (E : LinearRecurrence ℤ)
    (U : ℕ → ℤ) (hU : E.IsSolution (fun n => U (n + 1)))
    (hmin : ∀ E' : LinearRecurrence ℤ, E'.IsSolution (fun n => U (n + 1)) → E.order ≤ E'.order)
    (hnd : ∀ α β : ℂ, (E.charPoly.map (Int.castRingHom ℂ)).IsRoot α →
      (E.charPoly.map (Int.castRingHom ℂ)).IsRoot β →
      α ≠ 0 ∧ (α ≠ β → ∀ m : ℕ, 0 < m → (α / β) ^ m ≠ 1))
    (hpoly : ¬ ∃ P : Polynomial ℚ, ∀ᶠ n in atTop, ((|U n| : ℤ) : ℚ) = P.eval (n : ℚ)) :
    ∃ x₀ C : ℝ, ∀ x : ℝ, x₀ ≤ x →
      ((Finset.Icc 1 ⌊x⌋₊).filter (fun n =>
          ((Nat.totient (U n).natAbs : ℕ) : ℤ) < |U (Nat.totient n)|)).card ≤
          C * x / Real.log x ∧
        ((Finset.Icc 1 ⌊x⌋₊).filter (fun n =>
          |U (ArithmeticFunction.sigma 1 n)| <
            ((ArithmeticFunction.sigma 1 (U n).natAbs : ℕ) : ℤ))).card ≤
          C * x / Real.log x
    := by
  -- The shortest annihilating list in `active_root` suffices even for a nonminimal recurrence.
  have _ := hmin
  obtain ⟨r, δ, hr, hδ, hd, hp⟩ := recurrence_profile E U hU hnd hpoly
  obtain ⟨C, hC⟩ := good_indices U hr hδ hd hp
  obtain ⟨x₀, hx₀⟩ := eventually_atTop.mp
    ((tendsto_log_atTop.eventually hC).and (eventually_gt_atTop (0 : ℝ)))
  refine ⟨x₀, C, fun x hx => ?_⟩
  obtain ⟨⟨T, hT, h⟩, hx0⟩ := hx₀ x hx
  rw [exp_log hx0] at hT h
  constructor
  · refine le_trans (Nat.cast_le.mpr (card_le_card ?_)) hT
    intro n hn
    obtain ⟨hi, he⟩ := mem_filter.mp hn
    by_contra hnT
    rw [← Int.natCast_natAbs] at he
    exact he.not_ge (by exact_mod_cast (h n hi hnT).1)
  · refine le_trans (Nat.cast_le.mpr (card_le_card ?_)) hT
    intro n hn
    obtain ⟨hi, he⟩ := mem_filter.mp hn
    by_contra hnT
    rw [← Int.natCast_natAbs] at he
    exact he.not_ge (by exact_mod_cast (h n hi hnT).2)

end

end MetaMathlibExt
