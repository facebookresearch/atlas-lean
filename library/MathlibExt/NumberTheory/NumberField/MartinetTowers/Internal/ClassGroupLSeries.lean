/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.FieldTheory.Galois.Basic
public import Mathlib.NumberTheory.NumberField.InfinitePlace.TotallyRealComplex
public import Mathlib.RingTheory.DedekindDomain.AdicValuation
public import Mathlib.RingTheory.Unramified.Locus
public import Mathlib.NumberTheory.NumberField.ClassNumber
public import Mathlib.NumberTheory.NumberField.Units.DirichletTheorem
public import Mathlib.NumberTheory.RamificationInertia.Galois
public import Mathlib.NumberTheory.RamificationInertia.Unramified
public import Mathlib.RingTheory.DedekindDomain.AdicValuation.Ramification
public import Mathlib.RingTheory.DedekindDomain.Factorization
public import Mathlib.RingTheory.DedekindDomain.SelmerGroup
public import Mathlib.RingTheory.Norm.Transitivity
public import Mathlib.Tactic.LinearCombination

public import MathlibExt.NumberTheory.NumberField.MartinetTowers.Internal.NormCriterion
public import Mathlib.NumberTheory.NumberField.DedekindZeta
public import Mathlib.Analysis.Normed.Group.Tannery
public import Mathlib.NumberTheory.RamificationInertia.Inertia
public import Mathlib.Algebra.Module.ZMod

/-!
# Inert primes and class group characters

Internal module for `MathlibExt.NumberTheory.NumberField.MartinetTotallyRealTowers`. It proves
`firstAll`: for an unramified quadratic extension `E / K` of totally real number fields, units
supported on a suitable finite set of primes separate at least half of the parity patterns at the
inert primes of that set.
-/

public section

namespace MathlibExt.NumberTheory.MartinetTotallyRealTowers.Internal.SUnits

noncomputable section

open NumberField IsDedekindDomain Finset
open NumberField.QuadraticTower.Internal (PrimeAt ord)
open scoped Classical NumberField
variable {K E : Type} [Field K] [Field E] [NumberField K] [NumberField E] [Algebra K E]

private abbrev Ids (K : Type) [Field K] [NumberField K] := ↥(nonZeroDivisors (Ideal (𝓞 K)))
private def mult (P : PrimeAt K) (I : Ids K) := multiplicity P.asIdeal I.val
private theorem mult_mul (P : PrimeAt K) (I J : Ids K) : mult P (I * J) = mult P I + mult P J :=
  multiplicity_mul P.prime (FiniteMultiplicity.of_prime_left P.prime (nonZeroDivisors.ne_zero
      (I * J).prop))
private theorem mult_one (P : PrimeAt K) : mult P 1 = 0 :=
  multiplicity_eq_zero_of_not_dvd (fun h => P.prime.not_unit (isUnit_of_dvd_one h))

private def admissible (K E : Type) [Field K] [Field E] [NumberField K] [NumberField E]
    [Algebra K E] :
    Submonoid (Ids K) where
  carrier := {I | ∀ P, Inert E P → Even (mult P I)}
  one_mem' := by intro P _; rw [mult_one]; exact ⟨0, rfl⟩
  mul_mem' := by intro I J hi hj P hp; rw [mult_mul]; exact (hi P hp).add (hj P hp)

private def good (K E : Type) [Field K] [Field E] [NumberField K] [NumberField E] [Algebra K E] :
    Subgroup (ClassGroup (𝓞 K)) where
  __ := (admissible K E).map ClassGroup.mk0
  inv_mem' := by
    intro x hx
    have he : x⁻¹ = x ^ (Nat.card (ClassGroup (𝓞 K)) - 1) := by
      apply mul_left_cancel (a := x)
      rw [mul_inv_cancel, ← pow_succ', Nat.sub_add_cancel Nat.card_pos]
      exact pow_card_eq_one'.symm
    rw [he]; exact Submonoid.pow_mem _ hx _

private def IndexBound (K E : Type) [Field K] [Field E] [NumberField K] [NumberField E]
    [Algebra K E] :=
  Nat.card (ClassGroup (𝓞 K) ⧸ good K E) ≤ 2

private def pId (P : PrimeAt K) : Ids K := ⟨P.asIdeal, mem_nonZeroDivisors_of_ne_zero P.ne_bot⟩
private theorem at_p (P Q : PrimeAt K) : mult P (pId Q) = if P = Q then 1 else 0 := by
  split
  · subst Q; exact multiplicity_self (FiniteMultiplicity.of_prime_left P.prime P.ne_bot)
  · rename_i hn
    apply multiplicity_eq_zero_of_not_dvd
    exact fun h => hn (HeightOneSpectrum.ext (Q.isMaximal.eq_of_le P.isPrime.ne_top
        (Ideal.dvd_iff_le.mp h)).symm)

private def squarefree (U : Finset (PrimeAt K)) : Ids K := ∏ P ∈ U, pId P
private theorem at_squarefree (P : PrimeAt K) (U : Finset (PrimeAt K)) :
    mult P (squarefree U) = if P ∈ U then 1 else 0 := by
  unfold squarefree
  induction U using Finset.induction_on with
  | empty => simp [mult_one]
  | @insert Q S h ih =>
    rw [prod_insert h, mult_mul, at_p, ih]
    by_cases he : P = Q
    · subst Q; simp [h]
    simp [he]

private theorem gen (I : Ids K) (h : ClassGroup.mk0 I = 1) :
    ∃ x : Kˣ, ∀ P, ord P x = mult P I := by
  have hp := (ClassGroup.mk0_eq_one_iff I.prop).mp h
  let a := Submodule.IsPrincipal.generator I.val
  have he : Ideal.span {a} = I.val := Submodule.IsPrincipal.span_singleton_generator _
  have ha : a ≠ 0 := by
    intro e; rw [e, Ideal.span_singleton_eq_bot.mpr rfl] at he
    exact nonZeroDivisors.ne_zero I.prop he.symm
  let x := Units.mk0 (a : K) (by exact fun h => ha (Subtype.ext h))
  refine ⟨x, fun P => ?_⟩
  have hv : WithZero.exp (-ord P x) = P.intValuation a := by
    rw [ord_eq_valuationOfNeZero, neg_neg, ← HeightOneSpectrum.valuation_of_algebraMap (K := K)]
    exact P.valuationOfNeZero_eq x
  rw [HeightOneSpectrum.intValuation_eq_exp_neg_multiplicity P ha, he, WithZero.exp_inj,
      neg_inj] at hv
  exact hv

private theorem bounded {B : Type} [Finite B] (f : B → Ids K) :
    ∃ U : Finset (PrimeAt K), ∀ P ∉ U, ∀ i, mult P (f i) = 0 := by
  have hf := Set.finite_iUnion fun i => Ideal.finite_factors (nonZeroDivisors.ne_zero (f i).prop)
  exact ⟨hf.toFinset, fun P hp i => multiplicity_eq_zero_of_not_dvd
    (fun h => hp (hf.mem_toFinset.mpr (Set.mem_iUnion.mpr ⟨i, h⟩)))⟩

private theorem first_of_index (hi : IndexBound K E) : First K E := by
  intro R
  let N := good K E
  let G := ClassGroup (𝓞 K) ⧸ N
  let _ := Fintype.ofFinite G
  let q := QuotientGroup.mk' N
  have hc : Fintype.card G ≤ 2 := by rw [← Nat.card_eq_fintype_card]; exact hi
  choose r hr using fun c : ClassGroup (𝓞 K) => ClassGroup.mk0_surjective c
  have ht (c : N) : ∃ I ∈ admissible K E, ClassGroup.mk0 I = c.val := c.prop
  choose t ht htm using ht
  obtain ⟨U, hU⟩ := bounded r
  obtain ⟨V, hV⟩ := bounded t
  let S := R ∪ U ∪ V
  let W := S.filter (Inert E)
  let f (A : Finset (PrimeAt K)) := q (ClassGroup.mk0 (squarefree A))
  obtain ⟨c, _, hc'⟩ : ∃ c ∈ (univ : Finset G), W.powerset.card ≤ Fintype.card G *
      (W.powerset.filter (fun A => f A = c)).card := by
    by_contra! h
    have hl := sum_lt_sum_of_nonempty (univ_nonempty (α := G)) h
    rw [← mul_sum, sum_card_fiberwise_eq_card_filter, sum_const, card_univ, smul_eq_mul] at hl
    simp at hl
  let X := W.powerset.filter (fun A => f A = c)
  let e := (Fintype.equivFin X).symm
  let B := c.out⁻¹
  have hq : q B = c⁻¹ := by rw [show B = c.out⁻¹ from rfl, map_inv]; exact congrArg Inv.inv (Quotient.out_eq c)
  let l (i : Fin (Fintype.card X)) := (e i).val
  let J (i) := squarefree (l i) * r B
  have hj (i) : (ClassGroup.mk0 (J i))⁻¹ ∈ N := by
    apply N.inv_mem
    apply (QuotientGroup.eq_one_iff _).mp
    change q (ClassGroup.mk0 (squarefree (l i) * r B)) = 1
    rw [map_mul, map_mul, hr, hq,
        show q (ClassGroup.mk0 (squarefree (l i))) = c from (mem_filter.mp (e i).prop).2,
      mul_inv_cancel]
  let k i : N := ⟨_, hj i⟩
  have hgen (i) : ClassGroup.mk0 (J i * t (k i)) = 1 := by
    rw [map_mul, htm]; exact mul_inv_cancel _
  choose x hx using fun i => gen _ (hgen i)
  have hv (i P) : ord P (x i) = (if P ∈ l i then 1 else 0) + (mult P (r B) : ℤ) + mult P (t
      (k i)) := by
    rw [hx, mult_mul, show J i = _ from rfl, mult_mul, at_squarefree]; push_cast; rfl
  have hl i : l i ⊆ W := mem_powerset.mp (mem_filter.mp (e i).prop).1
  refine ⟨S, by unfold S; exact (subset_union_left).trans subset_union_left, _, x, ?_, ?_, ?_⟩
  · rw [Fintype.card_coe]
    rw [card_powerset] at hc'
    exact hc'.trans (Nat.mul_le_mul_right _ hc)
  · intro i P hp
    have h : P ∉ l i := fun h => hp (mem_filter.mp (hl i h)).1
    rw [hv, ite_eq_right h,
        hU _
            (by intro h; exact hp (by simp [S, h])) _, hV _ (by intro h; exact hp (by simp [S, h])) _]
    norm_num
  · intro i j he
    apply e.injective
    apply Subtype.ext
    change l i = l j
    ext P
    by_cases h : Inert E P
    · obtain ⟨z, hz⟩ := he P h
      have e' : ord P (x i / x j) = ord P (x i) - ord P (x j) :=
          by simp [ord_eq_valuationOfNeZero, sub_eq_add_neg, div_eq_mul_inv, add_comm]
      rw [e', hv, hv] at hz
      obtain ⟨v, hv⟩ := (Int.even_natCast _).mpr (ht (k i) P h)
      obtain ⟨w, hw⟩ := (Int.even_natCast _).mpr (ht (k j) P h)
      split at hz <;> split at hz <;> first | tauto | omega
    · exact iff_of_false (fun he => h (mem_filter.mp (hl i he)).2) (fun he => h (mem_filter.mp
        (hl j he)).2)
open Filter Topology
private def weight (s : ℝ) (I : Ids K) := (Ideal.absNorm I.val : ℝ) ^ (-s)
private def Z (K : Type) [Field K] [NumberField K] (s : ℝ) := ∑' I : Ids K, weight s I
private theorem w_one (s : ℝ) : weight s (1 : Ids K) = 1 := by
  change (Ideal.absNorm (1 : Ideal (𝓞 K)) : ℝ) ^ (-s) = 1
  simp
private theorem w_pos (s : ℝ) (I : Ids K) : 0 < weight s I :=
  Real.rpow_pos_of_pos (by exact_mod_cast Ideal.absNorm_pos_of_nonZeroDivisors I) _
private theorem w_mul (s : ℝ) (I J : Ids K) : weight s (I * J) = weight s I * weight s J := by
  simp only [weight, Submonoid.coe_mul, map_mul, Nat.cast_mul]
  exact Real.mul_rpow (by positivity) (by positivity)

private theorem by_norm (K : Type) [Field K] [NumberField K] (s : ℝ) (n : ℕ) :
    (↑(∑' I : {J : Ids K // Ideal.absNorm J.val = n}, weight s I.val) : ℂ) =
      LSeries.term (fun k => (Nat.card {I : Ideal (𝓞 K) // Ideal.absNorm I = k} : ℂ)) s n := by
  rw [LSeries.term_def]
  by_cases hn : n = 0
  · subst n
    have : IsEmpty {J : Ids K // Ideal.absNorm J.val = 0} :=
      ⟨fun J => (Ideal.absNorm_pos_of_nonZeroDivisors J.val).ne' J.prop⟩
    simp
  rw [ite_eq_right hn]
  have hI : Finite {J : Ideal (𝓞 K) // Ideal.absNorm J = n} :=
    Ring.HasFiniteQuotients.finite_absNorm_eq n
  let e : {J : Ids K // Ideal.absNorm J.val = n} ≃ {I : Ideal (𝓞 K) // Ideal.absNorm I = n} := {
    toFun := fun x => ⟨x.val.val, x.prop⟩
    invFun := fun x => ⟨⟨x.val, mem_nonZeroDivisors_of_ne_zero (by
      intro h; have he := x.prop; rw [h, map_zero] at he; exact hn he.symm)⟩, x.prop⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl }
  have _ := Finite.of_injective _ e.injective
  simp only [weight, show ∀ I : {J : Ids K // Ideal.absNorm J.val = n},
      Ideal.absNorm I.val.val = n from
    fun I => I.prop, tsum_const, nsmul_eq_mul, Nat.card_congr e, Real.rpow_neg (Nat.cast_nonneg n),
    Complex.ofReal_mul, Complex.ofReal_natCast, Complex.ofReal_inv, Complex.ofReal_cpow
        (Nat.cast_nonneg n),
    div_eq_mul_inv]

private theorem zsum (K : Type) [Field K] [NumberField K] {s : ℝ} (h : dedekindZeta K s ≠ 0) :
    Summable (weight (K := K) s) ∧ (Z K s : ℂ) = dedekindZeta K s := by
  let f := fun I : Ids K => Ideal.absNorm I.val
  let e := Equiv.sigmaFiberEquiv f
  let a := fun n => ∑' I : {J // f J = n}, weight s I.val
  have hz : dedekindZeta K s = (↑(∑' n, a n) : ℂ) := by
    rw [Complex.ofReal_tsum]; unfold dedekindZeta LSeries
    exact tsum_congr fun n => (by_norm K s n).symm
  have ha : Summable a := by
    by_contra hn
    rw [hz, tsum_eq_zero_of_not_summable hn, Complex.ofReal_zero] at h
    exact h rfl
  have hi (n) : Finite {J // f J = n} := by
    have _ : Finite {J : Ideal (𝓞 K) // Ideal.absNorm J = n} :=
        Ring.HasFiniteQuotients.finite_absNorm_eq n
    exact Finite.of_injective
      (fun I : {J // f J = n} => (⟨I.val.val, I.prop⟩ : {J : Ideal (𝓞 K) // Ideal.absNorm J = n}))
      (fun i j hij => Subtype.ext (Subtype.ext (congrArg (fun x : {J : Ideal
          (𝓞 K) // Ideal.absNorm J = n} => x.val) hij)))
      (α := {J // f J = n}) (β := {J : Ideal (𝓞 K) // Ideal.absNorm J = n})
  have he : Summable (weight s ∘ e) := (summable_sigma_of_nonneg
    (fun i => (w_pos s (e i)).le)).mpr ⟨fun n => by have _ := hi n; exact Summable.of_finite, ha⟩
  refine ⟨e.summable_iff.mp he, ?_⟩
  rw [hz, Z, ← e.tsum_eq]
  exact congrArg Complex.ofReal he.tsum_sigma

private theorem pole (K : Type) [Field K] [NumberField K] :
    (∀ᶠ s : ℝ in 𝓝[>] 1, Summable (weight (K := K) s)) ∧
    Tendsto (fun s : ℝ => (s - 1) * Z K s) (𝓝[>] 1) (𝓝 (dedekindZeta_residue K)) := by
  have h := tendsto_sub_one_mul_dedekindZeta_nhdsGT K
  have he : ∀ᶠ s : ℝ in 𝓝[>] 1, dedekindZeta K s ≠ 0 := by
    filter_upwards [h.eventually_ne (show (dedekindZeta_residue K : ℂ) ≠ 0 by
      exact_mod_cast dedekindZeta_residue_ne_zero K)] with s hs
    exact right_ne_zero_of_mul hs
  refine ⟨he.mono fun _ hs => (zsum K hs).1, ?_⟩
  have hh := Complex.continuous_re.continuousAt.tendsto.comp h
  rw [Complex.ofReal_re] at hh
  apply hh.congr'
  filter_upwards [he] with s hs
  simp [Function.comp_apply, ← (zsum K hs).2, Complex.mul_re]

private def away (S : Finset (PrimeAt K)) (I : Ids K) := ∀ P ∈ S, ¬ P.asIdeal ∣ I.val
private def mask (f : Ids K → ℝ) (S : Finset (PrimeAt K)) (I : Ids K) := if away S I then f I else 0
private theorem mask_sum {f : Ids K → ℝ} (hf : Summable f) (S : Finset (PrimeAt K)) : Summable
    (mask f S) := by
  exact Summable.of_norm_bounded hf.norm (fun i => by unfold mask; split <;> simp)

private theorem mask_formula {f : Ids K → ℝ} (hf : Summable f) (hm : ∀ x y, f (x * y) = f x * f y)
    (S : Finset (PrimeAt K)) : (∑' I, mask f S I) = (∏ P ∈ S, (1 - f (pId P))) * (∑' I, f I) := by
  induction S using Finset.induction_on with
  | empty => simp [mask, away]
  | @insert P S hn ih =>
    let p := pId P
    let d (I) := mask f S I - mask f (insert P S) I
    have inj : Function.Injective (fun I : Ids K => p * I) := fun _ _ h => mul_left_cancel h
    have sup : Function.support d ⊆ Set.range (fun I => p * I) := by
      intro I hI
      by_cases hp : P.asIdeal ∣ I.val
      · obtain ⟨J, hj⟩ := hp
        have hj' : J ≠ 0 := fun h => nonZeroDivisors.ne_zero I.prop (by rw [hj, h, mul_zero])
        exact ⟨⟨J, mem_nonZeroDivisors_of_ne_zero hj'⟩, Subtype.ext hj.symm⟩
      · exfalso
        apply hI
        have h : away (insert P S) I ↔ away S I := by simp [away, hp]
        unfold d mask
        by_cases h' : away S I
        · rw [ite_eq_left h', ite_eq_left (h.mpr h'), sub_self]
        · rw [ite_eq_right h', ite_eq_right (mt h.mp h'), sub_self]
    have he (I : Ids K) : d (p * I) = f p * mask f S I := by
      have hp : ¬away (insert P S) (p * I) := fun h => h P (mem_insert_self _ _) (dvd_mul_right _ _)
      have hh : away S (p * I) ↔ away S I := by
        refine forall_congr' fun Q => forall_congr' fun h => ?_
        have hQ : ¬Q.asIdeal ∣ P.asIdeal := fun e => hn ((HeightOneSpectrum.ext
          (P.isMaximal.eq_of_le Q.isPrime.ne_top (Ideal.dvd_iff_le.mp e))).symm ▸ h)
        change ¬Q.asIdeal ∣ P.asIdeal * I.val ↔ _
        rw [Q.prime.dvd_mul, or_iff_right hQ]
      simp only [d, mask, ite_eq_right hp, sub_zero, hh, hm]; split <;> simp
    have eq := inj.tsum_eq sup
    simp_rw [he] at eq
    have hd : (∑' I, d I) = (∑' I, mask f S I) - ∑' I, mask f (insert P S) I :=
      (mask_sum hf S).tsum_sub (mask_sum hf (insert P S))
    rw [(mask_sum hf S).tsum_mul_left, hd, ih] at eq
    rw [prod_insert hn]; unfold p at eq; linarith

private theorem euler {f : Ids K → ℝ} (hf : Summable f) (hm : ∀ x y, f (x * y) = f x * f y)
    (h1 : f 1 = 1) : Tendsto (fun S : Finset (PrimeAt K) =>
      (∏ P ∈ S, (1 - f (pId P))) * (∑' I, f I)) atTop (𝓝 1) := by
  simp_rw [← mask_formula hf hm]
  have hp (I : Ids K) : Tendsto (fun S => mask f S I) atTop (𝓝 (if I = 1 then (1 : ℝ) else 0)) := by
    by_cases hi : I = 1
    · subst I
      have ne (P : PrimeAt K) : ¬P.asIdeal ∣ (1 : Ids K).val := fun h => P.prime.not_isUnit
          (isUnit_of_dvd_one h)
      have hw (S) : away S (1 : Ids K) := fun P _ => ne P
      simp only [mask, ite_eq_left (hw _), ite_eq_left rfl, h1]; exact tendsto_const_nhds
    obtain ⟨P, hP,
        h⟩ := Ideal.exists_le_maximal I.val (fun e => hi (Subtype.ext (by simpa using e)))
    let Q : PrimeAt K := ⟨P, hP.isPrime, Ideal.IsMaximal.ne_bot_of_isIntegral_int P⟩
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop ({Q} : Finset (PrimeAt K))] with S hs
    have hn : ¬away S I := fun e => e Q (hs (mem_singleton_self _)) (Ideal.dvd_iff_le.mpr h)
    simp [mask, hn, hi]
  simpa using tendsto_tsum_of_dominated_convergence hf.norm hp
    (Eventually.of_forall fun S I => by unfold mask; split <;> simp)
private abbrev Char (K : Type) [Field K] [NumberField K] := ClassGroup (𝓞 K) →* ℝ
private def Ok (E : Type) [Field E] [NumberField E] [Algebra K E] (f : Char K) :=
  (∀ c, f c = 1 ∨ f c = -1) ∧ ∀ c ∈ good K E, f c = 1
private def twist (f : Char K) (s : ℝ) (I : Ids K) := f (ClassGroup.mk0 I) * weight s I
private def Lval (f : Char K) (s : ℝ) := ∑' I : Ids K, twist f s I
private def partprod (f : Char K) (s : ℝ) (S : Finset (PrimeAt K)) :=
  ∏ P ∈ S, (1 - twist f s (pId P))
private theorem trivialL (K : Type) [Field K] [NumberField K] (s : ℝ) :
    Lval (1 : Char K) s = Z K s := by simp [Lval, twist, Z]

private theorem euler_twist {s : ℝ} (h : Summable (weight (K := K) s)) (f : Char K)
    (hf : ∀ c, f c = 1 ∨ f c = -1) :
    Tendsto (fun S => partprod f s S * Lval f s) atTop (𝓝 1) := by
  apply euler (f := twist f s)
  · apply Summable.of_norm_bounded h
    intro I
    rw [twist, Real.norm_eq_abs, abs_mul, abs_of_pos (w_pos _ I)]
    rcases hf (ClassGroup.mk0 I) with e | e <;> simp [e]
  · intro x y; rw [twist, twist, twist, map_mul, map_mul, w_mul]; ring
  · simp [twist, w_one]

private theorem prime_lt (P : PrimeAt K) {s : ℝ} (hs : 0 < s) : weight s (pId P) < 1 := by
  have hh : 1 < Ideal.absNorm P.asIdeal := by
    have hh := Ideal.absNorm_pos_of_nonZeroDivisors (pId P)
    have hn := mt Ideal.absNorm_eq_one_iff.mp P.isPrime.ne_top
    change 0 < Ideal.absNorm P.asIdeal at hh; omega
  exact Real.rpow_lt_one_of_one_lt_of_neg
      (by change (1 : ℝ) < (Ideal.absNorm P.asIdeal : ℝ); exact_mod_cast hh) (neg_neg_of_pos hs)

private theorem pos_factor {s : ℝ} (hs : 0 < s) (f : Char K)
    (hf : ∀ c, f c = 1 ∨ f c = -1) (P : PrimeAt K) : 0 < 1 - twist f s (pId P) := by
  unfold twist
  rcases hf (ClassGroup.mk0 (pId P)) with h | h <;> rw [h] <;> linarith [prime_lt P hs,
      w_pos s (pId P)]

private theorem pos_L {s : ℝ} (hs : 0 < s) (h : Summable (weight (K := K) s))
    (f : Char K) (hf : ∀ c, f c = 1 ∨ f c = -1) : 0 < Lval f s := by
  obtain ⟨S,
      hS⟩ := (Eventually.exists ((euler_twist h f hf).eventually (lt_mem_nhds
          (show (0 : ℝ) < 1 by norm_num))))
  exact pos_of_mul_pos_right hS (prod_nonneg fun p _ => (pos_factor hs f hf p).le)

private theorem cases_of_lies_over {P : PrimeAt K} {Q : PrimeAt E} (e : Q.under (𝓞 K) = P)
    [IsGalois K E] (hd : Module.finrank K E = 2) (hu : Unram K E) :
    let d := (P.asIdeal.primesOver (𝓞 E)).ncard
    (d = 1 ∧ Inert E P ∧ Ideal.absNorm Q.asIdeal = (Ideal.absNorm P.asIdeal) ^ 2) ∨
    (d = 2 ∧ ¬Inert E P ∧ Ideal.absNorm Q.asIdeal = Ideal.absNorm P.asIdeal) := by
  have _ : Q.asIdeal.LiesOver P.asIdeal := (Ideal.liesOver_iff _ _).mpr
    (congrArg HeightOneSpectrum.asIdeal e.symm)
  have _ := hu Q
  let D := P.asIdeal.primesOver (𝓞 E)
  have eq := Ideal.ncard_primesOver_mul_ramificationIdxIn_mul_inertiaDegIn P.asIdeal (𝓞 E)
      (E ≃ₐ[K] E)
  rw [Ideal.ramificationIdxIn_eq_ramificationIdx _ Q.asIdeal (E ≃ₐ[K] E),
    Ideal.ramificationIdx_eq_one, one_mul, Ideal.inertiaDegIn_eq_inertiaDeg _ Q.asIdeal (E ≃ₐ[K] E),
    IsGalois.card_aut_eq_finrank, hd] at eq
  have hen := Ideal.absNorm_eq_pow_inertiaDeg'_of_liesOver Q.asIdeal P.asIdeal P.isPrime P.ne_bot
  rw [Ideal.inertiaDeg'_eq_inertiaDeg] at hen
  have he : Inert E P ↔ D.ncard = 1 := by
    constructor
    · intro h
      have hd' : D = {Q.asIdeal} := by
        ext R
        change (R.IsPrime ∧ R.LiesOver P.asIdeal) ↔ R = Q.asIdeal
        constructor
        · rintro ⟨hr, hr'⟩
          have _ := Ideal.IsMaximal.of_liesOver_isMaximal R P.asIdeal
          let T : PrimeAt E := ⟨R, hr, Ideal.IsMaximal.ne_bot_of_isIntegral_int R⟩
          exact congrArg HeightOneSpectrum.asIdeal (h T Q (HeightOneSpectrum.ext
            ((Ideal.liesOver_iff _ _).mp hr').symm) e)
        · rintro rfl; exact ⟨inferInstance, inferInstance⟩
      rw [hd', Set.ncard_singleton]
    · intro h R T hR hT
      obtain ⟨I, hI⟩ := Set.ncard_eq_one.mp h
      have h' (R : PrimeAt E) (hR : R.under (𝓞 K) = P) : R.asIdeal = I := by
        have hm : R.asIdeal ∈ D := ⟨R.isPrime, (Ideal.liesOver_iff _ _).mpr
          (congrArg HeightOneSpectrum.asIdeal hR.symm)⟩
        rw [hI] at hm; exact hm
      exact HeightOneSpectrum.ext ((h' R hR).trans (h' T hT).symm)
  have dv : D.ncard ∣ 2 := ⟨_, eq.symm⟩
  change D.ncard * _ = _ at eq
  rcases (Nat.dvd_prime Nat.prime_two).mp dv with h | h
  · rw [h, one_mul] at eq
    exact Or.inl ⟨h, he.mpr h, by rw [hen, eq]⟩
  · rw [h] at eq
    have h1 : Q.asIdeal.inertiaDeg (𝓞 K) = 1 := by omega
    exact Or.inr ⟨h, mt he.mp (by omega), by rw [hen, h1, pow_one]⟩

private theorem factor_ineq {s : ℝ} (hs : 0 < s) (f g : Char K) (hf : Ok E f) (hg : Ok E g)
    [IsGalois K E] (hd : Module.finrank K E = 2) (hu : Unram K E)
    (U : Finset (PrimeAt E)) (P : PrimeAt K) (hp : P ∈ U.image (HeightOneSpectrum.under (𝓞 K))) :
    (1 - twist 1 s (pId P)) * (1 - twist f s (pId P)) * (1 - twist g s (pId P)) *
        (1 - twist (f * g) s (pId P)) ≤
      (∏ Q ∈ U.filter (fun Q => Q.under (𝓞 K) = P), (1 - twist 1 s (pId Q))) ^ 2 := by
  let T := U.filter (fun Q => Q.under (𝓞 K) = P)
  let D := P.asIdeal.primesOver (𝓞 E)
  obtain ⟨Q, hQ, e⟩ := mem_image.mp hp
  have hmem : Q ∈ T := mem_filter.mpr ⟨hQ, e⟩
  have hcard (hh : 0 < D.ncard) : T.card ≤ D.ncard := by
    let W := T.image HeightOneSpectrum.asIdeal
    have hW : (W : Set (Ideal (𝓞 E))) ⊆ D := by
      intro R hr
      obtain ⟨x, hx, rfl⟩ := mem_image.mp hr
      exact ⟨x.isPrime,
          (Ideal.liesOver_iff _ _).mpr (congrArg HeightOneSpectrum.asIdeal
              (mem_filter.mp hx).2.symm)⟩
    have he := Set.ncard_le_ncard hW (Set.finite_of_ncard_ne_zero hh.ne')
    rw [Set.ncard_coe_finset, show W = _ from rfl,
        card_image_of_injective _ (fun _ _ h => HeightOneSpectrum.ext h)] at he
    exact he
  let x := weight s (pId P)
  have hx : 0 < x := w_pos _ _
  have hx' : x < 1 := prime_lt _ hs
  have htw (J : Type) [Field J] [NumberField J] (R : PrimeAt J) : twist 1 s (pId R) = weight s
      (pId R) := by simp [twist]
  simp only [htw, twist, MonoidHom.mul_apply, MonoidHom.one_apply, one_mul]
  change _ ≤ (∏ R ∈ T, (1 - weight s (pId R))) ^ 2
  rcases cases_of_lies_over e hd hu with ⟨n, hi, hn⟩ | ⟨n, hi, hn⟩
  · have ht : T = {Q} := eq_of_subset_of_card_le (singleton_subset_iff.mpr hmem)
      ((hcard (by rw [n]; decide)).trans (by rw [n, card_singleton])) |>.symm
    have he : weight s (pId Q) = x ^ 2 := by
      change (Ideal.absNorm Q.asIdeal : ℝ) ^ (-s) = ((Ideal.absNorm P.asIdeal : ℝ) ^ (-s)) ^ 2
      rw [hn, sq, Nat.cast_mul, Real.mul_rpow (by positivity) (by positivity), sq]
    rw [ht, prod_singleton, he]
    have aux : (1 - x) ^ 4 ≤ (1 - x ^ 2) ^ 2 := by
      rw [show 4 = 2 * 2 by rfl, pow_mul]
      exact pow_le_pow_left₀ (sq_nonneg _) (by nlinarith) _
    unfold x at *
    rcases hf.1 (ClassGroup.mk0 (pId P)) with a | a <;>
      rcases hg.1 (ClassGroup.mk0 (pId P)) with b | b <;> rw [a, b] <;> nlinarith
  · have he : ClassGroup.mk0 (pId P) ∈ good K E := by
      refine ⟨pId P, ?_, rfl⟩
      intro R hr
      have h : R ≠ P := fun h => hi (h ▸ hr)
      rw [at_p, ite_eq_right h]; exact ⟨0, rfl⟩
    rw [hf.2 _ he, hg.2 _ he, one_mul, one_mul, one_mul]
    have hw (R : PrimeAt E) (hr : R ∈ T) : weight s (pId R) = x := by
      have e' := cases_of_lies_over (mem_filter.mp hr).2 hd hu
      have hn' := (e'.resolve_left (fun q => hi q.2.1)).2.2
      change (Ideal.absNorm R.asIdeal : ℝ) ^ (-s) = (Ideal.absNorm P.asIdeal : ℝ) ^ (-s)
      rw [hn']
    have hprod : ∏ R ∈ T, (1 - weight s (pId R)) = (1 - x) ^ T.card := by
      rw [← prod_const]; exact prod_congr rfl fun R hr => by rw [hw R hr]
    rw [hprod]
    change (1 - x) * (1 - x) * (1 - x) * (1 - x) ≤ _
    rw [show (1 - x) * (1 - x) * (1 - x) * (1 - x) = ((1 - x) ^ 2) ^ 2 by ring]
    exact pow_le_pow_left₀ (sq_nonneg _) (pow_le_pow_of_le_one (by linarith) (by linarith)
      ((hcard (by rw [n]; decide)).trans n.le)) _
private theorem signs_mul (f g : Char K) (hf : Ok E f) (hg : Ok E g) (c) :
    (f * g) c = 1 ∨ (f * g) c = -1 := by
  rw [MonoidHom.mul_apply]
  rcases hf.1 c with h | h <;> rcases hg.1 c with e | e <;> simp [h, e]

private theorem compare [IsGalois K E] (hd : Module.finrank K E = 2) (hu : Unram K E)
    {s : ℝ} (hs : 0 < s) (hK : Summable (weight (K := K) s)) (hE : Summable (weight (K := E) s))
    (f g : Char K) (hf : Ok E f) (hg : Ok E g) :
    Z E s ^ 2 ≤ Z K s * Lval f s * Lval g s * Lval (f * g) s := by
  let π := HeightOneSpectrum.under (B := 𝓞 E) (𝓞 K)
  let p := fun S : Finset (PrimeAt E) => S.image π
  have ht : Tendsto p atTop atTop := by
    apply tendsto_atTop_finset_of_monotone (image_mono π)
    intro P
    obtain ⟨Q, hQ, hp⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral P.asIdeal (S := 𝓞 E)
    let R : PrimeAt E := ⟨Q, hQ.isPrime, Ideal.IsMaximal.ne_bot_of_isIntegral_int Q⟩
    exact ⟨{R}, mem_image.mpr ⟨R, mem_singleton_self _,
        HeightOneSpectrum.ext ((Ideal.liesOver_iff _ _).mp hp).symm⟩⟩
  have h1 (J : Type) [Field J] [NumberField J] (c : ClassGroup (𝓞 J)) :
      (1 : Char J) c = 1 ∨ (1 : Char J) c = -1 := Or.inl rfl
  have hh := signs_mul f g hf hg
  have coeff (U : Finset (PrimeAt E)) : partprod 1 s (p U) * partprod f s (p U) *
      partprod g s (p U) * partprod (f * g) s (p U) ≤ partprod 1 s U ^2 := by
    have hmaps (Q) (h : Q ∈ U) : π Q ∈ p U := mem_image_of_mem _ h
    unfold partprod
    rw [← prod_mul_distrib, ← prod_mul_distrib, ← prod_mul_distrib,
      ← prod_fiberwise_of_maps_to hmaps (fun Q => 1 - twist 1 s (pId Q)), ← prod_pow]
    apply prod_le_prod₀ _ (fun P hP => factor_ineq hs f g hf hg hd hu U P hP)
    intro P _
    exact mul_nonneg (mul_nonneg (mul_nonneg (pos_factor hs 1 (h1 K) P).le
      (pos_factor hs f hf.1 P).le) (pos_factor hs g hg.1 P).le) (pos_factor hs (f * g) hh P).le
  let b := Lval (1 : Char K) s * Lval f s * Lval g s * Lval (f * g) s
  have hb : 0 < b := mul_pos (mul_pos (mul_pos (pos_L hs hK 1 (h1 K))
    (pos_L hs hK f hf.1)) (pos_L hs hK g hg.1)) (pos_L hs hK (f * g) hh)
  have e1 := (euler_twist hK 1 (h1 K)).comp ht
  have e2 := (euler_twist hK f hf.1).comp ht
  have e3 := (euler_twist hK g hg.1).comp ht
  have e4 := (euler_twist hK (f * g) hh).comp ht
  have e5 := euler_twist hE 1 (h1 E)
  have h := (((e1.mul e2).mul e3).mul e4).mul_const (Lval (1 : Char E) s ^2)
  have h' := (e5.pow 2).mul_const b
  simp only [one_mul, one_pow, Function.comp_apply] at h h'
  rw [← trivialL, ← trivialL]
  refine le_of_tendsto_of_tendsto' h h' ?_
  intro U
  have hq := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (coeff U) hb.le)
    (sq_nonneg (Lval (1 : Char E) s))
  dsimp [b] at hq ⊢
  convert hq using 1 <;> ring

private abbrev BoundedL (K : Type) [Field K] [NumberField K] : Prop :=
  ∀ f : Char K, (∀ c, f c = 1 ∨ f c = -1) → f ≠ 1 →
    ∃ B : ℝ, ∀ᶠ s : ℝ in 𝓝[>] 1, ‖Lval f s‖ ≤ B

namespace LBound
open Filter Topology
set_option maxHeartbeats 1000000
open InfinitePlace Units.dirichletUnitTheorem
variable [IsTotallyReal K]
private abbrev V (K : Type) [Field K] [NumberField K] := InfinitePlace K → ℝ
private def size (x : 𝓞 K) : ℝ := Ideal.absNorm (Ideal.span {x})
private def dim (K : Type) [Field K] [NumberField K] : ℝ := Fintype.card (InfinitePlace K)
private def loc (x : 𝓞 K) : V K := fun w => Real.log (w (x : K)) - Real.log (size x) / dim K
private def CoversR (K : Type) [Field K] [NumberField K] (R : ℝ) :=
  1 ≤ R ∧ ∀ x : 𝓞 K, x ≠ 0 → ∃ u : (𝓞 K)ˣ, ‖loc (x * u.val)‖ ≤ R - 1
private def bump (R : ℝ) (v : V K) := max 0 (R - ‖v‖)
private def total (R : ℝ) (v : V K) := ∑' u : (𝓞 K)ˣ, bump R (v + loc u.val)
private def share (R : ℝ) (v : V K) := bump R v / total R v
private def mass (R s : ℝ) (x : 𝓞 K) := if x = 0 then 0 else share R (loc x) * size x ^ (-s)
private def slice (c : ClassGroup (𝓞 K)) (s : ℝ) :=
  ∑' I : Ids K, if ClassGroup.mk0 I = c then weight s I else 0

variable {R : ℝ}
private theorem dpos (K : Type) [Field K] [NumberField K] : 0 < dim K := by
  unfold dim; exact_mod_cast (Fintype.card_pos (α := InfinitePlace K))
private theorem sz (x : 𝓞 K) : size x = mixedEmbedding.norm (mixedEmbedding K x) := by
  rw [size, Ideal.absNorm_span_singleton, Nat.cast_natAbs, ← Rat.cast_intCast, Int.cast_abs,
    Algebra.coe_norm_int, mixedEmbedding.norm_eq_norm]
private theorem sz1 {x : 𝓞 K} (hx : x ≠ 0) : 1 ≤ size x := by
  unfold size
  exact_mod_cast Nat.one_le_iff_ne_zero.mpr (by simp [hx])
private theorem wp {x : 𝓞 K} (hx : x ≠ 0) (w : InfinitePlace K) : 0 < w (x : K) :=
  pos_iff.mpr (RingOfIntegers.coe_ne_zero_iff.mpr hx)
private theorem szlog {x : 𝓞 K} (hx : x ≠ 0) :
    Real.log (size x) = ∑ w : InfinitePlace K, Real.log (w (x : K)) := by
  rw [sz, mixedEmbedding.norm_apply, Real.log_prod]
  · simp only [IsTotallyReal.mult_eq, pow_one, mixedEmbedding.normAtPlace_apply]
  · intro w _; simp only [IsTotallyReal.mult_eq, pow_one, mixedEmbedding.normAtPlace_apply]; exact (wp hx w).ne'
private theorem size_mul_u (x : 𝓞 K) (u : (𝓞 K)ˣ) : size (x * u.val) = size x := by
  rw [size, ← Ideal.span_singleton_mul_span_singleton, Ideal.span_singleton_eq_top.mpr u.isUnit,
    Ideal.mul_top]; rfl
private theorem loc_unit (u : (𝓞 K)ˣ) (w : InfinitePlace K) :
    loc u.val w = Real.log (w (u.val : K)) := by
  have h : size u.val = 1 := by rw [sz, mixedEmbedding.norm_unit]
  simp [loc, h]
private theorem loc_mul {x : 𝓞 K} (hx : x ≠ 0) (u : (𝓞 K)ˣ) :
    loc (x * u.val) = loc x + loc u.val := by
  ext w
  rw [Pi.add_apply, loc_unit, loc, loc, size_mul_u,
      show ((x * u.val : 𝓞 K) : K) = (x : K) * (u.val : K) from rfl, map_mul,
    Real.log_mul (wp hx w).ne' (wp u.ne_zero w).ne']; ring
private theorem cap_units (K : Type) [Field K] [NumberField K] [IsTotallyReal K] (r : ℝ) :
    ∃ U : Finset (𝓞 K)ˣ, ∀ u : (𝓞 K)ˣ, ‖loc u.val‖ ≤ r → u ∈ U := by
  have h : {u : (𝓞 K)ˣ | ‖loc u.val‖ ≤ r}.Finite := by
    refine Set.Finite.of_finite_image ?_ (Units.coe_injective K).injOn
    refine (Embeddings.finite_of_norm_le K ℂ (Real.exp r)).subset ?_
    rintro _ ⟨u, hu, rfl⟩
    refine ⟨u.val.prop, (le_iff_le _ _).mp fun w => ?_⟩
    apply (Real.log_le_iff_le_exp (wp u.ne_zero w)).mp
    rw [← loc_unit]
    exact (le_abs_self _).trans ((norm_le_pi_norm (loc u.val) w).trans hu)
  exact ⟨h.toFinset, fun _ hu => h.mem_toFinset.mpr hu⟩
private theorem total_eq (R : ℝ) (v : V K) {U : Finset (𝓞 K)ˣ}
    (hU : ∀ u : (𝓞 K)ˣ, ‖loc u.val‖ ≤ R + ‖v‖ → u ∈ U) :
    total R v = ∑ u ∈ U, bump R (v + loc u.val) := by
  apply tsum_eq_sum
  intro u hu
  apply max_eq_left
  apply sub_nonpos.mpr
  by_contra! e
  apply hu; apply hU
  have h := norm_sub_le (v + loc u.val) v
  rw [add_sub_cancel_left] at h
  linarith
private theorem bump_sum (R : ℝ) (v : V K) : Summable (fun u : (𝓞 K)ˣ => bump R
    (v + loc u.val)) := by
  obtain ⟨U, hU⟩ := cap_units K (R + ‖v‖)
  refine summable_of_ne_finset_zero (s := U) ?_
  intro u hu
  apply max_eq_left
  apply sub_nonpos.mpr
  by_contra! e
  apply hu; apply hU
  have h := norm_sub_le (v + loc u.val) v
  rw [add_sub_cancel_left] at h
  linarith
private theorem tot_ge (hR : CoversR K R) {x : 𝓞 K} (hx : x ≠ 0) : 1 ≤ total R (loc x) := by
  obtain ⟨u, hu⟩ := hR.2 x hx
  rw [loc_mul hx] at hu
  apply le_trans _ ((bump_sum R (loc x)).le_tsum u fun _ _ => le_max_left ..)
  exact le_trans (by linarith) (le_max_right ..)
private theorem b0 (R : ℝ) (v : V K) : 0 ≤ bump R v := le_max_left ..
private theorem sh0 (R : ℝ) (v : V K) : 0 ≤ share R v :=
  div_nonneg (b0 ..) (tsum_nonneg fun _ => b0 ..)
private theorem sh1 (hR : CoversR K R) {x : 𝓞 K} (hx : x ≠ 0) : share R (loc x) ≤ 1 := by
  apply (div_le_iff₀ (lt_of_lt_of_le zero_lt_one (tot_ge hR hx))).mpr
  rw [one_mul]
  have h := (bump_sum R (loc x)).le_tsum 1 (fun _ _ => b0 ..)
  rw [← loc_mul hx, Units.val_one, mul_one] at h
  exact h
private theorem mass0 (R s : ℝ) (x : 𝓞 K) : 0 ≤ mass R s x := by
  unfold mass; split
  · exact le_rfl
  · exact mul_nonneg (sh0 ..) (Real.rpow_nonneg (Nat.cast_nonneg _) _)

private theorem larger (hR : CoversR K R) : CoversR K (R + 1) := by
  refine ⟨by linarith [hR.1], fun x hx => ?_⟩
  obtain ⟨u, hu⟩ := hR.2 x hx
  exact ⟨u, by linarith⟩
private theorem bump_lip (R : ℝ) (v w : V K) : bump R v - bump R w ≤ ‖v - w‖ := by
  refine (le_abs_self _).trans ?_
  unfold bump; rw [max_comm 0, max_comm 0]
  apply (abs_max_sub_max_le_abs ..).trans
  rw [sub_sub_sub_cancel_left, abs_sub_comm]
  exact abs_norm_sub_norm_le _ _
private theorem smooth (hR : CoversR K R) : ∃ M : ℝ, 1 ≤ M ∧ ∀ x : 𝓞 K, x ≠ 0 → ‖loc x‖ ≤ R →
    1 ≤ M * share (R + 1) (loc x) ∧ ∀ y : 𝓞 K, y ≠ 0 →
      share R (loc x) - share R (loc y) ≤ M * ‖loc x - loc y‖ := by
  obtain ⟨U, hU⟩ := cap_units K (R + 1 + (R + 1))
  let n : ℝ := U.card
  have hn : 0 ≤ n := Nat.cast_nonneg _
  have hr := hR.1
  let M := 1 + n * (R + 1)
  have hm : 1 + n ≤ M := by dsimp [M]; nlinarith
  have hm1 : 1 ≤ M := by linarith
  refine ⟨M, hm1, fun x hx hv => ⟨?_, ?_⟩⟩
  · have hb : 1 ≤ bump (R + 1) (loc x) := le_trans (by linarith) (le_max_right ..)
    have hp : 0 < total (R + 1) (loc x) := zero_lt_one.trans_le (tot_ge (larger hR) hx)
    rw [share, ← mul_div_assoc, le_div_iff₀ hp, one_mul]
    apply le_trans _ (le_mul_of_one_le_right (by linarith : 0 ≤ M) hb)
    rw [total_eq _ _ (U := U) (fun u hu => hU u (by linarith))]
    apply (sum_le_card_nsmul U _ (R + 1) (fun u _ => max_le
        (by linarith) (sub_le_self _ (norm_nonneg _)))).trans
    rw [nsmul_eq_mul]; change n * _ ≤ M; unfold M; linarith
  · intro y hy
    let d := ‖loc x - loc y‖
    by_cases hd : 1 ≤ d
    · exact (sub_le_self _ (sh0 ..)).trans ((sh1 hR hx).trans
        (one_le_mul_of_one_le_of_one_le hm1 hd))
    have hw : ‖loc y‖ ≤ R + 1 := by
      have he := (abs_le.mp (abs_norm_sub_norm_le (loc x) (loc y))).1
      change ¬1 ≤ ‖loc x - loc y‖ at hd; linarith
    have ht : total R (loc y) - total R (loc x) ≤ n * d := by
      rw [total_eq _ _ (U := U) (fun u hu => hU u (by linarith)),
          total_eq _ _ (U := U) (fun u hu => hU u (by linarith)), ← sum_sub_distrib]
      unfold n; rw [← nsmul_eq_mul]
      apply sum_le_card_nsmul
      intro u _
      apply (bump_lip ..).trans
      rw [add_sub_add_right_eq_sub, norm_sub_rev]
    have hx1 := tot_ge hR hx
    have hy1 := tot_ge hR hy
    have hp : 0 ≤ d := norm_nonneg _
    have he (z : 𝓞 K) (hz : z ≠ 0) : share R (loc z) * total R (loc z) = bump R (loc z) :=
      div_mul_cancel₀ _ (zero_lt_one.trans_le (tot_ge hR hz)).ne'
    apply le_of_mul_le_mul_right _ (zero_lt_one.trans_le hx1)
    calc
      _ = bump R (loc x) - bump R (loc y) + share R (loc y) * (total R (loc y) - total R
          (loc x)) := by
        rw [← he x hx, ← he y hy]; ring
      _ ≤ d + 1 * (n * d) := add_le_add (bump_lip ..)
        ((mul_le_mul_of_nonneg_left ht (sh0 ..)).trans (mul_le_mul_of_nonneg_right (sh1 hR hy)
            (mul_nonneg hn hp)))
      _ = (1 + n) * d := by ring
      _ ≤ M * d * total R (loc x) := (mul_le_mul_of_nonneg_right hm hp).trans
        (le_mul_of_one_le_right (mul_nonneg (by linarith) hp) hx1)

private theorem log_close {p q t : ℝ} (hp : 0 < p) (ht : 0 ≤ t) (ht' : t < 1 / 2)
    (h : |p - q| ≤ t * p) : 0 < q ∧ |Real.log p - Real.log q| ≤ 2 * t := by
  obtain ⟨h1, h2⟩ := abs_le.mp h
  have hq : p / 2 ≤ q := by nlinarith
  have hq0 : 0 < q := by linarith
  refine ⟨hq0, abs_sub_le_iff.mpr ⟨?_, ?_⟩⟩
  · rw [← Real.log_div hp.ne' hq0.ne']
    apply (Real.log_le_sub_one_of_pos (div_pos hp hq0)).trans
    rw [sub_le_iff_le_add, div_le_iff₀ hq0]; nlinarith
  · rw [← Real.log_div hq0.ne' hp.ne']
    apply (Real.log_le_sub_one_of_pos (div_pos hq0 hp)).trans
    rw [sub_le_iff_le_add, div_le_iff₀ hp]; nlinarith
private theorem close (a : 𝓞 K) (R : ℝ) : ∃ A : ℝ, 0 < A ∧ ∀ x : 𝓞 K, x ≠ 0 → ‖loc x‖ ≤ R →
    ∀ t : ℝ, t = A * size x ^ (-(dim K)⁻¹) → t < 1 / 2 →
    x + a ≠ 0 ∧ ‖loc x - loc (x + a)‖ ≤ 4 * t ∧
    |Real.log (size x) - Real.log (size (x + a))| ≤ dim K * (2 * t) := by
  let b : V K := fun w => w (a : K)
  let A := (‖b‖+1) * Real.exp R
  have ha : 0 < A := by unfold A; positivity
  refine ⟨A, ha, fun x hx hv t ht ht' => ?_⟩
  have hp := zero_lt_one.trans_le (sz1 hx)
  have ht0 : 0 ≤ t := by rw [ht]; positivity
  have he (w : InfinitePlace K) : 0 < w ((x + a : 𝓞 K) : K) ∧
      |Real.log (w (x : K)) - Real.log (w ((x + a : 𝓞 K) : K))| ≤ 2 * t := by
    apply log_close (wp hx w) ht0 ht'
    have hw := (abs_le.mp ((norm_le_pi_norm (loc x) w).trans hv : |loc x w| ≤ R)).1
    unfold loc at hw
    have he : 1 ≤ Real.exp R * size x ^ (-(dim K)⁻¹) * w (x : K) := by
      rw [Real.rpow_def_of_pos hp, ← Real.exp_add, ← Real.exp_log (wp hx w), ← Real.exp_add,
        Real.one_le_exp_iff]
      rw [div_eq_mul_inv] at hw; linarith
    calc
      _ ≤ b w := by
        change |w (x : K) - w ((x : K) + (a : K))| ≤ w (a : K)
        simpa using! w.val.abs_abv_sub_le_abv_sub (x : K) ((x : K) + (a : K))
      _ ≤ ‖b‖ + 1 := (le_abs_self _).trans ((norm_le_pi_norm b w).trans (by linarith))
      _ ≤ (‖b‖ + 1) * (Real.exp R * size x ^ (-(dim K)⁻¹) * w (x : K)) :=
        le_mul_of_one_le_right (by positivity) he
      _ = _ := by rw [ht]; unfold A; ring
  have hy : x + a ≠ 0 := by
    intro h; have hh := (he w₀).1; simp [h] at hh
  have hs : |Real.log (size x) - Real.log (size (x + a))| ≤ dim K * (2 * t) := by
    rw [szlog hx, szlog hy, ← sum_sub_distrib]
    apply (abs_sum_le_sum_abs ..).trans
    simpa [dim] using (sum_le_card_nsmul univ _ _ fun w _ => (he w).2)
  refine ⟨hy, (pi_norm_le_iff_of_nonneg (by positivity)).mpr (fun w => ?_), hs⟩
  rw [Real.norm_eq_abs, Pi.sub_apply, loc, loc, sub_sub_sub_comm, ← sub_div]
  apply (abs_sub ..).trans
  rw [abs_div, abs_of_pos (dpos K)]
  have hh := (div_le_iff₀ (dpos K)).mpr (by rw [mul_comm]; exact hs :
    |Real.log (size x) - Real.log (size (x + a))| ≤ 2 * t * dim K)
  linarith [(he w).2]

private theorem pow_bound {p q s D : ℝ} (hp : 0 < p) (hq : 0 < q) (hs : 1 ≤ s) (hs' : s ≤ 2)
    (h : |Real.log p - Real.log q| ≤ D) :
    p ^ (-s) - q ^ (-s) ≤ 2 * D * p ^ (-s) := by
  have hd := (abs_nonneg _).trans h
  have he : 1 - 2 * D ≤ Real.exp (Real.log q * -s - Real.log p * -s) := by
    apply le_trans _ (Real.add_one_le_exp _)
    nlinarith [(abs_le.mp h).1]
  rw [Real.rpow_def_of_pos hp, Real.rpow_def_of_pos hq]
  rw [Real.exp_sub, le_div_iff₀ (Real.exp_pos _)] at he
  linarith
private theorem pointwise (hR : CoversR K R) (a : 𝓞 K) {z : ℝ} (hz : z ≤ 1 + (dim K)⁻¹) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s : ℝ, 1 ≤ s → s ≤ 2 → ∀ x : 𝓞 K,
       mass R s x ≤ mass R s (x + a) + C * mass (R + 1) z x := by
  obtain ⟨M, hm, hm'⟩ := smooth hR
  obtain ⟨A, ha, ha'⟩ := close a R
  let B := 4 * M + 4 * dim K
  have hd := dpos K
  have hb : 2 ≤ B := by unfold B; linarith
  have hm0 : 0 ≤ M := by linarith
  have hb0 : 0 ≤ B := by linarith
  refine ⟨B * A * M, by positivity, fun s hs hs' x => ?_⟩
  have h0 := add_nonneg (mass0 R s (x + a)) (mul_nonneg
      (by positivity : 0 ≤ B * A * M) (mass0 (R + 1) z x))
  by_cases hx : x = 0
  · simpa only [mass, ite_eq_left hx] using h0
  by_cases hv : ‖loc x‖ ≤ R
  swap
  · have he : bump R (loc x) = 0 := max_eq_left (sub_nonpos.mpr (le_of_not_ge hv))
    rw [mass, ite_eq_right hx, share, he, zero_div, zero_mul]; exact h0
  obtain ⟨hmx, hmy⟩ := hm' x hx hv
  let t := A * size x ^ (-(dim K)⁻¹)
  have h1 := sz1 hx
  have hp := zero_lt_one.trans_le h1
  have ht : 0 ≤ t := by unfold t; positivity
  have err : B * t * size x ^ (-s) ≤ B * A * M * mass (R + 1) z x := by
    rw [mass, ite_eq_right hx]
    calc
      _ = B * A * size x ^ (-(dim K)⁻¹ + -s) := by rw [Real.rpow_add hp]; unfold t; ring
      _ ≤ B * A * size x ^ (-z) := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le h1
        (by linarith)) (by positivity)
      _ ≤ B * A * size x ^ (-z) * (M * share (R + 1) (loc x)) := le_mul_of_one_le_right
          (by positivity) hmx
      _ = _ := by ring
  apply le_trans _ (add_le_add le_rfl err)
  rw [mass, ite_eq_right hx]
  by_cases ht' : t < 1 / 2
  swap
  · apply le_add_of_nonneg_of_le (mass0 ..)
    exact mul_le_mul_of_nonneg_right ((sh1 hR hx).trans (by nlinarith)) (by positivity)
  obtain ⟨hy, hv', hw⟩ := ha' x hx hv t rfl ht'
  have hsx := (hmy _ hy).trans (mul_le_mul_of_nonneg_left hv' hm0)
  have hy' := zero_lt_one.trans_le (sz1 hy)
  have hsy := mul_le_mul_of_nonneg_left (pow_bound hp hy' hs hs' hw) (sh0 R (loc (x + a)))
  have hsy' := hsy.trans (mul_le_of_le_one_left (by positivity) (sh1 hR hy))
  rw [mass, ite_eq_right hy]
  unfold B
  linarith only [hsy', mul_le_mul_of_nonneg_right hsx (by positivity : 0 ≤ size x ^ (-s))]

private theorem cover (K : Type) [Field K] [NumberField K]
    [IsTotallyReal K] : ∃ R, CoversR K R := by
  let B := (Units.basisUnitLattice K).ofZLatticeBasis ℝ (Units.unitLattice K)
  obtain ⟨C₀, hC₀⟩ := (ZSpan.fundamentalDomain_isBounded B).exists_norm_le
  let C := max 0 C₀
  have hc : 0 ≤ C := le_max_left ..
  have hC : ∀ z ∈ ZSpan.fundamentalDomain B, ‖z‖ ≤ C := fun z hz => (hC₀ z hz).trans
      (le_max_right ..)
  have hd := dpos K
  refine ⟨dim K * C + C + 1, ⟨by nlinarith, fun x hx => ?_⟩⟩
  have hp := zero_lt_one.trans_le (sz1 hx)
  rw [sz] at hp
  obtain ⟨u, hu⟩ := mixedEmbedding.fundamentalCone.exists_unit_smul_mem hp.ne'
  let y := x * u.val
  have hy : y ≠ 0 := mul_ne_zero hx u.ne_zero
  have e : u • mixedEmbedding K (x : K) = mixedEmbedding K y :=
    mixedEmbedding.unit_smul_eq_iff_mul_eq.mpr (mul_comm ..)
  rw [e] at hu
  have he := hC _ hu.1
  have hdim : dim K = (Module.finrank ℚ K : ℝ) := by
    unfold dim; rw [← sum_mult_eq]; simp [IsTotallyReal.mult_eq]
  have hsmall (w : InfinitePlace K) (hw : w ≠ w₀) : ‖loc y w‖ ≤ C := by
    have hh := (norm_le_pi_norm _ ⟨w, hw⟩).trans he
    simpa only [mixedEmbedding.logMap_apply, IsTotallyReal.mult_eq, Nat.cast_one, one_mul,
      mixedEmbedding.normAtPlace_apply, loc, sz, hdim, div_eq_mul_inv] using hh
  have hsum : ∑ w : InfinitePlace K, loc y w = 0 := by
    simp only [loc, sum_sub_distrib, ← szlog hy, sum_const, card_univ, nsmul_eq_mul]
    change Real.log (size y) - dim K * (Real.log (size y) / dim K) = 0
    field_simp; ring
  rw [Fintype.sum_eq_add_sum_subtype_ne _ w₀, add_eq_zero_iff_eq_neg] at hsum
  refine ⟨u, (pi_norm_le_iff_of_nonneg (by nlinarith)).mpr fun w => ?_⟩
  change ‖loc y w‖ ≤ _
  by_cases hw : w = w₀
  · rw [hw, hsum, norm_neg]
    apply (norm_sum_le ..).trans
    apply (sum_le_card_nsmul univ _ C (fun w _ => hsmall _ w.prop)).trans
    rw [nsmul_eq_mul, card_univ]
    have hh : (Fintype.card {w : InfinitePlace K // w ≠ w₀} : ℝ) ≤ dim K := by
      unfold dim; exact_mod_cast Fintype.card_subtype_le _
    nlinarith
  · exact (hsmall _ hw).trans (by nlinarith)

private theorem unit_sum (hR : CoversR K R) {x : 𝓞 K} (hx : x ≠ 0) (s : ℝ) :
    HasSum (fun u : (𝓞 K)ˣ => mass R s (x * u.val)) (size x ^ (-s)) := by
  have ht : 0 < total R (loc x) := zero_lt_one.trans_le (tot_ge hR hx)
  have he (u : (𝓞 K)ˣ) : total R (loc (x * u.val)) = total R (loc x) := by
    unfold total
    rw [← (Equiv.mulLeft u).tsum_eq (fun v : (𝓞 K)ˣ => bump R (loc x + loc v.val))]
    apply tsum_congr; intro v
    rw [loc_mul hx, show (Equiv.mulLeft u) v = u * v from rfl, Units.val_mul, loc_mul u.ne_zero,
        add_assoc]
  have hh := ((bump_sum R (loc x)).hasSum.div_const (total R (loc x))).mul_right (size x ^ (-s))
  change HasSum _ (total R (loc x) / total R (loc x) * size x ^ (-s)) at hh
  rw [div_self ht.ne', one_mul] at hh
  convert hh using 1
  ext u; rw [mass, ite_eq_right (mul_ne_zero hx u.ne_zero), share, he, size_mul_u, loc_mul hx]
private theorem one_ideal (hR : CoversR K R) (s : ℝ) (J I : Ids K) :
    HasSum (fun x : 𝓞 K => if Ideal.span {x} = (J * I).val then mass R s x else 0)
      (weight s J * (if ClassGroup.mk0 I = (ClassGroup.mk0 J)⁻¹ then weight s I else 0)) := by
  have he : ClassGroup.mk0 I = (ClassGroup.mk0 J)⁻¹ ↔ Submodule.IsPrincipal (J * I).val := by
    rw [← ClassGroup.mk0_eq_one_iff (J * I).prop]
    change _ ↔ ClassGroup.mk0 (J * I) = 1
    rw [map_mul, eq_inv_iff_mul_eq_one, mul_comm]
  split_ifs with h
  · have hp := he.mp h
    let a := Submodule.IsPrincipal.generator (J * I).val
    have ha : Ideal.span {a} = (J * I).val := Submodule.IsPrincipal.span_singleton_generator _
    have ha0 : a ≠ 0 := by
      intro e; rw [e, Ideal.span_singleton_eq_bot.mpr rfl] at ha
      exact nonZeroDivisors.ne_zero (J * I).prop ha.symm
    let g : (𝓞 K)ˣ → 𝓞 K := fun u => a * u.val
    have hg : Function.Injective g := fun _ _ h => Units.ext (mul_left_cancel₀ ha0 h)
    rw [← w_mul, ← hg.hasSum_iff]
    · have hh := unit_sum hR ha0 s
      rw [size, ha] at hh
      change HasSum _ (weight s (J * I)) at hh
      convert hh using 1
      ext u; rw [Function.comp_apply, ite_eq_left]
      exact (Ideal.span_singleton_eq_span_singleton.mpr
          (show Associated a (g u) from ⟨u, rfl⟩)).symm.trans ha
    · intro x hne; apply ite_eq_right; intro e
      obtain ⟨u, hu⟩ := Ideal.span_singleton_eq_span_singleton.mp (ha.trans e.symm)
      exact hne ⟨u, hu⟩
  · rw [mul_zero]
    have hh (x : 𝓞 K) : Ideal.span {x} ≠ (J * I).val := by
      intro e; exact h (he.mpr ((Submodule.isPrincipal_iff _).mpr ⟨x, e.symm⟩))
    simp only [hh, ite_false]; exact hasSum_zero
private theorem slice_sum {s : ℝ} (hs : Summable (weight (K := K) s)) (c : ClassGroup (𝓞 K)) :
    HasSum (fun I : Ids K => if ClassGroup.mk0 I = c then weight s I else 0) (slice c s) := by
  exact (hs.indicator {I | ClassGroup.mk0 I = c}).hasSum
private theorem masses (hR : CoversR K R) {s : ℝ} (hs : Summable (weight (K := K) s)) (J : Ids K) :
    HasSum (fun x : 𝓞 K => if x ∈ J.val then mass R s x else 0)
      (weight s J * slice (ClassGroup.mk0 J)⁻¹ s) := by
  let F (p : Ids K × 𝓞 K) := if Ideal.span {p.2} = (J * p.1).val then mass R s p.2 else 0
  have h0 : 0 ≤ F := by intro p; change 0 ≤ (if _ then _ else (0 : ℝ)); split; exact mass0 ..; exact le_rfl
  have H := (slice_sum hs (ClassGroup.mk0 J)⁻¹).mul_left (weight s J)
  have hh : HasSum (fun I : Ids K => ∑' x : 𝓞 K, F (I,
      x)) (weight s J * slice (ClassGroup.mk0 J)⁻¹ s) := by
    convert H using 1
    ext I; exact (one_ideal hR s J I).tsum_eq
  have hf := (summable_prod_of_nonneg h0).mpr ⟨fun I => (one_ideal hR s J I).summable, hh.summable⟩
  have eq : ∑' p, F p = weight s J * slice (ClassGroup.mk0 J)⁻¹ s := hf.tsum_prod.trans hh.tsum_eq
  rw [← eq]
  have hk := ((Equiv.prodComm _ _).hasSum_iff.mpr hf.hasSum)
  apply hk.prod_fiberwise
  intro x
  change HasSum (fun I : Ids K => if Ideal.span {x} = (J * I).val then mass R s x else 0) _
  by_cases hx : x = 0
  · simp [hx, mass]
  split_ifs with hxJ
  · obtain ⟨L, hL⟩ := Ideal.dvd_iff_le.mpr ((Ideal.span_singleton_le_iff_mem _).mpr hxJ)
    have hL0 : L ≠ 0 := by
      intro e; rw [e, mul_zero] at hL; exact hx (Ideal.span_singleton_eq_bot.mp hL)
    let I : Ids K := ⟨L, mem_nonZeroDivisors_of_ne_zero hL0⟩
    have he : Ideal.span {x} = (J * I).val := hL
    convert hasSum_ite_eq I (mass R s x) using 1
    ext B
    have hb : Ideal.span {x} = (J * B).val ↔ I = B := by
      rw [he, ← Subtype.ext_iff, mul_right_inj]
    simp only [hb]; simp only [eq_comm]
  · have he (I : Ids K) : Ideal.span {x} ≠ (J * I).val := by
      intro h; apply hxJ; apply (Ideal.span_singleton_le_iff_mem _).mp
      exact Ideal.dvd_iff_le.mp ⟨_, h⟩
    simp only [he, ite_false]; exact hasSum_zero
private theorem mass_sum (hR : CoversR K R) {s : ℝ} (hs : Summable (weight (K := K) s)) :
    HasSum (mass (K := K) R s) (slice (K := K) 1 s) := by
  simpa [w_one, Ideal.one_eq_top] using masses hR hs 1
private theorem bound_shift (hR : CoversR K R) (a : 𝓞 K) :
    ∃ E : 𝓞 K → ℝ, Summable E ∧ (∀ x, 0 ≤ E x) ∧ ∀ s : ℝ, 1 ≤ s → s ≤ 2 → ∀ x : 𝓞 K,
       mass R s x ≤ mass R s (x + a) + E x := by
  obtain ⟨z, hs,
      hz⟩ := ((pole K).1.and (eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds
          (show 1 < 1 + (dim K)⁻¹ from
    lt_add_of_pos_right _ (inv_pos.mpr (dpos K)))))).exists
  obtain ⟨C, hc, he⟩ := pointwise hR a hz.le
  exact ⟨_, (mass_sum (larger hR) hs).summable.mul_left C, fun x => mul_nonneg hc (mass0 ..), he⟩

private def piece (R s : ℝ) (J : Ids K) (q : 𝓞 K ⧸ J.val) (x : 𝓞 K) :=
  if Ideal.Quotient.mk J.val x = q then mass R s x else 0
private theorem piece_sum (hR : CoversR K R) {s : ℝ} (hs : Summable (weight (K := K) s))
    (J : Ids K) (q : 𝓞 K ⧸ J.val) : Summable (piece R s J q) := by
  exact (mass_sum hR hs).summable.indicator {x | Ideal.Quotient.mk J.val x = q}
private theorem piece_diff (hR : CoversR K R) (J : Ids K) (q r : 𝓞 K ⧸ J.val) :
    ∃ B : ℝ, ∀ s : ℝ, Summable (weight (K := K) s) → 1 ≤ s → s ≤ 2 →
      ∑' x, piece R s J q x ≤ (∑' x, piece R s J r x) + B := by
  obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (r - q)
  obtain ⟨E, hE, h0, h⟩ := bound_shift hR a
  refine ⟨∑' x, E x, fun s hs hs1 hs2 => ?_⟩
  let e := Equiv.addRight a
  have he := e.summable_iff.mpr (piece_sum hR hs J r)
  change Summable (fun x => piece R s J r (e x)) at he
  rw [← e.tsum_eq (piece R s J r), ← he.tsum_add hE]
  refine (piece_sum hR hs J q).tsum_le_tsum ?_ (he.add hE)
  intro x
  change piece R s J q x ≤ piece R s J r (x + a) + E x
  unfold piece
  by_cases hx : Ideal.Quotient.mk J.val x = q
  · rw [ite_eq_left hx, map_add, hx, ha, add_sub_cancel, ite_eq_left rfl]; exact h s hs1 hs2 x
  · rw [ite_eq_right hx]; apply add_nonneg _ (h0 x); split; exact mass0 ..; exact le_rfl
private theorem discrepancy (hR : CoversR K R) (J : Ids K) :
    ∃ B : ℝ, ∀ s : ℝ, Summable (weight (K := K) s) → 1 ≤ s → s ≤ 2 →
      |slice (K := K) 1 s - (Ideal.absNorm J.val : ℝ) * weight s J * slice (ClassGroup.mk0 J)⁻¹ s| ≤ B := by
  haveI := Ring.HasFiniteQuotients.finiteQuotient (nonZeroDivisors.ne_zero J.prop)
  letI := Fintype.ofFinite (𝓞 K ⧸ J.val)
  choose b hb using piece_diff hR J
  refine ⟨∑ q, max (b q 0) (b 0 q), fun s hs hs1 hs2 => ?_⟩
  let F (q : 𝓞 K ⧸ J.val) := ∑' x, piece R s J q x
  have ht : ∑ q, F q = slice (K := K) 1 s := by
    unfold F
    rw [← Summable.tsum_finsetSum (f := piece R s J) (fun q _ => piece_sum hR hs J q)]
    simpa [piece] using (mass_sum hR hs).tsum_eq
  have hz : F 0 = weight s J * slice (ClassGroup.mk0 J)⁻¹ s := by
    unfold F
    simpa only [piece, Ideal.Quotient.eq_zero_iff_mem] using (masses hR hs J).tsum_eq
  rw [← ht, mul_assoc, ← hz, Ideal.absNorm_apply, Submodule.cardQuot_apply,
      Nat.card_eq_fintype_card,
    ← card_univ, ← nsmul_eq_mul, ← sum_const, ← sum_sub_distrib]
  apply (abs_sum_le_sum_abs ..).trans
  apply sum_le_sum; intro q _
  rw [abs_sub_le_iff]
  exact ⟨(sub_le_iff_le_add'.mpr (hb q 0 s hs hs1 hs2)).trans (le_max_left ..),
    (sub_le_iff_le_add'.mpr (hb 0 q s hs hs1 hs2)).trans (le_max_right ..)⟩
private theorem factor_close (J : Ids K) {s : ℝ} (hs : 1 ≤ s) :
    |1 - (Ideal.absNorm J.val : ℝ) * weight s J| ≤ Real.log (Ideal.absNorm J.val) * (s - 1) := by
  let a := (Ideal.absNorm J.val : ℝ)
  have h : 1 ≤ a := by unfold a; exact_mod_cast (Ideal.absNorm_pos_of_nonZeroDivisors J : 1 ≤ Ideal.absNorm J.val)
  have hp : 0 < a := zero_lt_one.trans_le h
  change |1 - a * a ^ (-s)| ≤ Real.log a * (s - 1)
  have he : a * a ^ (-s) = Real.exp (Real.log a * (1 - s)) := by
    rw [← Real.rpow_def_of_pos hp, sub_eq_add_neg, Real.rpow_add hp, Real.rpow_one]
  rw [he, abs_of_nonneg (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos
    (Real.log_nonneg h) (by linarith))))]
  linarith [Real.add_one_le_exp (Real.log a * (1 - s))]
private theorem slice_diff (c : ClassGroup (𝓞 K)) :
    ∃ B : ℝ, ∀ᶠ s : ℝ in 𝓝[>] 1, |slice c s - slice (K := K) 1 s| ≤ B := by
  obtain ⟨R, hR⟩ := cover K
  obtain ⟨J, hJ⟩ := ClassGroup.mk0_surjective c⁻¹
  obtain ⟨B, hB⟩ := discrepancy hR J
  let D := Real.log (Ideal.absNorm J.val)
  have hd : 0 ≤ D := Real.log_nonneg (by exact_mod_cast
    (Ideal.absNorm_pos_of_nonZeroDivisors J : 1 ≤ Ideal.absNorm J.val))
  obtain ⟨hS, hZ⟩ := pole K
  refine ⟨D * (dedekindZeta_residue K + 1) + B, ?_⟩
  filter_upwards [hS, hZ.eventually (gt_mem_nhds (lt_add_one _)), self_mem_nhdsWithin,
    eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds
        (by norm_num : (1 : ℝ) < 2))] with s hs hz hs1 hs2
  have h1 : 1 ≤ s := le_of_lt hs1
  have hb := hB s hs h1 (le_of_lt hs2)
  rw [hJ, inv_inv, abs_sub_comm] at hb
  have hc : 0 ≤ slice c s := by
    apply tsum_nonneg; intro I; split; exact (w_pos s I).le; exact le_rfl
  have hc' : slice c s ≤ Z K s := by
    apply (slice_sum hs c).summable.tsum_le_tsum _ hs
    intro I; split; exact le_rfl; exact (w_pos s I).le
  refine (abs_sub_le _ _ _).trans (add_le_add ?_ hb)
  rw [← one_sub_mul, abs_mul, abs_of_nonneg hc]
  apply (mul_le_mul (factor_close J h1) hc' hc (mul_nonneg hd (sub_nonneg.mpr h1))).trans
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (le_of_lt hz) hd

private theorem done (K : Type) [Field K] [NumberField K] [IsTotallyReal K] : BoundedL K := by
  intro f hf hne
  letI := Fintype.ofFinite (ClassGroup (𝓞 K))
  have hs : ∑ c, f c = 0 := by
    obtain ⟨c, hc⟩ : ∃ c, f c ≠ 1 := by
      by_contra! h; exact hne (MonoidHom.ext fun x => h x)
    have hh := Equiv.sum_comp (Equiv.mulLeft c) f
    change ∑ x, f (c * x) = ∑ x, f x at hh
    simp only [map_mul, ← mul_sum, (hf c).resolve_left hc] at hh
    linarith
  choose b hb using (slice_diff (K := K))
  refine ⟨∑ c, b c, ?_⟩
  filter_upwards [(pole K).1, Filter.eventually_all.mpr hb] with s h hB
  have he : Lval f s = ∑ c, f c * (slice c s - slice (K := K) 1 s) := by
    simp only [mul_sub, sum_sub_distrib, ← sum_mul, hs, zero_mul, sub_zero]
    let g := fun c (I : Ids K) => f c * (if ClassGroup.mk0 I = c then weight s I else 0)
    have hg (c) : HasSum (g c) (f c * slice c s) := (slice_sum h c).mul_left _
    simp_rw [← fun c => (hg c).tsum_eq]
    rw [← Summable.tsum_finsetSum (f := g) (fun i _ => (hg i).summable)]
    exact tsum_congr fun I => by simp [g, twist, mul_ite]
  rw [he, Real.norm_eq_abs]
  apply (abs_sum_le_sum_abs ..).trans
  apply sum_le_sum; intro c _
  rw [abs_mul, show |f c| = 1 by rcases hf c with h | h <;> simp [h], one_mul]
  exact hB c

end LBound

private theorem index_of_bounded [IsGalois K E] (hd : Module.finrank K E = 2) (hu : Unram K E)
    (bound : BoundedL K)
    (get : ¬IndexBound K E → ∃ f g : Char K, Ok E f ∧ Ok E g ∧ f ≠ 1 ∧ g ≠ 1 ∧ f * g ≠ 1) :
    IndexBound K E := by
  by_contra hn
  obtain ⟨f, g, hf, hg, h1, h2, h3⟩ := get hn
  obtain ⟨a, ha⟩ := bound f hf.1 h1
  obtain ⟨b, hb⟩ := bound g hg.1 h2
  obtain ⟨c, hc⟩ := bound _ (signs_mul f g hf hg) h3
  obtain ⟨sk, lk⟩ := pole K
  obtain ⟨se, le⟩ := pole E
  have lz : Tendsto (fun s : ℝ => s - 1) (𝓝[>] 1) (𝓝 0) := by
    simpa using (tendsto_id.mono_left (nhdsWithin_le_nhds (a := (1 : ℝ)) (s := Set.Ioi
        (1 : ℝ)))).sub_const 1
  have r := (((lk.mul_const a).mul_const b).mul_const c).mul lz
  rw [mul_zero] at r
  apply (sq_pos_of_pos (dedekindZeta_residue_pos E)).not_ge
  refine le_of_tendsto_of_tendsto (le.pow 2) r ?_
  filter_upwards [sk, se, ha, hb, hc, self_mem_nhdsWithin] with s hs he hA hB hC hp
  have hs1 : 1 < s := hp
  have hsp : 0 < s := by linarith
  have hpos := pos_L hsp hs (1 : Char K) (fun _ => Or.inl rfl)
  rw [trivialL] at hpos
  have hpf := pos_L hsp hs f hf.1
  have hpg := pos_L hsp hs g hg.1
  have hph := pos_L hsp hs _ (signs_mul f g hf hg)
  rw [Real.norm_eq_abs, abs_of_pos hpf] at hA
  rw [Real.norm_eq_abs, abs_of_pos hpg] at hB
  rw [Real.norm_eq_abs, abs_of_pos hph] at hC
  have hbnd : Z E s ^ 2 ≤ Z K s * a * b * c := by
    apply (compare hd hu hsp hs he f g hf hg).trans
    have ap := hpf.trans_le hA
    have bp := hpg.trans_le hB
    gcongr
  calc
    _ = ((s - 1) ^ 2) * Z E s ^ 2 := by ring
    _ ≤ (s - 1) ^ 2 * (Z K s * a * b * c) := mul_le_mul_of_nonneg_left hbnd (sq_nonneg _)
    _ = _ := by ring

private theorem get_chars (hn : ¬IndexBound K E) :
    ∃ f g : Char K, Ok E f ∧ Ok E g ∧ f ≠ 1 ∧ g ≠ 1 ∧ f * g ≠ 1 := by
  classical
  let N := good K E
  let G := ClassGroup (𝓞 K) ⧸ N
  let V := Additive G
  let q := QuotientGroup.mk' N
  have hv (v : V) : (2 : ℕ) • v = 0 := by
    obtain ⟨a, ha⟩ := QuotientGroup.mk'_surjective N v.toMul
    obtain ⟨J, hJ⟩ := ClassGroup.mk0_surjective a
    apply Additive.toMul.injective
    rw [two_smul, toMul_add, ← ha, ← map_mul]
    apply (QuotientGroup.eq_one_iff _).mpr
    refine ⟨J * J, ?_, by rw [map_mul, hJ]⟩
    intro P _
    rw [mult_mul]; exact ⟨_, rfl⟩
  letI : Module (ZMod 2) V := AddCommGroup.zmodModule hv
  let d := Module.finrank (ZMod 2) V
  have hd : 1 < d := by
    have h : 2 < Nat.card G := lt_of_not_ge hn
    have he : Nat.card V = 2 ^ d := by
      rw [Module.natCard_eq_pow_finrank (K := ZMod 2), Nat.card_eq_fintype_card (α := ZMod 2),
          ZMod.card]
    rw [show Nat.card G = Nat.card V from Nat.card_congr Additive.ofMul, he] at h
    exact (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp h
  let i : Fin d := ⟨0, by omega⟩
  let j : Fin d := ⟨1, hd⟩
  let e : V ≃ₗ[ZMod 2] (Fin d → ZMod 2) := (Module.finBasis (ZMod 2) V).equivFun
  let sign (k : ZMod 2) : ℝ := if k = 0 then 1 else -1
  have hsign (a b : ZMod 2) : sign (a + b) = sign a * sign b := by
    have h (x : ZMod 2) : x = 0 ∨ x = 1 := by revert x; decide
    rcases h a with rfl | rfl <;> rcases h b with rfl | rfl <;>
      norm_num [sign, show (1 : ZMod 2) + 1 = 0 by decide] <;> decide
  let f (k : Fin d) : Char K := {
    toFun := fun a => sign (e (Additive.ofMul (q a)) k)
    map_one' := by simp [sign]
    map_mul' := fun x y => by rw [map_mul, ofMul_mul, map_add, Pi.add_apply, hsign] }
  have hok (k) : Ok E (f k) := by
    constructor
    · intro a; change sign _ = 1 ∨ sign _ = -1; unfold sign; split <;> simp
    · intro a ha
      have he : q a = 1 := (QuotientGroup.eq_one_iff _).mpr ha
      change sign (e (Additive.ofMul (q a)) k) = 1
      simp [he, sign]
  have hit (k : Fin d) : ∃ a : ClassGroup (𝓞 K), ∀ l, f l a = if k = l then -1 else 1 := by
    obtain ⟨v, hv⟩ := e.surjective (fun l => if k = l then 1 else 0)
    obtain ⟨a, ha⟩ := QuotientGroup.mk'_surjective N v.toMul
    refine ⟨a, fun l => ?_⟩
    change sign (e (Additive.ofMul (q a)) l) = _
    rw [ha, ofMul_toMul, hv]; by_cases h : k = l <;> simp [sign, h]
  obtain ⟨a, ha⟩ := hit i
  obtain ⟨b, hb⟩ := hit j
  have hij : i ≠ j := fun he => by have := congrArg Fin.val he; change 0 = 1 at this; omega
  refine ⟨f i, f j, hok _, hok _, ?_, ?_, ?_⟩
  · intro he; have := ha i; rw [he] at this; norm_num at this
  · intro he; have := hb j; rw [he] at this; norm_num at this
  · intro he; have h := DFunLike.congr_fun he a
    rw [MonoidHom.mul_apply, ha, ha] at h; norm_num [hij] at h

private theorem first_of_L (hb : ∀ (K : Type) [Field K] [NumberField K] [IsTotallyReal K],
    BoundedL K) : FirstAll := by
  intro F L f l nf nl a g tr tr' hd hu
  exact first_of_index (index_of_bounded hd hu (hb F) get_chars)

/-- `First` holds for every unramified quadratic extension of totally real number fields. -/
theorem firstAll : FirstAll :=
  first_of_L fun K _ _ _ => LBound.done K

end

end MathlibExt.NumberTheory.MartinetTotallyRealTowers.Internal.SUnits
