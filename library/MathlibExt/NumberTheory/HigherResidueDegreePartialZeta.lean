/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.NumberField.PartialDedekindZeta
public import Mathlib.Analysis.Normed.Module.MultipliableUniformlyOn
import MathlibExt.RingTheory.DedekindDomain.RamificationBounds
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.PSeries
import Mathlib.NumberTheory.NumberField.Completion.FinitePlace
import Mathlib.Tactic

/-!
# The Euler product over higher-degree primes

There are at most as many primes above each rational prime as the field degree. Their
norms in residue degree at least two are at least its square. This gives a summable
majorant on every half-plane strictly to the right of the half line.
-/

namespace MathlibExt.NumberTheory
open NumberField IsDedekindDomain Module Filter Set
open scoped Topology
noncomputable section
variable (K : Type*) [Field K] [NumberField K]
private abbrev O := 𝓞 K
private abbrev V := HeightOneSpectrum (O K)
private abbrev High := {v : V K // 2 ≤ v.asIdeal.inertiaDeg ℤ}
private def below (v : V K) : ℕ := (Submodule.IsPrincipal.generator (v.asIdeal.under ℤ)).natAbs
omit [NumberField K] in
private lemma under (v : V K) : v.asIdeal.under ℤ = Ideal.span {((below K v:ℕ):ℤ)} := by
  rw [below,Int.span_natAbs,Ideal.span_singleton_generator]
private lemma primeBelow (v : V K) : (below K v).Prime := by
  have h : v.asIdeal.under ℤ ≠ ⊥ := by
    intro e; have z : (v.asIdeal.absNorm:ℤ) ∈ v.asIdeal.under ℤ := by
      rw [Ideal.under_def,Ideal.mem_comap,algebraMap_int_eq,map_natCast]; exact Ideal.absNorm_mem _
    rw [e,Ideal.mem_bot,Int.natCast_eq_zero] at z; exact v.ne_bot (Ideal.absNorm_eq_zero_iff.mp z)
  have hp := Ideal.IsPrime.under ℤ v.asIdeal
  exact Int.prime_iff_natAbs_prime.mp (Submodule.IsPrincipal.prime_generator_of_isPrime _ h)
private lemma major (t : ℝ) (ht : 1 / 2 < t) :
    Summable (fun v : High K ↦ (v.val.asIdeal.absNorm:ℝ)^(-t)) := by
  classical
  let f := fun v : High K ↦ below K v.val
  let fiber := fun p : ℕ ↦ {v : High K // f v = p}
  have fiberBound (p : ℕ) : Finite (fiber p) ∧ Nat.card (fiber p) ≤ finrank ℚ K := by
    by_cases H : Nonempty (fiber p)
    · obtain ⟨v⟩ := H; have hp : p.Prime := v.2 ▸ primeBelow K v.1.1
      let P := Ideal.span {(p:ℤ)}; have hP : P ≠ ⊥ := Ideal.span_singleton_eq_bot.not.mpr
        (Int.natCast_ne_zero.mpr hp.ne_zero)
      have lie (w : fiber p) : w.1.1.asIdeal.LiesOver P := ⟨by
        rw [under]; exact congrArg (fun k : ℕ ↦ Ideal.span {(k:ℤ)}) w.2.symm⟩
      have l₀ := lie v
      have mp : P.IsMaximal :=
        (Ideal.isPrime_of_prime (Ideal.prime_span_singleton_iff.mpr
          (Nat.prime_iff_prime_int.mp hp))).isMaximal hP
      let T := primesOverFinset P (O K)
      let g (w : fiber p) : T :=
        ⟨w.1.1.asIdeal,(mem_primesOverFinset_iff hP _).mpr ⟨w.1.1.isPrime,lie w⟩⟩
      have inj : Function.Injective g := fun x y h ↦ Subtype.ext (Subtype.ext
        (HeightOneSpectrum.ext (congrArg Subtype.val h)))
      refine ⟨Finite.of_injective _ inj,(Nat.card_le_card_of_injective _ inj).trans ?_⟩
      have b :=
        (Ideal.ramification_inertia_card_mem_Icc_of_isFractionRing ℚ K P v.1.1.asIdeal).2.2.2
      rw [← coe_primesOverFinset hP (O K),Set.ncard_coe_finset] at b
      have hcard : Nat.card T = T.card := by rw [Nat.card_eq_fintype_card,Fintype.card_coe]
      exact hcard.le.trans b
    · have emp : IsEmpty (fiber p) := not_nonempty_iff.mp H
      exact ⟨inferInstance,by rw [Nat.card_of_isEmpty]; omega⟩
  have terms (v : High K) : (v.val.asIdeal.absNorm:ℝ)^(-t) ≤ (f v:ℝ)^(-(2*t)) := by
    let p := f v; have hp := primeBelow K v.val
    have lie : v.val.asIdeal.LiesOver (Ideal.span {(p:ℤ)}) := ⟨(under K v.val).symm⟩
    have N : p^v.val.asIdeal.inertiaDeg ℤ = v.val.asIdeal.absNorm := by
      simpa using Ideal.natAbs_pow_inertiaDeg (p:ℤ) v.val.asIdeal
    rw [show -(2*t)=(2:ℝ)*(-t) by ring,Real.rpow_mul (Nat.cast_nonneg _)];
    have pp : (0:ℝ)<f v := by exact_mod_cast hp.pos
    rw [Real.rpow_two]; apply Real.rpow_le_rpow_of_nonpos (sq_pos_of_pos pp) _ (by linarith)
    rw [← N]; push_cast; exact pow_le_pow_right₀
      (by exact_mod_cast hp.one_le : (1:ℝ) ≤ p) v.2
  have big : Summable fun v : High K ↦ (f v:ℝ)^(-(2*t)) := by
    apply (summable_partition (by intro i; positivity) (s := fun p ↦ {v : High K | f v=p})
      (fun v ↦ ⟨f v,rfl,fun _ h ↦ h.symm⟩)).mpr
    refine ⟨fun p ↦ ?_,?_⟩
    · have finiteF := (fiberBound p).1
      let ft := Fintype.ofFinite (fiber p); exact (hasSum_fintype _).summable
    · have z := (Real.summable_nat_rpow.mpr (by linarith : -(2*t) < -1)).mul_left (finrank ℚ K:ℝ)
      apply z.of_nonneg_of_le (fun p ↦ tsum_nonneg fun _ ↦ by positivity); intro p
      have fin := (fiberBound p).1; let ft := Fintype.ofFinite (fiber p)
      change (∑' w : fiber p, (f w.1:ℝ)^(-(2*t))) ≤ _
      simp_rw [fun w : fiber p ↦ w.property]; rw [tsum_fintype]; simp only [Finset.sum_const,
      Finset.card_univ,nsmul_eq_mul]; gcongr
      simpa [Nat.card_eq_fintype_card] using (fiberBound p).2
  exact big.of_nonneg_of_le (fun _ ↦ by positivity) terms

/-- **Higher residue degrees give a holomorphic nonvanishing Euler product past one half.**
For a number field $K$, the Euler product $\prod_{\mathfrak p}(1-N\mathfrak p^{-s})^{-1}$ over the
primes $\mathfrak p$ of residue degree at least two converges locally uniformly on each half-plane
$\operatorname{Re}s>t$ with $t>1/2$, and its value there is holomorphic and nonzero. There is no
assertion on the line $\operatorname{Re}s=1/2$.

Source: Andrew V. Sutherland, MIT 18.785 *Number Theory I*, Fall 2021, Lecture 21,
proof of Proposition 21.14(d), p. 8,
<https://math.mit.edu/classes/18.785/2021fa/LectureNotes21.pdf>. Local uniform convergence
and nonvanishing throughout the half-plane are derived here from the comparison argument.
-/
public theorem higher_residue_degree_partial_zeta_holomorphic_nonvanishing :
    let S := {v : HeightOneSpectrum (𝓞 K) | 2 ≤ v.asIdeal.inertiaDeg ℤ}
    ∀ t : ℝ, 1 / 2 < t →
      HasProdLocallyUniformlyOn (fun v : S ↦ fun s : ℂ ↦
        (1 - (v.1.asIdeal.absNorm:ℂ)^(-s))⁻¹) (NumberField.partialDedekindZeta K S)
        {s : ℂ | t < s.re} ∧
      ∀ s : ℂ, t < s.re → AnalyticAt ℂ (NumberField.partialDedekindZeta K S) s ∧
        NumberField.partialDedekindZeta K S s ≠ 0 := by
  intro S t ht
  let U := {s : ℂ | t < s.re}
  have op : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  let q := fun (v : S) (s : ℂ) ↦ (v.1.asIdeal.absNorm:ℂ)^(-s)
  have N (v : S) : (1:ℝ) < v.1.asIdeal.absNorm := by
    exact_mod_cast HeightOneSpectrum.one_lt_absNorm v.1
  have bound (v : S) (s : ℂ) (hs : s ∈ U) : ‖q v s‖ ≤ (v.1.asIdeal.absNorm:ℝ)^(-t) := by
    rw [show q v s = ((v.1.asIdeal.absNorm:ℝ):ℂ)^(-s) by simp [q],
      Complex.norm_cpow_eq_rpow_re_of_pos (by linarith [N v]),Complex.neg_re]
    exact Real.rpow_le_rpow_of_exponent_le (N v).le (neg_le_neg hs.le)
  let b : ℝ := (2:ℝ)^(-t)
  have b1 : b<1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have small (v : S) (s : ℂ) (hs : s ∈ U) : ‖q v s‖ ≤ b := (bound v s hs).trans <|
    Real.rpow_le_rpow_of_nonpos (by norm_num)
      (by exact_mod_cast HeightOneSpectrum.one_lt_absNorm v.1) (by linarith)
  let g := fun (v:S) (s:ℂ) ↦ (1-q v s)⁻¹-1
  have nz (v : S) (s : ℂ) (hs : s∈U) : 1-q v s ≠ 0 := by
    have nn := (small v s hs).trans_lt b1; intro h
    rw [← sub_eq_zero.mp h,norm_one] at nn; exact lt_irrefl _ nn
  have gf (v : S) : DifferentiableOn ℂ (g v) U := by
    have d : Differentiable ℂ (q v) := differentiable_id.neg.const_cpow <| by
      left; exact_mod_cast (Ideal.absNorm_eq_zero_iff.not.mpr v.1.ne_bot)
    exact (((differentiableOn_const (c := (1:ℂ))).sub d.differentiableOn).inv (nz v)).sub
      (differentiableOn_const (c := (1:ℂ)))
  have dom (v : S) (s : ℂ) (hs : s∈U) : ‖g v s‖ ≤ (v.1.asIdeal.absNorm:ℝ)^(-t)/(1-b) := by
    have eq : g v s=q v s/(1-q v s) := by dsimp [g]; field_simp [nz v s hs]; ring
    rw [eq,norm_div]
    apply div_le_div₀ (Real.rpow_nonneg (Nat.cast_nonneg _) _) (bound v s hs) (sub_pos.mpr b1)
    have h := norm_sub_norm_le (1:ℂ) (q v s); rw [norm_one] at h; linarith [small v s hs]
  have su := (major K t ht).div_const (1-b)
  have su' : Summable (fun v : S ↦ (v.1.asIdeal.absNorm:ℝ)^(-t)/(1-b)) := su
  have lp := Summable.hasProdLocallyUniformlyOn_one_add op su' (.of_forall dom)
    (fun v ↦ (gf v).continuousOn)
  have hp : HasProdLocallyUniformlyOn (fun v : S ↦ fun s : ℂ ↦ (1-q v s)⁻¹)
      (NumberField.partialDedekindZeta K S) U := by
    change HasProdLocallyUniformlyOn _ (fun z ↦ ∏' v : S, (1-q v z)⁻¹) U
    simpa only [g,add_sub_cancel] using lp
  refine ⟨hp,fun s hs ↦ ⟨?_,?_⟩⟩
  · apply DifferentiableOn.analyticAt _ (op.mem_nhds hs)
    apply TendstoLocallyUniformlyOn.differentiableOn hp _ op
    exact .of_forall fun T ↦ DifferentiableOn.fun_finsetProd fun v _ ↦
      by simpa [g] using (differentiableOn_const (c := (1:ℂ))).add (gf v)
  · have hn := tprod_one_add_ne_zero_of_summable (f := fun v : S ↦ g v s)
      (fun v ↦ by simpa [g] using inv_ne_zero (nz v s hs))
      (su.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun v ↦ dom v s hs))
    simpa [NumberField.partialDedekindZeta,g,q] using hn

end
end MathlibExt.NumberTheory
