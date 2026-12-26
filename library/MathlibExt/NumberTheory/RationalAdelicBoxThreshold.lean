/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.NumberField.IdeleNorm
import Mathlib.NumberTheory.Padics.HeightOneSpectrum
import Mathlib.Data.Int.Interval
import Mathlib.Tactic

/-!
# Rational points inside idele boxes

Each finite valuation imposes an integral lower bound on the multiplicity of its rational
prime. Their product generates the one-dimensional rational lattice defined by the finite
conditions. The remaining condition cuts a closed interval in this lattice.
-/

noncomputable section
namespace MathlibExt.NumberTheory
open NumberField IsDedekindDomain HeightOneSpectrum Rat.HeightOneSpectrum WithZero
open scoped NumberField
private abbrev O := 𝓞 ℚ
private abbrev V := HeightOneSpectrum O
private abbrev Idl := TopologicalIdeleGroup O ℚ
private def gen (v : V) : ℚ := natGenerator v
private lemma positive (v : V) : 0 < gen v := Nat.cast_pos.mpr (prime_natGenerator v).pos
private lemma genSpan (v : V) : v.asIdeal=Ideal.span {(natGenerator v:O)} := by
  let e := Rat.IsIntegralClosure.intEquiv O
  have H := span_natGenerator v
  have h : Ideal.map e.toRingHom v.asIdeal = Ideal.map e.toRingHom (Ideal.span {(natGenerator v:O)}) := by
    rw [Ideal.map_span,Set.image_singleton,map_natCast]; exact H.symm
  have hh := congrArg (Ideal.comap e.toRingHom) h
  rw [Ideal.comap_map_of_bijective _ e.bijective,Ideal.comap_map_of_bijective _ e.bijective] at hh
  exact hh
open scoped Classical in
private lemma valGen (v w : V) : v.valuation ℚ (gen w) = if v=w then exp (-1:ℤ) else 1 := by
  classical
  rw [show gen w=algebraMap O ℚ (natGenerator w:O) by simp [gen],valuation_of_algebraMap]
  split_ifs with h
  · subst w
    exact v.intValuation_singleton (Nat.cast_ne_zero.mpr (prime_natGenerator v).ne_zero) (genSpan v)
  · apply intValuation_eq_one_iff.mpr; intro mem
    have le : w.asIdeal ≤ v.asIdeal := genSpan w ▸ (Ideal.span_singleton_le_iff_mem _).mpr mem
    exact h (HeightOneSpectrum.ext ((w.isMaximal.eq_of_le v.isPrime.ne_top le).symm))
private def vcomp (a : Idl) (v : V) := Valued.v (a.2 v : v.adicCompletion ℚ)
private lemma compnz (a : Idl) (v : V) : vcomp a v ≠ 0 :=
  (Valuation.ne_zero_iff _).mpr (a.2 v).ne_zero
private lemma finSupport (a : Idl) : (Function.mulSupport (vcomp a)).Finite := by
  have h := a.2.2; rw [Filter.eventually_cofinite] at h; apply h.subset
  intro v hv; change ¬ _; intro hu
  have H := (NumberField.mem_localIntegralUnitSubgroup (R := O) (K := ℚ)).mp hu
  have h1 : vcomp a v ≤ 1 := H.1
  have h2' : Valued.v (((a.2 v)⁻¹ : (v.adicCompletion ℚ)ˣ) : v.adicCompletion ℚ) ≤ 1 := H.2
  have h2 : (vcomp a v)⁻¹ ≤ 1 := by simpa only [vcomp,Units.val_inv_eq_inv_val,map_inv₀] using h2'
  exact hv (le_antisymm h1 ((inv_le_one₀ (pos_iff_ne_zero.mpr (compnz a v))).mp h2))
private def scale (a : Idl) := ∏ v ∈ (finSupport a).toFinset, (gen v)^(-log (vcomp a v))
private lemma scalePos (a : Idl) : 0<scale a := Finset.prod_pos (fun v _ ↦ zpow_pos (positive v) _)
private lemma valScale (a : Idl) (v : V) : v.valuation ℚ (scale a)=vcomp a v := by
  classical
  rw [scale,map_prod]; simp_rw [map_zpow₀,valGen]; by_cases h : v∈(finSupport a).toFinset
  · rw [Finset.prod_eq_single v];
    · simp [← exp_zsmul,compnz]
    · intro w _ hw; simp [Ne.symm hw]
    · simp [h]
  · have he : vcomp a v=1 := by simpa using h
    rw [he]; apply Finset.prod_eq_one; intro w hw; simp [show v≠w by rintro rfl; contradiction]
private lemma normScale (a : Idl) (v : V) :
    ‖FinitePlace.embedding v (scale a)‖ = ‖(a.2 v : v.adicCompletion ℚ)‖ := by
  rw [FinitePlace.norm_embedding',FinitePlace.norm_def,valScale]; rfl
private lemma finiteTest (a : Idl) (x : ℚ) :
    (∀ v : V, ‖FinitePlace.embedding v x‖ ≤ ‖(a.2 v : v.adicCompletion ℚ)‖) ↔
      ∃ k : ℤ, x=scale a*k := by
  have c0 := (scalePos a).ne'; constructor
  · intro H
    have small (v : V) : v.valuation ℚ (x/scale a) ≤ 1 := by
      have B := H v; rw [← normScale] at B
      have nz := (FinitePlace.embedding v).injective.ne c0
      have b : ‖FinitePlace.embedding v (x/scale a)‖ ≤ 1 := by
        rw [map_div₀,norm_div,div_le_one (norm_pos_iff.mpr (by simpa using nz))]; exact B
      have b' := Valued.toNormedField.norm_le_one_iff.mp b
      exact (adicCompletion.valued_coe ℚ v (x / scale a)) ▸ b'
    obtain ⟨z,hz⟩ := mem_integers_of_valuation_le_one (R := O) ℚ (x/scale a) small
    refine ⟨Rat.ringOfIntegersEquiv z,?_⟩
    have zz := Rat.ringOfIntegersEquiv_apply_coe z
    rw [zz]; change x=scale a * algebraMap O ℚ z; rw [hz]; field_simp
  · rintro ⟨k,rfl⟩ v
    rw [map_mul,norm_mul,←normScale a v]
    apply mul_le_of_le_one_right (norm_nonneg _)
    simpa using (FinitePlace.norm_le_one ℚ v (k:O))
private def boundR (a : Idl) : ℝ := ‖(a.1 Rat.infinitePlace : Rat.infinitePlace.Completion)‖
private lemma realNorm (a : Idl) : a.adelicNorm ℚ = boundR a / (scale a:ℝ) := by
  let u := Units.mk0 (scale a) (scalePos a).ne'
  have h := TopologicalIdeleGroup.adelicNorm_principalEmbedding ℚ u
  rw [TopologicalIdeleGroup.adelicNorm_apply] at h ⊢
  have fi :
      (fun v : V ↦ ‖((TopologicalIdeleGroup.principalEmbedding O ℚ u).2 v : v.adicCompletion ℚ)‖)=
      (fun v : V ↦ ‖(a.2 v:v.adicCompletion ℚ)‖) := funext (normScale a)
  rw [fi] at h
  have mult : Rat.infinitePlace.mult=1 := Rat.isReal_infinitePlace.mult_eq_one
  rw [Fintype.prod_unique] at h ⊢
  rw [show (default : InfinitePlace ℚ) = Rat.infinitePlace from Subsingleton.elim _ _] at h ⊢
  rw [TopologicalIdeleGroup.principalEmbedding_fst,
    TopologicalIdeleGroup.infinitePrincipalEmbedding_apply,
    Units.coe_map] at h
  change ‖algebraMap ℚ Rat.infinitePlace.Completion (scale a)‖ ^ Rat.infinitePlace.mult * _ = 1 at h
  rw [eq_ratCast] at h
  rw [mult,pow_one,NumberField.InfinitePlace.Completion.Rat.norm_infinitePlace_completion,
    abs_of_pos (scalePos a)] at h
  change boundR a ^ Rat.infinitePlace.mult * _ = _; rw [mult,pow_one]
  have c : (0:ℝ)<scale a := by exact_mod_cast scalePos a
  apply (eq_div_iff c.ne').mpr; linear_combination (norm := ring) (boundR a)*h

/-- **Rational points in a closed adelic box.** Let $a$ be an idele of $\mathbb{Q}$ with adelic
norm $M$, and let its box be the set of $x \in \mathbb{Q}$ with $\|x\|_v \le \|a_v\|_v$ at every
finite place $v$ and $|x| \le \|a_\infty\|_\infty$ at the real place. There is a rational $c > 0$
such that the $x \in \mathbb{Q}$ with $\|x\|_v \le \|a_v\|_v$ at every finite place $v$ are
exactly the integer multiples of $c$, and the box consists exactly of the $ck$ with
$k \in \mathbb{Z}$ and $|k| \le M$. The box has $2\lfloor M \rfloor + 1$ elements, and it
contains a nonzero element if and only if $M \ge 1$.

Source: Andrew V. Sutherland, MIT 18.785 *Number Theory I*, Fall 2021, Lecture 25,
Lemma 25.14, p. 9, <https://math.mit.edu/classes/18.785/2021fa/LectureNotes25.pdf>.
The sharp closed-box count over the rationals is derived here. -/
public theorem rational_adelic_box_principal_points_and_sharp_threshold
    (a : TopologicalIdeleGroup (𝓞 ℚ) ℚ) :
    let box := {x : ℚ | (∀ v : HeightOneSpectrum (𝓞 ℚ),
      ‖FinitePlace.embedding v x‖ ≤ ‖(a.2 v : v.adicCompletion ℚ)‖) ∧
      |(x:ℝ)| ≤ ‖(a.1 Rat.infinitePlace : Rat.infinitePlace.Completion)‖}
    let M := TopologicalIdeleGroup.adelicNorm ℚ a
    ∃ c : ℚ, 0 < c ∧
      (∀ x : ℚ, (∀ v : HeightOneSpectrum (𝓞 ℚ),
        ‖FinitePlace.embedding v x‖ ≤ ‖(a.2 v : v.adicCompletion ℚ)‖) ↔ ∃ k : ℤ, x = c * k) ∧
      (∀ x : ℚ, x ∈ box ↔ ∃ k : ℤ, x = c * k ∧ |(k:ℝ)| ≤ M) ∧
      Nat.card box = 2 * ⌊M⌋₊ + 1 ∧ ((∃ x ∈ box, x ≠ 0) ↔ 1 ≤ M) := by
  classical
  intro box M; let c := scale a
  have cp : (0:ℝ)<c := by exact_mod_cast scalePos a
  have Mdef : M = boundR a / (c:ℝ) := realNorm a
  have Mpos : 0 ≤ M := Mdef ▸ div_nonneg (norm_nonneg _) cp.le
  have mem (x : ℚ) : x ∈ box ↔ ∃ k : ℤ, x=c*k ∧ |(k:ℝ)| ≤ M := by
    change (_ ∧ |(x:ℝ)| ≤ boundR a) ↔ _; rw [finiteTest]
    constructor
    · rintro ⟨⟨k,rfl⟩,hr⟩; refine ⟨k,rfl,?_⟩; rw [Mdef,le_div_iff₀ cp]
      simpa [c,abs_mul,abs_of_pos cp,mul_comm] using hr
    · rintro ⟨k,rfl,h⟩; refine ⟨⟨k,rfl⟩,?_⟩; rw [Mdef,le_div_iff₀ cp] at h
      simpa [c,abs_mul,abs_of_pos cp,mul_comm] using h
  let N := ⌊M⌋₊
  have cond (k : ℤ) : |(k:ℝ)| ≤ M ↔ k∈Finset.Icc (-(N:ℤ)) N := by
    rw [Finset.mem_Icc,←Int.cast_abs,← Int.le_floor]
    simp [N,Int.natCast_floor_eq_floor Mpos,abs_le]
  have bij : Function.Bijective (fun k : Finset.Icc (-(N:ℤ)) N ↦ (⟨c*(k:ℤ),
      (mem _).mpr ⟨k,rfl,(cond _).mpr k.2⟩⟩ : box)) := by
    constructor
    · intro x y h; apply Subtype.ext
      exact_mod_cast mul_left_cancel₀ (scalePos a).ne' (congrArg Subtype.val h)
    · rintro ⟨x,hx⟩; obtain ⟨k,rfl,hk⟩ := (mem x).mp hx; exact ⟨⟨k,(cond _).mp hk⟩,rfl⟩
  refine ⟨c,scalePos a,finiteTest a,mem,?_,?_⟩
  · rw [←Nat.card_congr (Equiv.ofBijective _ bij),Nat.card_eq_fintype_card,Fintype.card_coe,
      Int.card_Icc]; omega
  · constructor
    · rintro ⟨x,hx,nz⟩; obtain ⟨k,rfl,hk⟩ := (mem x).mp hx
      have k0 : k≠0 := fun h ↦ nz (by simp [h])
      have ho : 1 ≤ |k| := by have := abs_pos.mpr k0; omega
      exact le_trans (by exact_mod_cast ho) hk
    · intro h; exact ⟨c,(mem c).mpr ⟨1,by simp,by simpa using h⟩,(scalePos a).ne'⟩

end MathlibExt.NumberTheory
end
