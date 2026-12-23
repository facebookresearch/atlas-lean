/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.NumberField.AdeleRing
public import Mathlib.NumberTheory.Padics.HeightOneSpectrum
import MathlibExt.NumberTheory.Padics.SumTwoSquares
import Mathlib.NumberTheory.NumberField.InfinitePlace.TotallyRealComplex
import Mathlib.Tactic

/-!
# Detecting two components of a rational adele by a ternary form

The odd-place representations are chosen integral whenever the input is integral. At the
exceptional finite place we use a rational multiple close to minus one and reduce normalized
coordinates modulo eight. This avoids any classification of ternary forms.
-/

namespace MetaMathlibExt
open NumberField Ideal IsDedekindDomain Rat.HeightOneSpectrum Filter
open scoped BigOperators
noncomputable section

private def three {R : Type*} [CommRing R] (s : Fin 3 → R) := s 0 ^ 2 + s 1 ^ 2 + s 2 ^ 2
private theorem three_map {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (s : Fin 3 → R) :
    f (three s) = three (fun i ↦ f (s i)) := by simp [three]

-- A unit modulo an odd prime is a sum of two squares, by the public criteria of `SumTwoSquares`.
private lemma unitSumTwoSquares {p : ℕ} [Fact p.Prime] (hp : p ≠ 2) {u : ℤ_[p]}
    (hu : PadicInt.toZMod u ≠ 0) : ∃ x y : ℤ_[p], x ^ 2 + y ^ 2 = u := by
  have hodd : p % 4 = 1 ∨ p % 4 = 3 := by
    rcases Nat.Prime.eq_two_or_odd (Fact.out : p.Prime) with h | h
    · exact absurd h hp
    · omega
  rcases hodd with h | h
  · exact PadicInt.exists_sq_add_sq_of_mod_four_eq_one h u
  · have hu0 : u ≠ 0 := by rintro rfl; exact hu (map_zero _)
    refine (PadicInt.exists_sq_add_sq_iff_even_valuation h hu0).2 ?_
    have hv : u.valuation = 0 := by
      by_contra hv
      apply hu
      rw [PadicInt.unitCoeff_spec hu0, map_mul, map_pow, map_natCast, ZMod.natCast_self,
        zero_pow hv, mul_zero]
    simp [hv]

private lemma oddIntegral {p : ℕ} [Fact p.Prime] (hp : p ≠ 2) (t : ℤ_[p]) :
    ∃ v : Fin 3 → ℤ_[p], three v = t := by
  by_cases h : PadicInt.toZMod t = 0
  · have nz : PadicInt.toZMod (t-1) ≠ 0 := by simp [h]
    obtain ⟨a,b,e⟩ := unitSumTwoSquares hp nz
    exact ⟨![a,b,1],by change a^2+b^2+1^2=t; linear_combination e⟩
  · obtain ⟨a,b,e⟩ := unitSumTwoSquares hp h
    exact ⟨![a,b,0],by simpa [three] using e⟩

private lemma oddLocal {p : ℕ} [Fact p.Prime] (hp : p ≠ 2) (t : ℚ_[p]) :
    ∃ v : Fin 3 → ℚ_[p], three v = t ∧ (‖t‖≤1 → ∀ i, ‖v i‖≤1) := by
  by_cases h : ‖t‖≤1
  · obtain ⟨v,e⟩ := oddIntegral hp ⟨t,h⟩
    exact ⟨fun i ↦ v i,congrArg Subtype.val e,fun _ i ↦ (v i).2⟩
  · have h0 : t≠0 := by rintro rfl; simp at h
    have inv : ‖t⁻¹‖≤1 := by rw [norm_inv]; exact inv_le_one_of_one_le₀ (le_of_lt (lt_of_not_ge h))
    obtain ⟨v,e⟩ := oddIntegral hp ⟨t⁻¹,inv⟩
    refine ⟨fun i ↦ t * v i,?_,fun h' ↦ (h h').elim⟩
    have E := congrArg Subtype.val e
    change (v 0 : ℚ_[p])^2 + (v 1 : ℚ_[p])^2 + (v 2 : ℚ_[p])^2 = t⁻¹ at E
    dsimp [three]; field_simp at E; linear_combination t * E

set_option maxRecDepth 12000 in
private theorem modEight : ∀ a : Fin 4 → ZMod (2^3), (∃ i, a i=1) →
    (∑ i, a i ^ 2) ≠ 0 := by decide +kernel

private theorem dyadic {x : ℚ_[2]} (hx : x ≠ 0) : ∃ c : ℚ, ¬∃ s : Fin 3 → ℚ_[2],
    three s = c*x := by
  have nx : 0<‖x‖ := norm_pos_iff.mpr hx
  obtain ⟨c,hc⟩ := Metric.denseRange_iff.mp (Padic.denseRange_ratCast (p:=2))
    (-x⁻¹) (1/(8*‖x‖)) (by positivity)
  have near : ‖(c:ℚ_[2])*x+1‖ < 1/8 := by
    have e : (c:ℚ_[2])*x+1 = ((c:ℚ_[2])-(-x⁻¹))*x := by field_simp; ring
    rw [e,norm_mul]; rw [dist_comm,dist_eq_norm] at hc
    have H := (lt_div_iff₀ (show 0<8*‖x‖ by positivity)).mp hc
    linarith
  refine ⟨c,?_⟩; rintro ⟨s,e⟩
  let d : Fin 4 → ℚ_[2] := Fin.cons 1 s
  have sum : (∑ i, d i^2) = (c:ℚ_[2])*x+1 := by
    rw [Fin.sum_univ_four]; change 1^2+s 0^2+s 1^2+s 2^2=_
    dsimp [three] at e; linear_combination e
  obtain ⟨i,_,hi⟩ := Finset.exists_max_image Finset.univ (fun j ↦ ‖d j‖) Finset.univ_nonempty
  have one : 1≤‖d i‖ := by simpa [d] using hi 0 (Finset.mem_univ _)
  have pos : 0<‖d i‖ := lt_of_lt_of_le zero_lt_one one
  let v (j : Fin 4) : ℤ_[2] := ⟨d j/d i, by
    change ‖d j/d i‖ ≤ 1; rw [norm_div]; exact (div_le_one pos).mpr (hi j (Finset.mem_univ _))⟩
  have vi : v i=1 := Subtype.ext (div_self (norm_pos_iff.mp pos))
  let w := ∑ j, v j^2
  have val : (w:ℚ_[2]) = ((c:ℚ_[2])*x+1)/(d i)^2 := by
    rw [←sum, Finset.sum_div]; change ((∑ j, v j^2 : ℤ_[2]):ℚ_[2]) = _
    rw [Fin.sum_univ_four,Fin.sum_univ_four]
    change (d 0/d i)^2+(d 1/d i)^2+(d 2/d i)^2+(d 3/d i)^2 = _
    ring
  have small : ‖w‖≤(2:ℝ)^(-(3:ℤ)) := by
    change ‖(w:ℚ_[2])‖≤_; rw [val,norm_div,norm_pow]; norm_num
    nlinarith [sq_nonneg (‖d i‖-1), norm_nonneg ((c:ℚ_[2])*x+1),
      (div_le_div_of_nonneg_left (norm_nonneg ((c:ℚ_[2])*x+1)) (by norm_num : (0:ℝ)<1)
        (show 1 ≤ ‖d i‖^2 by nlinarith))]
  have zero : PadicInt.toZModPow 3 w=0 := by
    rw [←RingHom.mem_ker,PadicInt.ker_toZModPow,←PadicInt.norm_le_pow_iff_mem_span_pow]; exact small
  apply modEight (fun j ↦ PadicInt.toZModPow 3 (v j)) ⟨i,by rw [vi,map_one]⟩
  simpa only [w,map_sum,map_pow] using zero

private lemma finiteRep (v : HeightOneSpectrum ℤ) (t : v.adicCompletion ℚ)
    (bad : natGenerator v = 2 → t = 0) : ∃ s : Fin 3 → v.adicCompletion ℚ, three s=t ∧
      (t∈v.adicCompletionIntegers ℚ → ∀ i, s i∈v.adicCompletionIntegers ℚ) := by
  by_cases h : natGenerator v=2
  · exact ⟨0,by simp [three,bad h],fun _ _ ↦ (v.adicCompletionIntegers ℚ).zero_mem⟩
  let e := adicCompletion.padicEquiv v
  let p := (primesEquiv v).val
  have fp : Fact p.Prime := ⟨(primesEquiv v).2⟩
  obtain ⟨a,ha,integ⟩ := oddLocal (p:=p) h (e t)
  refine ⟨fun i ↦ e.symm (a i),e.injective ?_,?_⟩
  · change e (three (fun i ↦ e.symm (a i))) = e t
    simpa [three] using ha
  · intro ht i
    obtain ⟨z,hz,eq⟩ := (adicCompletion.padicEquiv_bijOn v).surjOn
      (integ ((adicCompletion.padicEquiv_bijOn v).mapsTo ht) i)
    change e.symm (a i) ∈ v.adicCompletionIntegers ℚ
    rw [show e.symm (a i) = z from e.symm_apply_eq.mpr eq.symm]; exact hz

/-- **Three-square tests on rational multiples detect two components of an adele.**
The set of $x\in\mathbb A_{\mathbb Q}$ such that $cx$ is a sum of three squares in $\mathbb
A_{\mathbb Q}$ for every $c\in\mathbb Q$ is exactly the kernel of the projection $\mathbb A_{\mathbb
Q}\to\mathbb R\times\mathbb Q_2$. The witnesses at almost all finite places are integral.

The statement is posed as an exercise in the source. The local representation, dyadic
obstruction, and restricted-product proof are derived here.

Source: [K. S. Kedlaya, *Math 204B (Number Theory), UCSD, Winter 2021, Problem Set 16*
(problem 2(a), p. 1)][kedlaya2021ps16]. -/
public theorem adelic_three_square_kernel (x : NumberField.AdeleRing ℤ ℚ) :
    (∀ c : ℚ, ∃ a b d : NumberField.AdeleRing ℤ ℚ, a^2+b^2+d^2=algebraMap ℚ _ c*x) ↔
    x.1=0 ∧ ∀ v : HeightOneSpectrum ℤ, natGenerator v=2 → x.2 v=0 := by
  classical
  constructor
  · intro H; constructor
    · funext v
      let e := NumberField.InfinitePlace.Completion.ringEquivRealOfIsReal
        (show v.IsReal from (NumberField.IsTotallyReal.isReal v))
      have nonneg (c : ℚ) : 0 ≤ (c:ℝ)*e (x.1 v) := by
        obtain ⟨a,b,d,h⟩ := H c
        have eq := congrArg (fun t : NumberField.AdeleRing ℤ ℚ ↦ e (t.1 v)) h
        change e (a.1 v^2+b.1 v^2+d.1 v^2)=e ((algebraMap ℚ _ c)*x.1 v) at eq
        rw [map_mul,map_add,map_add,map_pow,map_pow,map_pow] at eq
        have ec : e (algebraMap ℚ v.Completion c)=(c:ℝ) := by simp
        rw [ec] at eq; rw [←eq]; positivity
      apply e.injective; change e (x.1 v) = e 0; rw [map_zero]
      have A := nonneg 1; have B := nonneg (-1); norm_num at A B; linarith
    · intro v hv; let e := adicCompletion.padicEquiv v
      let p := (primesEquiv v).val
      have fp : Fact p.Prime := ⟨(primesEquiv v).2⟩
      have test (c : ℚ) : ∃ s : Fin 3 → ℚ_[p], three s = c*e (x.2 v) := by
        obtain ⟨a,b,d,h⟩ := H c
        refine ⟨![e (a.2 v),e (b.2 v),e (d.2 v)],?_⟩
        have eq := congrArg (fun t : NumberField.AdeleRing ℤ ℚ ↦ e (t.2 v)) h
        change e (a.2 v^2+b.2 v^2+d.2 v^2)=e ((algebraMap ℚ _ c)*x.2 v) at eq
        change e (a.2 v)^2 + e (b.2 v)^2 + e (d.2 v)^2 = _
        simpa [map_add,map_pow,map_mul] using eq
      have loc {p : ℕ} [Fact p.Prime] (hp : p=2) (z : ℚ_[p])
          (H : ∀ c : ℚ, ∃ s : Fin 3 → ℚ_[p], three s=c*z) : z=0 := by
        subst p; by_contra nz; obtain ⟨c,h⟩ := dyadic nz; exact h (H c)
      exact e.injective ((loc (p:=p) hv _ test).trans (map_zero e).symm)
  · rintro ⟨r,h⟩ c
    let y := algebraMap ℚ (NumberField.AdeleRing ℤ ℚ) c*x
    have zero (v) (hv : natGenerator v=2) : y.2 v=0 := by
      change (algebraMap ℚ _ c)*x.2 v=0; rw [h v hv,mul_zero]
    choose s es ok using fun v ↦ finiteRep v (y.2 v) (zero v)
    let z (i : Fin 3) : NumberField.AdeleRing ℤ ℚ := (0,⟨fun v ↦ s v i,by
      filter_upwards [y.2.2] with v hv using ok v hv i⟩)
    refine ⟨z 0,z 1,z 2,Prod.ext ?_ ?_⟩
    · change 0^2+0^2+0^2 = _ * x.1; rw [r]; simp
    · apply Subtype.ext; funext v; exact es v

end
end MetaMathlibExt
