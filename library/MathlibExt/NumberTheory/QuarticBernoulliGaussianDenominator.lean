/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.BernoulliPolynomials
public import Mathlib.NumberTheory.Zsqrtd.GaussianInt
import Mathlib.NumberTheory.Padics.WithVal
import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.Tactic

open Finset Polynomial

namespace MetaMathlibExt
namespace QuarticBernoulli

private noncomputable abbrev localRing (p : ℕ) [Fact p.Prime] := (Rat.padicValuation p).integer
local instance primeFive : Fact (Nat.Prime 5) := ⟨by decide⟩
private noncomputable abbrev L := localRing 5
private noncomputable def term (n a : ℕ) : ℚ := 5^n*(Polynomial.bernoulli n).eval ((a:ℚ)/5)

/-- Bernoulli-polynomial formula for the character with values one, i, minus i, minus one. -/
public noncomputable def value (n : ℕ) : ℂ :=
  ((term n 1-term n 4 : ℚ):ℂ)/5+((term n 2-term n 3 : ℚ):ℂ)/5*Complex.I

private lemma pnorm {p : ℕ} [Fact p.Prime] (x : ℚ) : x ∈ localRing p ↔ ‖(x : ℚ_[p])‖ ≤ 1 :=
  (Padic.norm_rat_le_one_iff_padicValuation_le_one p).symm

private lemma polynomial_integral {p : ℕ} [Fact p.Prime] (f : ℚ[X])
    (hf : ∀ n : ℕ, ∃ a : ℤ, f.eval (n:ℚ) = a) (x : ℚ) (hx : x ∈ localRing p) :
    f.eval x ∈ localRing p := by
  let F := f.map (Rat.castHom ℚ_[p])
  let y : ℤ_[p] := ⟨x,(pnorm x).mp hx⟩
  have closed : IsClosed {z : ℤ_[p] | ‖F.eval (z:ℚ_[p])‖ ≤ 1} :=
    isClosed_le (F.continuous.comp continuous_subtype_val).norm continuous_const
  have H : ∀ z : ℤ_[p], ‖F.eval (z:ℚ_[p])‖ ≤ 1 := fun z =>
    PadicInt.denseRange_natCast.induction_on z closed (fun n => by
      obtain ⟨a,ha⟩ := hf n
      have eq : F.eval (((n:ℤ_[p]):ℚ_[p])) = (a:ℚ_[p]) := by
        simp only [F,PadicInt.coe_natCast,←map_natCast (Rat.castHom ℚ_[p]) n,
          Polynomial.eval_map_apply,ha,map_intCast]
      rw [eq]; exact Padic.norm_int_le_one _)
  apply (pnorm _).mpr
  change ‖(Rat.castHom ℚ_[p]) (f.eval x)‖ ≤ 1
  rw [←Polynomial.eval_map_apply]; exact H y

private lemma away {p : ℕ} [Fact p.Prime] (hp : p ≠ 5) (n a b : ℕ) :
    term n a-term n b ∈ localRing p := by
  let f := Polynomial.bernoulli n-C (_root_.bernoulli n)
  have intVal (t : ℕ) : ∃ z : ℤ, f.eval (t:ℚ) = z := by
    cases n with
    | zero => exact ⟨0,by simp [f]⟩
    | succ k => exact ⟨(k+1:ℤ)*∑ j ∈ range t, (j:ℤ)^k, by
        simp [f, Polynomial.bernoulli_succ_eval]⟩
  have arg (a : ℕ) : (a/5:ℚ) ∈ localRing p := by
    rw [div_eq_mul_inv]; apply (localRing p).mul_mem (natCast_mem _ _) _
    apply Rat.padicValuation_le_one_iff.mpr
    have h : ¬p∣5 := fun h =>
      hp ((Nat.prime_dvd_prime_iff_eq Fact.out (by decide : Nat.Prime 5)).mp h)
    simpa using h
  have H := (localRing p).mul_mem ((localRing p).pow_mem (natCast_mem _ 5) n)
    ((localRing p).sub_mem (polynomial_integral f intVal _ (arg a))
      (polynomial_integral f intVal _ (arg b)))
  simpa [f,term,mul_sub] using H

private lemma five_B (j : ℕ) : 5*_root_.bernoulli j ∈ L := by
  rcases Nat.even_or_odd j with ⟨k,hk⟩|ho
  · rw [show j=2*k by omega]
    obtain ⟨z,hz⟩ := Bernoulli.vonStaudt_clausen k
    let s := (range (2*k+2)).filter (fun p => Nat.Prime p ∧ (p-1)∣2*k)
    change (z:ℚ)=_root_.bernoulli (2*k)+∑ p ∈ s, 1/(p:ℚ) at hz
    have hs : ∑ p ∈ s, (5:ℚ)*(1/(p:ℚ)) ∈ L := by
      apply L.sum_mem; intro p hp
      obtain ⟨_,prime,_⟩ := mem_filter.mp hp
      by_cases h : p=5
      · subst p; norm_num
      · apply L.mul_mem (natCast_mem L 5) (Rat.padicValuation_le_one_iff.mpr ?_)
        rw [show (1/(p:ℚ)).den=p by simp [prime.ne_zero]]
        exact mt (Nat.prime_dvd_prime_iff_eq (by decide) prime).mp (Ne.symm h)
    have H := L.sub_mem (L.mul_mem (natCast_mem L 5) (intCast_mem L z)) hs
    change (5:ℚ)*(z:ℚ) - _ ∈ L at H
    rw [←mul_sum,←mul_sub,show (z:ℚ)-(∑ p ∈ s, 1/(p:ℚ))=_root_.bernoulli (2*k) by linarith] at H
    exact H
  · by_cases h : j=1
    · subst j
      exact Rat.padicValuation_le_one_iff.mpr (by rw [_root_.bernoulli_one]; decide +kernel)
    · rw [bernoulli_eq_zero_of_odd ho (by grind [ho.pos]),mul_zero]; exact L.zero_mem

private lemma corrected (n a : ℕ) : (term n a - (a:ℚ)^n)/5 ∈ L := by
  let F (i : ℕ) : ℚ := 5^i*_root_.bernoulli i*(n.choose i)*(a:ℚ)^(n-i)
  have eq : term n a = ∑ i ∈ range (n+1), F i := by
    simp only [term,Polynomial.bernoulli,eval_finsetSum,eval_monomial,mul_sum]
    apply sum_congr rfl; intro i hi
    have hi' := Finset.mem_range.mp hi
    have H : (5:ℚ)^n=5^i*5^(n-i) := by rw [←pow_add]; congr 1; omega
    rw [H, div_pow]; dsimp only [F]; field_simp
  rw [eq,sum_range_succ']
  simp only [F,pow_zero,_root_.bernoulli_zero,Nat.choose_zero_right,Nat.cast_one,one_mul,
    Nat.sub_zero,add_sub_cancel_right,sum_div]
  apply L.sum_mem; intro i hi
  have hb : (5:ℚ)^i*_root_.bernoulli (i+1) ∈ L := by
    cases i with
    | zero =>
      apply Rat.padicValuation_le_one_iff.mpr
      rw [pow_zero,one_mul,_root_.bernoulli_one]; decide +kernel
    | succ i => rw [pow_succ,mul_assoc]; exact L.mul_mem (L.pow_mem (natCast_mem L 5) _) (five_B _)
  convert L.mul_mem (L.mul_mem hb (natCast_mem L (n.choose (i+1))))
    (L.pow_mem (natCast_mem L a) (n-(i+1))) using 1
  ring

private lemma congruent (n a b : ℕ) : ∃ z : ℤ,
    term n a-term n b=z ∧ (z:ZMod 5)=(a:ZMod 5)^n-(b:ZMod 5)^n := by
  let R := term n a-term n b
  let c : ℤ := (a:ℤ)^n-(b:ℤ)^n
  have h5 : (R-(c:ℚ))/5 ∈ L := by
    convert L.sub_mem (corrected n a) (corrected n b) using 1; dsimp [R,c]; push_cast; ring
  have all (p : ℕ) [Fact p.Prime] : R ∈ localRing p := by
    by_cases hp : p=5
    · subst p; convert L.add_mem (L.mul_mem (natCast_mem L 5) h5) (intCast_mem L c) using 1; ring
    · exact away hp n a b
  have den : R.den=1 := by
    by_contra h; obtain ⟨p,hp,hd⟩ := Nat.ne_one_iff_exists_prime_dvd.mp h
    have pr : Fact p.Prime := ⟨hp⟩; exact Rat.padicValuation_le_one_iff.mp (all p) hd
  have hz := Rat.intCast_num_of_den_eq_one den
  refine ⟨R.num,hz.symm,?_⟩
  rw [←hz] at h5
  have norm := (pnorm _).mp h5
  have hd : (5:ℤ) ∣ R.num-c := by
    apply (Padic.norm_intCast_lt_one_iff (p:=5)).mp
    have H : ((R.num-c:ℤ):ℚ_[5]) = (((((R.num:ℚ)-c)/5):ℚ):ℚ_[5]) * 5 := by push_cast; ring
    rw [H,norm_mul,show ‖(5:ℚ_[5])‖=(5:ℝ)⁻¹ from Padic.norm_p]
    exact (mul_le_mul_of_nonneg_right norm (by positivity)).trans_lt (by norm_num)
  have hh := (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mpr hd
  rw [Int.cast_sub,sub_eq_zero] at hh; exact hh.trans (by simp [c])

private lemma parity (n a b : ℕ) (hab : a + b = 5) (hn : Even n) : term n a = term n b := by
  have e : (b:ℚ)/5=1-(a:ℚ)/5 := by
    have H : (a:ℚ)+b=5 := by exact_mod_cast hab
    linarith
  simp only [term,e,Polynomial.bernoulli_eval_one_sub,hn.neg_one_pow,one_mul]

private abbrev G := GaussianInt
private abbrev Z5 := ZMod 5

private lemma residues (n : ℕ) :
    let r := (1:Z5)^n-4^n; let t := (2:Z5)^n-3^n
    (r+2*t=if n%4=3 then -1 else 0) ∧ (r-2*t=if n%4=1 then -1 else 0) := by
  have red (x : Z5) (h : x^4=1) : x^n = x^(n%4) := (pow_eq_pow_mod n h)
  dsimp only
  rw [red 1 (by decide),red 4 (by decide),red 2 (by decide),red 3 (by decide)]
  exact (by decide +kernel : ∀ i : Fin 4,
    (1:Z5)^i.val-4^i.val+2*(2^i.val-3^i.val)=(if i.val=3 then -1 else 0) ∧
    (1:Z5)^i.val-4^i.val-2*(2^i.val-3^i.val)=(if i.val=1 then -1 else 0))
    ⟨_,Nat.mod_lt _ (by decide)⟩

private lemma gaussian_fraction (a b : ℤ) (d : G) :
    (d:ℂ)*((a:ℂ)/5+(b:ℂ)/5*Complex.I) ∈ Set.range GaussianInt.toComplex ↔
    (5:ℤ) ∣ d.re*a-d.im*b ∧ (5:ℤ) ∣ d.re*b+d.im*a := by
  let w : G := ⟨a,b⟩
  have eq : ((d*w:G):ℂ) = 5*((d:ℂ)*((a:ℂ)/5+(b:ℂ)/5*Complex.I)) := by
    rw [GaussianInt.toComplex_mul,GaussianInt.toComplex_def' a b]; ring
  have eq' (z : G) : (z:ℂ)=(d:ℂ)*((a:ℂ)/5+(b:ℂ)/5*Complex.I) ↔ 5*z=d*w := by
    rw [←GaussianInt.toComplex_inj,GaussianInt.toComplex_mul,eq]
    rw [map_ofNat GaussianInt.toComplex 5]
    exact (mul_right_inj' (by norm_num : (5:ℂ)≠0)).symm
  constructor
  · rintro ⟨z,hz⟩
    have H := (eq' z).mp hz
    have r := congrArg Zsqrtd.re H; have i := congrArg Zsqrtd.im H
    change 5*z.re+(-1)*0*z.im = d.re*a+(-1)*d.im*b at r
    change 5*z.im+0*z.re = d.re*b+d.im*a at i
    exact ⟨⟨z.re,by linarith⟩,⟨z.im,by linarith⟩⟩
  · rintro ⟨⟨u,hu⟩,⟨v,hv⟩⟩
    refine ⟨⟨u,v⟩,(eq' _).mpr ?_⟩
    ext
    · change 5*u+(-1)*0*v = d.re*a+(-1)*d.im*b; linarith
    · change 5*v+0*u = d.re*b+d.im*a; linarith

private lemma factor (x : G) (s : ℤ) (hs : s = 1 ∨ s = -1) :
    (⟨2,s⟩ : G) ∣ x ↔ (x.re:Z5)-2*(s:Z5)*x.im=0 := by
  constructor
  · rintro ⟨⟨u,v⟩,rfl⟩; change (((2*u + (-1)*s*v:ℤ):Z5)-2*s*((2*v+s*u:ℤ):Z5))=0
    rcases hs with rfl|rfl <;> push_cast <;> ring_nf <;> simp [show (5:Z5)=0 from rfl]
  · intro h
    have h₁ : (5:ℤ) ∣ 2*x.re+s*x.im := by
      apply (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp; push_cast
      rcases hs with rfl|rfl <;>
        linear_combination (norm:=(ring_nf; simp [show (5:Z5)=0 from rfl])) 2*h
    have h₂ : (5:ℤ) ∣ 2*x.im-s*x.re := by
      apply (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp; push_cast
      rcases hs with rfl|rfl <;> norm_num at h ⊢ <;>
        first | linear_combination -h | linear_combination h
    obtain ⟨u,hu⟩ := h₁; obtain ⟨v,hv⟩ := h₂
    refine ⟨⟨u,v⟩,?_⟩
    ext
    · change x.re = 2*u+(-1)*s*v; rcases hs with rfl|rfl <;> omega
    · change x.im = 2*v+s*u; rcases hs with rfl|rfl <;> omega

end QuarticBernoulli

open QuarticBernoulli in
/-- **The split Gaussian denominator of quartic Bernoulli numbers at five.**
Take the quartic character modulo five sending two to i. Its generalized Bernoulli numbers
vanish at every positive even index. At an index congruent to one modulo four the Gaussian
integers that clear the denominator are exactly the multiples of 2+i. At an index congruent
to three they are exactly the multiples of 2−i. Under the two reductions sending i to 2
and −2 modulo five, five times the number has residues (0,−1) and (−1,0), respectively.

Source: William Stein, *Modular Forms: A Computational Approach*,
[Algorithm 5.2 and Example 5.4, pp. 84–86](https://wstein.org/books/modform/stein-modform.pdf#page=98).
The table of initial values is given there. The exact denominator ideal for every positive
index, and which of the split primes occurs, are derived here. -/
public theorem the_split_gaussian_denominator_of_quartic_bernoulli_numbers_at_five
    (n : ℕ) : (Even n → value n=0) ∧
    (∃ w : GaussianInt, (w:ℂ)=5*value n ∧
      (w.re:ZMod 5)+2*w.im=(if n%4=3 then -1 else 0) ∧
      (w.re:ZMod 5)-2*w.im=(if n%4=1 then -1 else 0)) ∧
    ∀ d : GaussianInt, (d:ℂ)*value n ∈ Set.range GaussianInt.toComplex ↔
      (if Even n then (1:GaussianInt) else ⟨2,if n%4=1 then 1 else -1⟩) ∣ d := by
  have ev (h : Even n) : value n=0 := by
    simp [value,parity n 1 4 (by decide) h,parity n 2 3 (by decide) h]
  obtain ⟨r,hr,rr⟩ := congruent n 1 4
  obtain ⟨t,ht,tr⟩ := congruent n 2 3
  have B : value n=(r:ℂ)/5+(t:ℂ)/5*Complex.I := by simp only [value,hr,ht,Rat.cast_intCast]
  have h := residues n; dsimp only at h
  norm_num only [Nat.cast_one,Nat.cast_ofNat] at rr tr
  rw [←rr,←tr] at h
  refine ⟨ev,⟨⟨r,t⟩,by rw [B,GaussianInt.toComplex_def']; ring,h⟩,fun d => ?_⟩
  by_cases hn : Even n
  · simp [ev hn,hn]
  simp only [hn,ite_false]
  rw [B,gaussian_fraction,factor d _ (by split <;> simp)]
  have dvd5 (v : ℤ) : (5:ℤ) ∣ v ↔ (v:ZMod 5)=0 := (ZMod.intCast_zmod_eq_zero_iff_dvd v 5).symm
  rw [dvd5,dvd5]; push_cast
  obtain h₁|h₃ : n%4=1 ∨ n%4=3 := by rw [Nat.even_iff] at hn; omega
  · rw [h₁] at h ⊢; norm_num at h ⊢
    exact (by decide +kernel : ∀ a b c e : Z5,
      a+2*b=0 ∧ a-2*b= -1 → (c*a-e*b=0 ∧ c*b+e*a=0 ↔ c-2*e=0)) _ _ _ _ h
  · rw [h₃] at h ⊢; norm_num at h ⊢
    exact (by decide +kernel : ∀ a b c e : Z5,
      a+2*b= -1 ∧ a-2*b=0 → (c*a-e*b=0 ∧ c*b+e*a=0 ↔ c+2*e=0)) _ _ _ _ h

end MetaMathlibExt
