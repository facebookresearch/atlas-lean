/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.Padics.MahlerBasis
public import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic

/-! # A binomial cube root in the nineteen-adic field -/

namespace MetaMathlibExt
open PadicInt Finset Filter Topology Polynomial
local instance binomialCubeNineteenPrime : Fact (Nat.Prime 19) := ⟨by decide⟩
private abbrev Z := ℤ_[19]
private noncomputable abbrev term (a x : Z) (k : ℕ) := Ring.choose a k*x^k
private lemma norms (a x : Z) (h : ‖x‖ < 1) : Summable (fun k ↦ ‖term a x k‖) := by
  apply (summable_geometric_of_lt_one (norm_nonneg x) h).of_nonneg_of_le (fun _ ↦ norm_nonneg _)
  intro k; rw [term,norm_mul,norm_pow]; exact mul_le_of_le_one_left (by positivity) (norm_le_one _)
private lemma addition (a b x : Z) (h : ‖x‖ < 1) :
    (∑' n, term (a+b) x n)=(∑' n, term a x n)*(∑' n, term b x n) := by
  apply HasSum.tsum_eq
  refine (hasSum_sum_range_mul_of_summable_norm (norms a x h) (norms b x h)).congr_fun ?_
  intro n
  rw [term,Ring.add_choose_eq n (Commute.all a b),Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    sum_mul]; apply sum_congr rfl; intro k K
  have H : k+(n-k)=n := Nat.add_sub_of_le (Nat.le_of_lt_succ (mem_range.mp K))
  simp only [term]
  calc _ = (Ring.choose a k*Ring.choose b (n-k))*(x^k*x^(n-k)) := by rw [← pow_add,H]
       _ = _ := by ring
private lemma sumOne (x : Z) : (∑' n, term 1 x n)=1+x := by
  have h (n : ℕ) : term 1 x (n+2)=0 := by
    rw [term,show (1:Z)=((1:ℕ):Z) by simp,Ring.choose_natCast,Nat.choose_eq_zero_of_lt (by omega)]
    simp
  have T : HasSum (fun n ↦ term 1 x (n+2)) 0 := by simp only [h]; exact hasSum_zero
  simpa only [Finset.sum_range_succ,Finset.sum_range_zero,zero_add,add_zero,term,
    Ring.choose_zero_right,Ring.choose_one_right,pow_zero,pow_one,one_mul] using
    T.sum_range_add.tsum_eq
private lemma normSmall (x : Z) : ‖x‖<1 ↔ toZMod x=0 := by
  rw [norm_lt_one_iff_dvd,← Ideal.mem_span_singleton,← maximalIdeal_eq_span_p,← ker_toZMod]; rfl
private lemma frac (d : ℕ) (cop : Nat.Coprime 19 d) : ∃ a : Z, d*a=1 := by
  obtain ⟨u,hu⟩ := PadicInt.isUnit_iff.mpr (norm_natCast_eq_one_iff.mpr cop)
  exact ⟨↑u⁻¹,hu ▸ u.mul_inv⟩
private lemma uniq (a b : Z) (A : toZMod a = 1) (B : toZMod b = 1) (E : a ^ 3 = b ^ 3) : a=b := by
  have N : a^2+a*b+b^2≠0 := fun H ↦ by
    have h := congrArg toZMod H; simp only [map_add,map_pow,map_mul,map_zero,A,B] at h
    exact (by decide : (1:ZMod 19)^2+1*1+1^2≠0) h
  apply sub_eq_zero.mp; apply (mul_left_inj' N).mp; rw [zero_mul]; linear_combination E
private lemma digits (s : Z) (S : 8 * s ^ 3 = 27) (R : toZMod s = 1) (k t : ℕ)
    (r : (t : ZMod 19) = 1) (e : (8 : ZMod (19 ^ k)) * t ^ 3 = 27) : toZModPow k s=t := by
  have U : IsUnit (8*(s^2+s*t+(t:Z)^2)) := by
    apply PadicInt.isUnit_iff.mpr; apply le_antisymm (norm_le_one _); apply le_of_not_gt
    intro H; have Q := (normSmall _).mp H
    simp only [map_add,map_ofNat,map_mul,map_pow,map_natCast,R,r] at Q; revert Q; decide
  have I := U.map (toZModPow k); simp only [map_mul,map_pow,map_add,map_ofNat,map_natCast] at I
  have A := congrArg (toZModPow k) S; simp only [map_mul,map_pow,map_ofNat] at A
  apply sub_eq_zero.mp; apply I.mul_left_inj.mp; rw [zero_mul]; linear_combination A-e
private lemma realDiverges :
    ¬Summable (fun n : ℕ ↦ Ring.choose (1/3:ℝ) n*(19/8)^n) (SummationFilter.conditional ℕ) := by
  let c (n : ℕ) := Ring.choose (1/3:ℝ) n*(19/8)^n
  have recur (n : ℕ) : (n+1:ℝ)*c (n+1)=(1/3-n)*(19/8)*c n := by
    simp only [c,Ring.choose_eq_smul,smul_eq_mul,descPochhammer_succ_right,smeval_mul,smeval_sub,
      smeval_X,smeval_natCast,nsmul_eq_mul,pow_zero,mul_one,Nat.factorial_succ,
      Nat.cast_mul,Nat.cast_add,Nat.cast_one,pow_succ]
    field_simp
  have nz (n : ℕ) : c n≠0 := by
    induction n with
    | zero => simp [c]
    | succ n ih =>
      intro E; have j := recur n; rw [E,mul_zero] at j
      have N : (1/3:ℝ)-n≠0 := by cases n <;> push_cast <;> linarith
      exact (mul_ne_zero (mul_ne_zero N (by norm_num)) ih) j.symm
  have step (n : ℕ) (N : 4 ≤ n) : 3/2*|c n|≤|c (n+1)| := by
    have E := congrArg abs (recur n); have n4 : (4:ℝ)≤n := by exact_mod_cast N
    simp only [abs_mul,abs_of_nonneg (by positivity : 0≤(n:ℝ)+1),
      abs_of_neg (by linarith : 1/3-(n:ℝ)<0),
      abs_of_nonneg (by norm_num : (0:ℝ)≤19/8)] at E
    apply le_of_mul_le_mul_left (a:=(n:ℝ)+1) _ (by positivity)
    rw [E]; nlinarith [abs_nonneg (c n),mul_nonneg (by linarith : 0≤(n:ℝ)-4) (abs_nonneg (c n))]
  have grow (n : ℕ) : |c 4|≤|c (n+4)| := by
    induction n with
    | zero => simp
    | succ n ih =>
      have h := step (n+4) (by omega)
      rw [show n+1+4=n+4+1 by omega]; nlinarith [abs_nonneg (c (n+4))]
  rintro ⟨L,hL⟩
  have T : Tendsto (fun N ↦ ∑ i ∈ range N, c i) atTop (𝓝 L) := by
    have h := hL; unfold HasSum at h
    rw [SummationFilter.conditional_filter_eq_map_range,tendsto_map'_iff] at h; exact h
  have D : Tendsto c atTop (𝓝 0) := by
    have h := ((tendsto_add_atTop_iff_nat 1).mpr T).sub T
    simpa only [sub_self,sum_range_succ,add_sub_cancel_left] using h
  have D4 : Tendsto (fun n ↦ |c (n+4)|) atTop (𝓝 0) := by
    simpa using ((tendsto_add_atTop_iff_nat 4).mpr D).abs
  have pos : 0 < |c 4| := abs_pos.mpr (nz 4)
  linarith [ge_of_tendsto' D4 grow]

/-- **A rational binomial series sums 19-adically to a cube root of 27/8 other than 3/2.**
The series $\sum_{n\ge0}\binom{1/3}{n}(19/8)^n$ has rational terms. In $\mathbb Q_{19}$ it has a
sum $s\in\mathbb Z_{19}$, and $s$ is the unique $z\in\mathbb Z_{19}$ with $8z^3=27$ and
$z\equiv1\pmod{19}$. Let $w$ be the unique $u\in\mathbb Z_{19}$ with $u^3=1$ and
$u\equiv7\pmod{19}$. Then $s=\tfrac32 w$ and $s\ne\tfrac32$; modulo $19^2$, $s\equiv77$ and
$w\equiv292$; modulo $19^3$, $s\equiv799$ and $w\equiv2819$. Over $\mathbb R$, the partial sums
$\sum_{n<N}\binom{1/3}{n}(19/8)^n$ have no limit as $N\to\infty$.

Source: K. Conrad, [*Infinite series in p-adic fields*](https://kconrad.math.uconn.edu/blurbs/gradnumthy/infseriespadic.pdf),
Corollary 9.4 and Example 9.6, pp. 34–35. The two higher residue certificates are derived here. -/
public theorem the_nineteen_adic_binomial_cube_root_of_twenty_seven_eighths :
    letI : Fact (Nat.Prime 19) := ⟨by decide⟩
    (∃ s w : ℤ_[19],
      HasSum (fun n : ℕ ↦ ((Ring.choose (1/3:ℚ) n : ℚ) : ℚ_[19])*(19/8)^n) (s:ℚ_[19]) ∧
      (∀ z : ℤ_[19], 8*z^3=27 ∧ toZMod z=1 ↔ z=s) ∧ (∀ u : ℤ_[19], u^3=1 ∧ toZMod u=7 ↔ u=w) ∧
      (s:ℚ_[19])=3/2*(w:ℚ_[19]) ∧ (s:ℚ_[19])≠3/2 ∧
      toZModPow 2 s=77 ∧ toZModPow 2 w=292 ∧ toZModPow 3 s=799 ∧ toZModPow 3 w=2819) ∧
    ¬Summable (fun n : ℕ ↦ ((Ring.choose (1/3:ℚ) n : ℚ):ℝ)*(19/8)^n)
      (SummationFilter.conditional ℕ) := by
  constructor
  swap
  · have conv (n : ℕ) : ((Ring.choose (1/3:ℚ) n : ℚ):ℝ)=Ring.choose (1/3:ℝ) n := by
      have G := Ring.map_choose (Rat.castHom ℝ) (1/3:ℚ) n
      simp only [Rat.coe_castHom,Rat.cast_div,Rat.cast_one,Rat.cast_ofNat] at G; exact G
    simpa only [conv] using realDiverges
  obtain ⟨t,T⟩ := frac 3 (by decide); obtain ⟨v,V⟩ := frac 8 (by decide)
  let x : Z := 19*v; have X : toZMod x=0 := by simp [x,map_ofNat,show (19:ZMod 19)=0 by decide]
  have h := (normSmall _).mpr X; let s := ∑' n, term t x n; let w := 2*t*s
  have S : 8*s^3=27 := by
    have E := addition (t+t) t x h; rw [addition t t x h] at E
    rw [show t+t+t=1 by linear_combination T,sumOne] at E
    dsimp [x] at E; change 1+19*v=s*s*s at E; linear_combination 19*V-8*E
  have R : toZMod s=1 := by
    have q (n : ℕ) : term t x (n+1)=x*(Ring.choose t (n+1)*x^n) := by rw [term,pow_succ]; ring
    let f (n : ℕ) := Ring.choose t (n+1)*x^n
    have G : Summable f :=
      (summable_geometric_of_lt_one (norm_nonneg x) h).of_norm_bounded fun n ↦ by
      dsimp [f]; rw [norm_mul,norm_pow]; exact mul_le_of_le_one_left (by positivity) (norm_le_one _)
    have J' : HasSum (term t x) (1+x*∑' n,f n) := by
      have K : HasSum (fun n ↦ term t x (n+1)) (x*∑' n,f n) := by
        simpa only [q,f] using G.hasSum.mul_left x
      simpa [term] using K.sum_range_add
    rw [show s=1+x*∑' n,f n from J'.tsum_eq,map_add,map_one,map_mul,X,zero_mul,add_zero]
  have W : w^3=1 := by dsimp [w]; linear_combination t^3*S+(3*t*3*t+3*t+1)*T
  have U : toZMod w=7 := by
    have L := congrArg toZMod T; simp only [map_mul,map_natCast,map_one] at L
    change 3*toZMod t=1 at L; dsimp [w]; rw [map_mul,map_mul,map_ofNat,R,mul_one]
    exact (by decide : ∀ a : ZMod 19, 3*a=1 → 2*a=7) _ L
  have lifted (n : ℕ) (a : Z) (H : (n:Z)*a=1) : (n:ℚ_[19])*(a:ℚ_[19])=1 := by
    simpa only [map_mul,map_natCast,map_one,PadicInt.Coe.ringHom_apply] using
      congrArg PadicInt.Coe.ringHom H
  have tQ : (t:ℚ_[19])=1/3 := (eq_div_iff (by norm_num)).mpr (by rw [mul_comm]; exact lifted 3 t T)
  have xQ : (x:ℚ_[19])=19/8 := by
    apply (eq_div_iff (by norm_num)).mpr
    change PadicInt.Coe.ringHom (19*v)*8=19; rw [map_mul,map_ofNat,PadicInt.Coe.ringHom_apply]
    linear_combination 19*(lifted 8 v V)
  have rel : (s:ℚ_[19])=3/2*(w:ℚ_[19]) := by
    change _=3/2*PadicInt.Coe.ringHom (2*t*s)
    simp only [map_mul,map_ofNat,PadicInt.Coe.ringHom_apply,tQ]; ring
  have two : 2*s=3*w := by dsimp [w]; linear_combination -2*s*T
  refine ⟨s,w,?_,?_,?_,rel,?_,digits s S R 2 77 (by decide) (by decide),?_,
    digits s S R 3 799 (by decide) (by decide),?_⟩
  · have J := (norms t x h).of_norm.hasSum.map PadicInt.Coe.ringHom
      (by exact continuous_subtype_val)
    apply J.congr_fun; intro n; change _=PadicInt.Coe.ringHom (Ring.choose t n*x^n)
    have C := Ring.map_choose (Rat.castHom ℚ_[19]) (1/3:ℚ) n
    simp only [Rat.coe_castHom,Rat.cast_div,Rat.cast_one,Rat.cast_ofNat] at C
    rw [map_mul,map_pow,Ring.map_choose,PadicInt.Coe.ringHom_apply,
      PadicInt.Coe.ringHom_apply,xQ,tQ,C]
  · intro z; constructor
    · rintro ⟨Z,B⟩; apply uniq _ _ B R; apply mul_left_cancel₀ (by norm_num : (8:ℤ_[19])≠0)
      exact Z.trans S.symm
    · rintro rfl; exact ⟨S,R⟩
  · intro u; constructor
    · rintro ⟨H,K⟩; have L : IsUnit (u^2+u*w+w^2) := by
        apply PadicInt.isUnit_iff.mpr; apply le_antisymm (norm_le_one _); apply le_of_not_gt
        intro N; have m := (normSmall _).mp N
        rw [map_add,map_add,map_mul,map_pow,map_pow,K,U] at m; revert m; decide
      apply sub_eq_zero.mp; apply L.mul_left_inj.mp; rw [zero_mul]; linear_combination H-W
    · rintro rfl; exact ⟨W,U⟩
  · intro H; have e : 2*s=3 := by apply Subtype.ext; change 2*(s:ℚ_[19])=3; rw [H]; norm_num
    have L := congrArg toZMod e; rw [map_mul,map_ofNat,map_ofNat,R,mul_one] at L; revert L; decide
  · have L := congrArg (toZModPow 2) two; rw [map_mul,map_mul,map_ofNat,map_ofNat,
      digits s S R 2 77 (by decide) (by decide)] at L
    exact (by decide +kernel : ∀ u : ZMod 361, 2*77=3*u → u=292) _ L
  · have L := congrArg (toZModPow 3) two; rw [map_mul,map_mul,map_ofNat,map_ofNat,
      digits s S R 3 799 (by decide) (by decide)] at L
    have h : IsUnit (3:ZMod 6859) := (ZMod.isUnit_iff_coprime 3 6859).mpr (by decide)
    apply h.mul_right_inj.mp; exact L.symm.trans (by decide +kernel)

end MetaMathlibExt
