/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.InformationTheory.LogSum
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Algebra.BigOperators.Field

namespace InformationTheory

open Real Finset


private lemma rightSlope {f : ℝ → ℝ} {c : ℝ} (h : HasDerivAt f c 0)
    (m : ∀ t ∈ Set.Icc (0 : ℝ) 1, f t ≤ f 0) : c ≤ 0 := by
  have lm : IsMaxOn f (Set.Icc 0 1) 0 := m
  have tangent : (1 : ℝ)-0 ∈ posTangentConeAt (Set.Icc (0:ℝ) 1) 0 :=
    sub_mem_posTangentConeAt_of_segment_subset (by rw [segment_eq_Icc (zero_le_one : (0:ℝ) ≤ 1)])
  simpa using
    lm.isLocalMaxOn.hasFDerivWithinAt_nonpos h.hasFDerivAt.hasFDerivWithinAt tangent

/-- **Conditional capacity is an information radius over output kernels.**
A channel sends each input $a$ to a positive joint law of a side observation $b$ and an output
$c$, on finite nonempty alphabets. For a positive conditional reference $K(c\mid b)$, measure
each row's divergence from its own side marginal times $K$. If an input law $w$ maximizes
$I(A;C\mid B)$, the smallest possible largest row divergence equals that conditional mutual
information in nats. A minimizing kernel is the conditional output law induced by $w$. The
maximizing input itself may have zero weights.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, Part I, Exercise I.11, p. 176, asks for the conditional radius identity
and the optimizer obtained by disintegration when capacity is finite and attained. The
positive finite-channel result with stochastic reference rows and natural logarithms is
proved here, conditional on the given maximizing input.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem conditional_information_radius {A B C : Type*} [Fintype A] [Nonempty A]
    [Fintype B] [Fintype C] [Nonempty C] (W : A → B → C → ℝ)
    (wp : ∀ a b c, 0 < W a b c) (wn : ∀ a, ∑ b, ∑ c, W a b c = 1) (w : A → ℝ)
    (w0 : ∀ a, 0 ≤ w a) (ws : ∑ a, w a = 1) :
    let s := fun a b => ∑ c, W a b c
    let M := fun (u : A → ℝ) b c => ∑ a, u a * W a b c
    let m := fun u b => ∑ c, M u b c
    let K := fun u b c => M u b c / m u b
    let D := fun a (k : B → C → ℝ) => ∑ b, ∑ c, W a b c * log ((W a b c / s a b) / k b c)
    let I := fun u => ∑ a, u a * D a (K u)
    let ok := fun (k : B → C → ℝ) => (∀ b c, 0 < k b c) ∧ ∀ b, ∑ c, k b c = 1
    let radius := fun k => univ.sup' univ_nonempty (fun a => D a k)
    (∀ u, (∀ a, 0 ≤ u a) → (∑ a, u a) = 1 → I u ≤ I w) →
      (∑ b, m w b) = 1 ∧ ok (K w) ∧ radius (K w) = I w ∧ IsLeast (radius '' {k | ok k}) (I w) := by
  classical
  intro s M m K D I ok radius maximum
  have ex : ∃ a,0<w a := by
    by_contra! h; have := sum_nonpos (s := univ) fun a _ => h a; linarith
  obtain ⟨i0,hi0⟩ := ex
  have sp a b : 0<s a b := sum_pos (fun _ _ => wp _ _ _) univ_nonempty
  have Mp b c : 0<M w b c := sum_pos' (fun a _ => mul_nonneg (w0 _) (wp _ _ _).le)
    ⟨i0,mem_univ _,mul_pos hi0 (wp _ _ _)⟩
  have mp b : 0<m w b := sum_pos (fun c _ => Mp b c) univ_nonempty
  have kp b c : 0<K w b c := div_pos (Mp b c) (mp b)
  have valid : ok (K w) := ⟨kp,fun b => by
    dsimp only [K]; rw [← sum_div,show (∑ c,M w b c)=m w b from rfl,div_self (mp b).ne']⟩
  have rearr (f : B → C → ℝ) : (∑ a,w a*∑ b,∑ c,W a b c*f b c) = ∑ b,∑ c,M w b c*f b c := by
    simp_rw [mul_sum]; rw [sum_comm]; apply sum_congr rfl; intro b _; rw [sum_comm]
    apply sum_congr rfl; intro c _; dsimp only [M]; simp_rw [sum_mul,mul_assoc]
  have lower k (hk : ok k) : I w ≤ radius k := by
    have atom a b c : W a b c*log ((W a b c/s a b)/k b c) =
        W a b c*log ((W a b c/s a b)/K w b c)+W a b c*log (K w b c/k b c) := by
      rw [log_div (div_pos (wp _ _ _) (sp _ _)).ne' (hk.1 _ _).ne',
        log_div (div_pos (wp _ _ _) (sp _ _)).ne' (kp _ _).ne',
        log_div (kp _ _).ne' (hk.1 _ _).ne']; ring
    have eq : (∑ a,w a*D a k) = I w+∑ b,∑ c,M w b c*log (K w b c/k b c) := by
      have one a : D a k = D a (K w) + ∑ b, ∑ c, W a b c*log (K w b c/k b c) := by
        dsimp only [D]; simp_rw [atom,sum_add_distrib]
      simp_rw [one,mul_add,sum_add_distrib,rearr]; rfl
    have lb b : 0≤∑ c,M w b c*log (K w b c/k b c) := by
      have hh := sum_mul_log_sum_div_sum_le_sum_mul_log_div univ (K w b) (k b)
        (fun c _ => (kp _ _).le) (fun c _ => hk.1 _ _)
      rw [valid.2,hk.2] at hh; simp only [div_self one_ne_zero,log_one,mul_zero] at hh
      have eq c : M w b c=m w b*K w b c := by dsimp only [K]; field_simp [(mp b).ne']
      calc 0 ≤ m w b*(∑ c,K w b c*log (K w b c/k b c)) := mul_nonneg (mp b).le hh
           _ = _ := by rw [mul_sum]; apply sum_congr rfl; intro c _; rw [← mul_assoc,← eq]
    have ub := sum_le_sum (s := univ) fun a _ => mul_le_mul_of_nonneg_left
      (le_sup' (fun j => D j k) (mem_univ a)) (w0 a)
    change (∑ i,w i*D i k) ≤ ∑ i,w i*radius k at ub
    rw [← sum_mul,ws,one_mul] at ub; change _ ≤ radius k at ub
    linarith [sum_nonneg (s := univ) (fun b _ => lb b)]
  have upper i : D i (K w) ≤ I w := by
    let u := fun (t : ℝ) a => (1-t)*w a+(if a=i then t else 0)
    let d := fun b c => W i b c - M w b c
    let e := fun b => ∑ c,d b c
    let l := fun b c => d b c/M w b c - e b/m w b
    have zero : u 0=w := by funext a; simp [u]
    have linear t b c : M (u t) b c=(1-t)*M w b c+t*W i b c := by
      dsimp [M,u]; simp only [add_mul,mul_assoc,ite_mul,zero_mul,sum_add_distrib,← mul_sum,
        sum_ite_eq',mem_univ,ite_true]
    have dm b c : HasDerivAt (fun t => M (u t) b c) (d b c) 0 := by
      simp_rw [linear]; have h := (((hasDerivAt_id (0:ℝ)).const_sub 1).mul_const (M w b c)).add
        ((hasDerivAt_id (0:ℝ)).mul_const (W i b c))
      change HasDerivAt (fun t : ℝ => (1-t)*M w b c+t*W i b c) _ 0 at h
      convert h using 1; dsimp [d]; ring
    have de b : HasDerivAt (fun t => m (u t) b) (e b) 0 := HasDerivAt.fun_sum fun c _ => dm b c
    have der a b c : HasDerivAt (fun t => log ((W a b c/s a b)/K (u t) b c)) (-l b c) 0 := by
      have q := (dm b c).div (de b) (zero ▸ (mp b).ne')
      change HasDerivAt (fun t => K (u t) b c) _ 0 at q
      have kn : 0<K (u 0) b c := zero ▸ kp b c
      have v := ((hasDerivAt_const (0:ℝ) (W a b c/s a b)).div q kn.ne')
      change HasDerivAt (fun t => (W a b c/s a b)/K (u t) b c) _ 0 at v
      have z := v.log (div_pos (div_pos (wp a b c) (sp a b)) kn).ne'
      convert z using 1; simp only [zero,K,l]; field_simp [(wp a b c).ne',(sp a b).ne',
        (Mp b c).ne',(mp b).ne']; ring
    have dd a : HasDerivAt (fun t => D a (K (u t))) (∑ b,∑ c,W a b c*(-l b c)) 0 :=
      HasDerivAt.fun_sum fun b _ => HasDerivAt.fun_sum fun c _ => (der a b c).const_mul _
    have cancel b : (∑ c,M w b c*(-l b c))=0 := by
      have term c : M w b c*(-l b c) = -d b c+M w b c*(e b/m w b) := by
        dsimp [l]; field_simp [(Mp _ _).ne']; ring
      simp_rw [term,sum_add_distrib,sum_neg_distrib,← sum_mul]; change -e b+m w b*(e b/m w b)=0
      field_simp [(mp b).ne']; ring
    let v := fun a => (if a=i then (1:ℝ) else 0)-w a
    have du a : HasDerivAt (fun t => u t a) (v a) 0 := by
      have hh := ((hasDerivAt_id (0:ℝ)).const_sub 1).mul_const (w a)
      by_cases h : a=i
      · have z := hh.add (hasDerivAt_id 0); change HasDerivAt (fun t => (1-t)*w a+t) _ 0 at z
        simpa [u,v,h,sub_eq_add_neg,add_comm] using z
      · simpa [u,v,h] using hh
    have term a := (du a).mul (dd a)
    have grad := HasDerivAt.fun_sum (u := univ) (fun a _ => term a)
    change HasDerivAt (fun t => I (u t))
      (∑ a,(v a*D a (K (u 0))+u 0 a*(∑ b,∑ c,W a b c*(-l b c)))) 0 at grad
    rw [zero,sum_add_distrib,rearr] at grad; simp_rw [cancel] at grad
    simp only [v,sub_mul,ite_mul,one_mul,zero_mul,sum_sub_distrib,sum_ite_eq',mem_univ,ite_true,
      sum_const_zero,add_zero] at grad
    have h := rightSlope grad (by
      intro t ht; rw [zero]; apply maximum
      · intro a
        exact add_nonneg (mul_nonneg (sub_nonneg.mpr ht.2) (w0 _))
          (by split <;> first | exact ht.1 | rfl)
      · dsimp only [u]
        simp only [sum_add_distrib,← mul_sum,ws,mul_one,sum_ite_eq',mem_univ,ite_true]; ring)
    dsimp only [I]; linarith
  have eq : radius (K w)=I w := le_antisymm
    (Finset.sup'_le univ_nonempty (fun i => D i (K w)) (fun i _ => upper i)) (lower _ valid)
  have norm : (∑ b,m w b)=1 := by
    dsimp only [m,M]; have row b : (∑ c,∑ a,w a*W a b c)=∑ a,w a*s a b := by
      rw [sum_comm]; simp_rw [← mul_sum]; rfl
    simp_rw [row]; rw [sum_comm]; simp_rw [← mul_sum]; dsimp only [s]; simp_rw [wn,mul_one,ws]
  exact ⟨norm,valid,eq,⟨⟨K w,valid,eq⟩,fun _ ⟨k,hk,h⟩ => h ▸ lower k hk⟩⟩

end InformationTheory
