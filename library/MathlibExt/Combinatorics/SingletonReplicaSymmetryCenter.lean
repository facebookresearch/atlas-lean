/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-!
# Independent-replica singleton calibration

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§4.5, Problem 4.10(1), p. 126. Vadhan asks about unique neighbors of a vertex set. The per-vertex
replica experiment, hidden efficiency and simultaneous inventory inverse are derived here.
-/

@[expose] public section
namespace MathlibExt.Combinatorics.SingletonReplicaSymmetryCenter
open Polynomial Finset

/-- **Exposure-normalized single and paired unique-neighbor rates.** Write $P_j$
for $(j+1)$ times the weight of degree $j+1$ vertices. At exposure $t$ each incident
edge survives independently with probability $st\in[0,1]$. Each singleton is registered
independently with probability $g\in[0,1]$, including on the single read. For the paired
rate, use two independent thinnings at the same vertex and count a registered singleton
in each.
Divide the respective expected rates by $t$ and $t^2$; at zero take their polynomial
extensions. Degree-zero vertices do not enter this inventory.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§4.5, Problem 4.10(1), p. 126. Vadhan asks about unique neighbors of a left set. The independent
thinning replicas and their two response polynomials are defined here. -/
noncomputable def scans (P : ℝ[X]) (s g : ℝ) :=
  let U := 1-C s*X
  (C (s*g)*P.comp U,C ((s*g)^2)*(P+X*P.derivative).comp (U^2))

/-- **A same-vertex double read pins the lost exposure scale before gain and inventory.**
Each candidate has positive thinning and registration scales and a degree-bounded
real inventory. The reference has at least one positive-degree coefficient different
from zero, as occurs if some degree-two-or-higher vertex has positive mass. At more
than twice the degree bound many distinct keys, equal single and double readings
identify both scales and every inventory coefficient. Two all-degree-one inventories
can instead trade horizontal scale against detector gain without changing either row.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§4.5, Problem 4.10(1), p. 126. Vadhan considers the count of unique neighbors. The global
symmetry-center and gain identification from replica data are derived here. -/
theorem recover (P Q : ℝ[X]) (s g S G : ℝ) (d : ℕ) (T : Finset ℝ)
    (pos : 0 < s ∧ 0 < g ∧ 0 < S ∧ 0 < G) (deg : P.natDegree ≤ d ∧ Q.natDegree ≤ d)
    (live : 0 < P.natDegree) (many : 2 * d < T.card) :
    ((∀ x∈T,(scans P s g).1.eval x=(scans Q S G).1.eval x ∧
      (scans P s g).2.eval x=(scans Q S G).2.eval x) ↔ s=S ∧ g=G ∧ P=Q) ∧
      scans 1 (1/2) (1/2)=scans 1 (1/4) 1 := by
  classical
  obtain ⟨ps,pg,pS,pG⟩ := pos
  let H := fun p : ℝ[X] ↦ p+X*p.derivative
  have coeff p j : (H p).coeff j=(1+j:ℝ)*p.coeff j := by
    cases j with
    | zero => simp [H]
    | succ j => simp only [H,coeff_add,coeff_X_mul,coeff_derivative,Nat.cast_succ]; ring
  have hd p : (H p).natDegree=p.natDegree := by
    apply le_antisymm
    · apply natDegree_le_iff_coeff_eq_zero.mpr; intro j big
      rw [coeff,coeff_eq_zero_of_natDegree_lt big,mul_zero]
    · by_cases nz : p=0
      · simp [nz,H]
      · apply le_natDegree_of_ne_zero; rw [coeff,coeff_natDegree]
        exact mul_ne_zero (by positivity) (leadingCoeff_ne_zero.mpr nz)
  let U := fun s : ℝ ↦ (1-C s*X : ℝ[X])
  have ud s (pos : 0<s) : (U s).natDegree=1 := by
    dsimp only [U]; rw [natDegree_sub_eq_right_of_natDegree_lt,natDegree_C_mul pos.ne',natDegree_X]
    rw [natDegree_C_mul pos.ne',natDegree_X,natDegree_one]; decide
  have deg1 p s g (pos : 0<s) : (scans p s g).1.natDegree≤p.natDegree := by
    apply (natDegree_C_mul_le ..).trans; rw [natDegree_comp]
    change _*(U s).natDegree≤_; rw [ud _ pos,mul_one]
  have deg2 p s g (pos : 0<s ∧ 0<g) : (scans p s g).2.natDegree=2*p.natDegree := by
    dsimp only [scans]; rw [natDegree_C_mul (pow_ne_zero _ (mul_ne_zero pos.1.ne' pos.2.ne')),
      natDegree_comp,natDegree_pow]
    change (H p).natDegree*(2*(U s).natDegree)=_; rw [hd,ud _ pos.1]; ring
  have even p s g (nz : s≠0) x : (scans p s g).2.eval (2/s-x)=(scans p s g).2.eval x := by
    dsimp [scans]
    simp only [eval_mul,eval_C,eval_comp,eval_pow,eval_sub,eval_one,eval_X]
    congr 2; field_simp; ring
  have uniqueAxis (f : ℝ[X]) a b (dp : 0<f.natDegree)
      (fa : ∀ x : ℝ,f.eval (a-x)=f.eval x) (fb : ∀ x : ℝ,f.eval (b-x)=f.eval x) : a=b := by
    by_contra ne; let t := b-a; have nt : t≠0 := sub_ne_zero.mpr (Ne.symm ne)
    have period x : f.eval (x+t)=f.eval x := by rw [show x+t=b-(a-x) by dsimp [t]; ring,fb,fa]
    have vals (j : ℕ) : f.eval ((j:ℝ)*t)=f.eval 0 := by
      induction j with
      | zero => simp
      | succ j ih => rw [Nat.cast_succ,add_mul,one_mul,period,ih]
    have e : f=C (f.eval 0) := by
      apply eq_of_natDegree_lt_card_of_eval_eq _ _ (f:=fun i : Fin (f.natDegree+1) ↦ (i:ℝ)*t)
        (fun i j eq ↦ Fin.ext (by exact_mod_cast mul_right_cancel₀ nt eq))
        (fun i ↦ by simpa using vals i)
      simp
    rw [e,natDegree_C] at dp; omega
  constructor
  · constructor
    · intro obs
      have eq1 : (scans P s g).1=(scans Q S G).1 := by
        apply eq_of_natDegree_lt_card_of_eval_eq _ _ (f:=fun i : T ↦ (i:ℝ)) Subtype.val_injective
          (fun i ↦ (obs _ i.2).1)
        rw [Fintype.card_coe]
        exact lt_of_le_of_lt (max_le ((deg1 P s g ps).trans deg.1) ((deg1 Q S G pS).trans deg.2))
          (by omega)
      have eq2 : (scans P s g).2=(scans Q S G).2 := by
        apply eq_of_natDegree_lt_card_of_eval_eq _ _ (f:=fun i : T ↦ (i:ℝ)) Subtype.val_injective
          (fun i ↦ (obs _ i.2).2)
        rw [Fintype.card_coe,deg2 _ _ _ ⟨ps,pg⟩,deg2 _ _ _ ⟨pS,pG⟩]; omega
      have axis := uniqueAxis (scans P s g).2 (2/s) (2/S) (by rw [deg2 _ _ _ ⟨ps,pg⟩]; omega)
        (even _ _ _ ps.ne') (fun x ↦ by rw [eq2]; exact even _ _ _ pS.ne' x)
      have ss : s=S := by field_simp at axis; linarith
      subst S
      let a := s*g; let b := s*G; have pa : 0<a := mul_pos ps pg; have pb : 0<b := mul_pos ps pG
      have lin x : a*P.eval x=b*Q.eval x := by
        have h := congrArg (eval ((1-x)/s)) eq1
        simp only [scans,eval_mul,eval_C,eval_comp,eval_sub,eval_one,eval_X] at h
        rw [show 1-s*((1-x)/s)=x by field_simp; ring] at h; exact h
      have pol : C a*P=C b*Q := Polynomial.funext (fun x ↦ by simpa using lin x)
      have HH : C a*H P=C b*H Q := by
        ext j; have eq := congrArg (fun z : ℝ[X] ↦ z.coeff j) pol; simp only [coeff_C_mul] at eq
        rw [coeff_C_mul,coeff_C_mul,coeff,coeff]; linear_combination (1+j:ℝ)*eq
      have id2 : C (a^2)*(H P).comp ((U s)^2)=C (b^2)*(H Q).comp ((U s)^2) := eq2
      have compH := congrArg (fun z : ℝ[X] ↦ z.comp ((U s)^2)) HH
      simp only [mul_comp,C_comp] at compH
      let V := (H P).comp ((U s)^2)
      have vpos : 0<V.natDegree := by dsimp [V]; rw [natDegree_comp,hd,natDegree_pow,ud _ ps]; omega
      have vne : V≠0 := by intro eq; simp [eq] at vpos
      have ab : a=b := by
        have eq : C a*(C a*V)=C b*(C a*V) := by
          change C a*(C a*((H P).comp ((U s)^2)))=C b*(C a*((H P).comp ((U s)^2)))
          conv_rhs => rw [compH]
          simpa only [pow_two,C_mul,mul_assoc] using id2
        have e := mul_right_cancel₀ (mul_ne_zero (by simpa using pa.ne') vne) eq
        exact C_injective e
      have pq : P=Q := by rw [←ab] at pol; exact mul_left_cancel₀ (by simpa using pa.ne') pol
      exact ⟨rfl,mul_left_cancel₀ ps.ne' ab,pq⟩
    · rintro ⟨rfl,rfl,rfl⟩ _ _; exact ⟨rfl,rfl⟩
  · norm_num [scans]

end MathlibExt.Combinatorics.SingletonReplicaSymmetryCenter
