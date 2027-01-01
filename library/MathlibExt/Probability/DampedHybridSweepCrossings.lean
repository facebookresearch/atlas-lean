/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Fin.Basic
import Mathlib.Tactic

/-!
# Damping-sensitive order of a hybrid sweep

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§7.3.1, hybrid argument, p. 226. Vadhan replaces successive samples to compare a test. We choose
their order to minimize an accumulated weighted square cost.
-/

@[expose] public section
namespace MathlibExt.Probability.DampedHybridSweepCrossings

/-- **Total priced squared change of the all-success mean in a hybrid sweep.**
Assume independent coordinates throughout the probability sweep. Replacement $i$
multiplies the corresponding success chance by $1+t d_i$. All original and replaced
chances must lie in the unit interval. For $t\ne0$ and a strictly positive initial product,
divide the accumulated cost by the squared initial product times $t^2$. The next bill is
then $c_i d_i^2$, and the remaining normalized bill is multiplied by the squared replacement
factor. The algebraic recurrence needs only the multipliers.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§7.3.1, hybrid argument, p. 226. Vadhan compares product experiments through intermediate
mixtures. This cost charges the squared change at each replacement in the chosen order. -/
noncomputable def cost {I : Type*} (c d : I → ℝ) (t : ℝ) : List I → ℝ
  | [] => 0
  | i::l => c i*(d i)^2+(1+t*d i)^2*cost c d t l

private theorem orderLaw {I : Type*} (c d : I → ℝ) (t : ℝ) (pt : 0 < t)
    (pos : ∀ i, 0 < c i ∧ 0 < d i) (l : List I) :
    (∀ L : List I,l.Perm L → cost c d t l≤cost c d t L) ↔
      l.Pairwise (fun i j ↦ (2/d i+t)/c i ≤ (2/d j+t)/c j) := by
  let key := fun i ↦ (2/d i+t)/c i
  have adj i j L : cost c d t (i::j::L)≤cost c d t (j::i::L) ↔ key i≤key j := by
    let h := t*c i*(d i)^2*c j*(d j)^2
    have ph : 0<h := mul_pos (mul_pos (mul_pos (mul_pos pt (pos i).1)
      (sq_pos_of_pos (pos i).2)) (pos j).1) (sq_pos_of_pos (pos j).2)
    have e : cost c d t (i::j::L)-cost c d t (j::i::L)=h*(key i-key j) := by
      dsimp [cost,h,key]; field_simp [(pos i).1.ne',(pos i).2.ne',(pos j).1.ne',(pos j).2.ne']; ring
    rw [←sub_nonpos,e]; constructor
    · intro z; by_contra! large; exact (mul_pos ph (sub_pos.mpr large)).not_ge z
    · intro z; exact mul_nonpos_of_nonneg_of_nonpos ph.le (sub_nonpos.mpr z)
  have move a (p q : List I) (head : ∀ i∈p,key a≤key i) :
      cost c d t (a::(p++q))≤cost c d t (p++a::q) := by
    induction p with
    | nil => exact le_rfl
    | cons i p ih =>
      apply le_trans ((adj a i (p++q)).mpr (head i (by simp)))
      dsimp only [List.cons_append,cost]
      have earlier := ih (fun j h ↦ head j (by simp [h]))
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left earlier (sq_nonneg _))
  induction l with
  | nil => simp
  | cons a l ih =>
    constructor
    · intro best
      have ptail : l.Pairwise (fun i j ↦ key i≤key j) := ih.mp (by
        intro L h; have b := best _ (h.cons a); dsimp only [cost] at b
        have p : 0<1+t*d a := by have e := mul_pos pt (pos a).2; linarith
        exact (le_of_mul_le_mul_left (le_of_add_le_add_left b) (sq_pos_of_pos p)))
      rw [List.pairwise_cons]; refine ⟨?_,ptail⟩
      cases l with
      | nil => simp
      | cons j l =>
        have first := (adj a j l).mp (best _ (List.Perm.swap j a l))
        intro i hi; rcases List.mem_cons.mp hi with e|e
        · simpa [e] using first
        · exact first.trans ((List.pairwise_cons.mp ptail).1 i e)
    · intro ordered L h
      obtain ⟨head,tail⟩ := List.pairwise_cons.mp ordered
      obtain ⟨p,q,rfl⟩ := List.mem_iff_append.mp (h.mem_iff.mp (List.mem_cons_self ..))
      have rearr := (h.trans List.perm_middle).cons_inv
      have b := ih.mpr tail _ rearr
      have before i (hi : i ∈ p) : key a ≤ key i :=
        head i (rearr.mem_iff.mpr (List.mem_append_left _ hi))
      apply le_trans _ (move a p q before); dsimp only [cost]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left b (sq_nonneg _))

/-- **Every pair priority can reverse at its own damping level in a prescribed band.**
At positive damping, strictly positive loads and prices on any list of
coordinates give the least cost over its permutations exactly in nondecreasing
order of $(2/d_i+t)/c_i$, with ties permitted. For any finite row length and
any positive open interval, a single choice of positive loads and prices
makes all unordered pairs cross at distinct levels strictly inside the band.
Their priority differences change sign there, not merely touch zero. The
costs describe feasible probability sweeps on that bounded band by taking
the starting success chances sufficiently small and strictly positive.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§7.3.1, hybrid argument, p. 226. Vadhan uses chains of hybrid product inputs. Optimizing all pair
priorities of a squared-change bill as the replacements are damped is derived here. -/
theorem switches (n : ℕ) (lo hi : ℝ) (band : 0 < lo ∧ lo < hi) :
    (∀ (c d : Fin n → ℝ) (t : ℝ),0<t → (∀ i,0<c i ∧ 0<d i) → ∀ l : List (Fin n),
      (∀ L,l.Perm L → cost c d t l≤cost c d t L) ↔
        l.Pairwise (fun i j ↦ (2/d i+t)/c i ≤ (2/d j+t)/c j)) ∧
    ∃ (c d v : Fin n → ℝ) (T : Fin n → Fin n → ℝ),
      (∀ i,0<c i ∧ 0<d i) ∧ StrictMono v ∧ (∀ i j,i<j → T i j∈Set.Ioo lo hi) ∧
      (∀ i j k l,i<j → k<l → T i j=T k l → i=k ∧ j=l) ∧
      ∀ i j t,(2/d i+t)/c i-(2/d j+t)/c j=(v i-v j)*(t-T i j) := by
  refine ⟨fun c d t ht good l ↦ orderLaw c d t ht good l,?_⟩
  let v := fun i : Fin n ↦ (2:ℝ)^i.val; let S := (2:ℝ)^n
  have pos i : 0<v i := by dsimp [v]; positivity
  have ps : 0<S := by dsimp [S]; positivity
  have mono : StrictMono v := fun i j h ↦ pow_lt_pow_right₀ (by norm_num) h
  have bound i : v i<S := pow_lt_pow_right₀ (by norm_num) i.isLt
  let u := (hi-lo)/(4*S); have pu : 0<u := div_pos (sub_pos.mpr band.2) (by positivity)
  have ux : u*(4*S)=hi-lo := div_mul_cancel₀ _ (by positivity)
  let b := fun i ↦ 1+lo*(S-v i)+u*(S^2-(v i)^2)
  have pb i : 0<b i := by
    have p := mul_pos band.1 (sub_pos.mpr (bound i))
    have q := mul_pos pu (mul_pos (sub_pos.mpr (bound i)) (add_pos ps (pos i)))
    dsimp [b]; nlinarith only [p,q]
  let c := fun i ↦ 1/v i; let d := fun i ↦ 2*v i/b i
  let T := fun i j ↦ lo+u*(v i+v j)
  have key i t : (2/d i+t)/c i=b i+t*v i := by dsimp only [d,c]; field_simp [(pos i).ne',(pb i).ne']
  have sep {i j k l : Fin n} (ij : i<j) (kl : k<l) (jl : j<l) : v i+v j<v k+v l := by
    have step : 2*v j≤v l := by
      dsimp only [v]; rw [mul_comm,←pow_succ]; exact pow_le_pow_right₀ (by norm_num) jl
    linarith only [mono ij,step,pos k]
  have good i : 0 < c i ∧ 0 < d i :=
    ⟨one_div_pos.mpr (pos i), div_pos (mul_pos (by norm_num) (pos i)) (pb i)⟩
  refine ⟨c, d, v, T, good, mono, ?_, ?_, ?_⟩
  · intro i j _; exact ⟨lt_add_of_pos_right _ (mul_pos pu (add_pos (pos i) (pos j))),by
      have pi := mul_pos pu (sub_pos.mpr (bound i))
      have pj := mul_pos pu (sub_pos.mpr (bound j))
      dsimp [T]; nlinarith only [ux, pi, pj, mul_pos pu ps]⟩
  · intro i j k l ij kl eq
    have sums : v i + v j = v k + v l := mul_left_cancel₀ pu.ne' (add_left_cancel eq)
    have e : j=l := by
      rcases lt_trichotomy j l with h|h|h
      · exact ((sep ij kl h).ne sums).elim
      · exact h
      · exact ((sep kl ij h).ne sums.symm).elim
    exact ⟨mono.injective (by rw [e] at sums; linarith only [sums]),e⟩
  · intro i j t; rw [key,key]; dsimp only [b,T]; ring

end MathlibExt.Probability.DampedHybridSweepCrossings
