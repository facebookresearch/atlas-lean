/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.IntegralWitness
public import Mathlib.LinearAlgebra.Matrix.AbsoluteValue
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Algebra.Order.Star.Rat
import MathlibExt.Analysis.Convex.RationalLinearFeasibilityBound
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.ByContra

/-! # Short rational certificates for linear inequalities

A feasible polyhedron need not itself have a vertex. Keep the coordinate orthant of one
feasible point, then walk to a point whose tight normals span. The Gram matrix of the tight
rows yields a *positive common denominator* and signed numerators with determinant bounds.
-/

@[expose] public section
namespace Cslib.Complexity.LinearWitness
open Finset Matrix
open scoped BigOperators Matrix
private def inactive {I J : Type*} [Fintype I] [Fintype J] (A : Matrix I J ℚ)
    (b : I → ℚ) (x : J → ℚ) := univ.filter fun i => A.mulVec x i < b i
private theorem tight_point {I J : Type*} [Fintype I] [Fintype J] (A : Matrix I J ℚ)
    (b : I → ℚ) (full : Function.Injective A.mulVec) (x : J → ℚ) (hx : A.mulVec x ≤ b) :
    ∃ y, A.mulVec y ≤ b ∧ (inactive A b y).card ≤ (inactive A b x).card ∧
      ∀ d, (∀ i, A.mulVec y i = b i → A.mulVec d i = 0) → d = 0 := by
  classical
  by_cases done : ∀ d, (∀ i, A.mulVec x i = b i → A.mulVec d i = 0) → d = 0
  · exact ⟨x,hx,le_rfl,done⟩
  · push Not at done
    obtain ⟨v,ker,ne⟩ := done
    have nz : ∃ i, A.mulVec v i ≠ 0 := by
      by_contra! h
      exact ne (full (by rw [Matrix.mulVec_zero]; exact funext h : A.mulVec v = A.mulVec 0))
    obtain ⟨j,hj⟩ := nz
    have orient : ∃ d, (∀ i, A.mulVec x i = b i → A.mulVec d i = 0) ∧ 0 < A.mulVec d j := by
      rcases lt_or_gt_of_ne hj with neg | pos
      · exact ⟨-v,fun i h => by simp [Matrix.mulVec_neg,ker i h],by simp [Matrix.mulVec_neg,neg]⟩
      · exact ⟨v,ker,pos⟩
    obtain ⟨d,kernel,pos⟩ := orient
    let u := A.mulVec x; let v := A.mulVec d
    let ratio i := (b i-u i)/v i
    let candidates := univ.filter fun i => 0 < v i
    obtain ⟨k,hk,small⟩ := candidates.exists_min_image ratio ⟨j,by simpa [candidates,v] using pos⟩
    have vk : 0 < v k := by simpa [candidates] using hk
    let r := ratio k
    have hr : 0 ≤ r := div_nonneg (sub_nonneg.mpr (hx k)) vk.le
    let y := x + r • d
    have line (i) : A.mulVec y i = u i+r*v i := by simp [y,u,v,Matrix.mulVec_add,Matrix.mulVec_smul]
    have feasible (i) : A.mulVec y i ≤ b i := by
      rw [line]; by_cases h : 0 < v i
      · have le : r ≤ ratio i := small i (by simpa [candidates] using h)
        have mul := (le_div_iff₀ h).mp le; linarith
      · have mul := mul_nonpos_of_nonneg_of_nonpos hr (le_of_not_gt h)
        have := hx i; change u i ≤ _ at this; linarith
    have keep (i) (h : A.mulVec x i = b i) : A.mulVec y i = b i := by
      simp [line,u,v,kernel i h,h]
    have tight : A.mulVec y k = b k := by
      rw [line]; have eq : r*v k = b k-u k := div_mul_cancel₀ _ vk.ne'; linarith
    have loose : A.mulVec x k < b k := lt_of_le_of_ne (hx k) (fun h => vk.ne' (kernel k h))
    have sub : inactive A b y ⊆ inactive A b x := by
      intro i hi; simp only [inactive,mem_filter,mem_univ,true_and] at hi ⊢
      exact lt_of_le_of_ne (hx i) (fun eq => hi.ne (keep i eq))
    have less : (inactive A b y).card < (inactive A b x).card := by
      apply Finset.card_lt_card; refine (Finset.ssubset_iff_subset_ne).mpr ⟨sub,?_⟩
      intro eq; have h : k ∈ inactive A b x := by simpa [inactive] using loose
      rw [←eq] at h; simp [inactive,tight] at h
    obtain ⟨z,hz,le,kern⟩ := tight_point A b full y feasible
    exact ⟨z,hz,le.trans less.le,kern⟩
termination_by (inactive A b x).card

private def castQ {I J} (A : Matrix I J ℤ) : Matrix I J ℚ := A.map (Int.castRingHom ℚ)
private theorem scale_cramer {J : Type*} [Fintype J] [DecidableEq J] (G : Matrix J J ℚ)
    (x : J → ℚ) : G.cramer (G.mulVec x) = G.det • x := by
  rw [Matrix.cramer_eq_adjugate_mulVec,Matrix.mulVec_mulVec,Matrix.adjugate_mul,Matrix.smul_mulVec,
    Matrix.one_mulVec]
private theorem cdet {J : Type*} [Fintype J] [DecidableEq J] (A : Matrix J J ℤ) :
    (↑A.det : ℚ) = (castQ A).det := Int.cast_det A
private theorem gram_sol {I J : Type*} [Fintype I] [Fintype J] [DecidableEq J]
    (C : Matrix I J ℤ) (b : I → ℤ) (x : J → ℚ) (eq : (castQ C).mulVec x = fun i => (b i : ℚ))
    (inj : Function.Injective (castQ C).mulVec) :
    let G := Cᵀ*C
    let h := Cᵀ.mulVec b
    0 < G.det ∧ ∀ j, (↑((G.updateCol j h).det) : ℚ) = (G.det : ℚ)*x j := by
  let K := castQ C
  have gram : castQ (Cᵀ*C) = Kᴴ*K := by
    ext i j; simp [K,castQ,Matrix.mul_apply,Matrix.transpose_apply]
  have rhs : (fun j => ((Cᵀ.mulVec b j : ℤ) : ℚ)) = Kᴴ.mulVec (fun i => (b i : ℚ)) := by
    funext i; simp [K,castQ,Matrix.mulVec,dotProduct]
  have PD : (Kᴴ*K).PosDef := Matrix.PosDef.conjTranspose_mul_self K inj
  dsimp only; constructor
  · have pd := PD.det_pos; rw [←gram,←cdet] at pd; exact_mod_cast pd
  · intro j; let G := Cᵀ*C; let h := Cᵀ.mulVec b
    have upd : castQ (G.updateCol j h) = (castQ G).updateCol j (fun i => (h i : ℚ)) := by
      ext i a; by_cases e : a = j <;> simp [castQ,e]
    change ((G.updateCol j h).det : ℚ) = (G.det : ℚ)*x j
    rw [cdet,upd,←Matrix.cramer_apply,cdet]
    have rhs' : (fun i => (h i : ℚ)) = (castQ G).mulVec x := by
      rw [rhs,←eq,Matrix.mulVec_mulVec,gram]
    rw [rhs',scale_cramer]; rfl
private theorem gram_entry {I J : Type*} [Fintype I] (A : Matrix I J ℤ) (b : I → ℤ)
    (U : ℕ) (ac : ∀ i j, |A i j| ≤ (U : ℤ)) (bc : ∀ i, |b i| ≤ (U : ℤ)) :
    (∀ j l, |(Aᵀ*A) j l| ≤ (Fintype.card I : ℤ)*U^2) ∧
    ∀ j, |(Aᵀ.mulVec b) j| ≤ (Fintype.card I : ℤ)*U^2 := by
  have sum (f g : I → ℤ) (a : ∀ i, |f i| ≤ (U : ℤ)) (c : ∀ i, |g i| ≤ (U : ℤ)) :
      |∑ i, f i*g i| ≤ (Fintype.card I : ℤ)*U^2 := calc
    _ ≤ ∑ i, |f i*g i| := Finset.abs_sum_le_sum_abs ..
    _ ≤ ∑ _ : I, (U : ℤ)^2 := by
      gcongr with i; rw [abs_mul,pow_two]; gcongr <;> first | exact a _ | exact c _
    _ = _ := by simp
  exact ⟨fun j l => sum _ _ (fun i => ac i j) (fun i => ac i l),
    fun j => sum _ _ (fun i => ac i j) bc⟩
private theorem det_bound {J : Type*} [Fintype J] [DecidableEq J] (G : Matrix J J ℤ) (H : ℤ)
    (h : ∀ i j, |G i j| ≤ H) : |G.det| ≤ ((Fintype.card J).factorial : ℤ)*H^(Fintype.card J) := by
  simpa [nsmul_eq_mul] using (Matrix.det_le (abv := AbsoluteValue.abs) h)

-- Rows span ℚ^J before tight rows are selected.
private theorem full_witness {I J : Type*} [Fintype I] [Fintype J]
    (A : Matrix I J ℤ) (b : I → ℤ) (U : ℕ) (ha : ∀ i j, |A i j| ≤ (U : ℤ))
    (hb : ∀ i, |b i| ≤ (U : ℤ)) (full : Function.Injective (castQ A).mulVec)
    (feas : ∃ x, (castQ A).mulVec x ≤ fun i => (b i : ℚ)) :
    let B := ((Fintype.card J).factorial : ℤ)*((Fintype.card I : ℤ)*U^2)^Fintype.card J
    ∃ (d : ℤ) (z : J → ℤ), 0 < d ∧ d ≤ B ∧ (∀ j, |z j| ≤ B) ∧
      ∀ i, A.mulVec z i ≤ b i*d := by
  classical
  obtain ⟨x,hx⟩ := feas
  obtain ⟨y,hy,_,kern⟩ := tight_point (castQ A) (fun i => (b i : ℚ)) full x hx
  let active (i : I) := (castQ A).mulVec y i = (b i : ℚ)
  let C : Matrix I J ℤ := Matrix.of fun i j => if active i then A i j else 0
  let f (i : I) := if active i then b i else 0
  have row (v : J → ℚ) (i : I) :
      (castQ C).mulVec v i = if active i then (castQ A).mulVec v i else 0 := by
    by_cases e : active i <;> simp [C,castQ,Matrix.mulVec,dotProduct,e]
  have solve : (castQ C).mulVec y = fun i => (f i : ℚ) := by
    funext i; rw [row]; by_cases e : active i
    · simp only [e,ite_true,f]; exact e
    · simp [f,e]
  have inj : Function.Injective (castQ C).mulVec := by
    intro u v eq; have zero := kern (u-v) (fun i hi => by
      have one := congrFun eq i; simp only [row,show active i from hi,ite_true] at one
      simp [Matrix.mulVec_sub,one])
    exact sub_eq_zero.mp zero
  obtain ⟨pos,coords⟩ := gram_sol C f y solve inj
  let G := Cᵀ*C; let h := Cᵀ.mulVec f; let d := G.det; let z j := (G.updateCol j h).det
  have bounds := gram_entry C f U (fun i j => by by_cases e : active i <;> simp [C,e,ha])
    (fun i => by by_cases e : active i <;> simp [f,e,hb])
  refine ⟨d,z,pos,by simpa only [d,G,abs_of_pos pos] using det_bound _ _ bounds.1,
    fun j => det_bound _ _ ?_,?_⟩
  · intro l v; by_cases eq : v = j <;> simp [eq,bounds.1,bounds.2,G,h]
  · intro i; have mul := mul_le_mul_of_nonneg_right (hy i)
      (show 0 ≤ (d : ℚ) by exact_mod_cast pos.le)
    have ident : (↑(A.mulVec z i) : ℚ) = (castQ A).mulVec y i*d := by
      simp only [Matrix.mulVec,dotProduct,Int.cast_sum,Int.cast_mul,Finset.sum_mul]
      apply Finset.sum_congr rfl; intro j _; change (A i j : ℚ)*(z j : ℚ) = (A i j : ℚ)*y j*d
      rw [show (z j : ℚ) = (d : ℚ)*y j from coords j]; ring
    change (castQ A).mulVec y i*d ≤ (b i : ℚ)*d at mul
    rw [←ident] at mul; exact_mod_cast mul

private theorem short_int {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ) (b : Fin m → ℤ)
    (U : ℕ) (hU : 1 ≤ U) (ha : ∀ i j, |A i j| ≤ (U : ℤ)) (hb : ∀ i, |b i| ≤ (U : ℤ))
    (feas : ∃ x, (castQ A).mulVec x ≤ fun i => (b i : ℚ)) :
    let B := (n.factorial : ℤ)*(((m+n : ℕ) : ℤ)*U^2)^n
    ∃ (d : ℤ) (z : Fin n → ℤ), 0 < d ∧ d ≤ B ∧ (∀ j, |z j| ≤ B) ∧
      ∀ i, A.mulVec z i ≤ b i*d := by
  classical
  obtain ⟨x,hx⟩ := feas
  let sign (j : Fin n) : ℤ := if x j < 0 then 1 else -1
  let C : Matrix (Fin m ⊕ Fin n) (Fin n) ℤ :=
    Matrix.of (Sum.elim A (fun i j => if j = i then sign i else 0))
  let f : Fin m ⊕ Fin n → ℤ := Sum.elim b (fun _ => 0)
  have atL (v : Fin n → ℚ) (i : Fin m) : (castQ C).mulVec v (.inl i) = (castQ A).mulVec v i := rfl
  have atR (v : Fin n → ℚ) (j : Fin n) : (castQ C).mulVec v (.inr j) = (sign j : ℚ)*v j := by
    change (∑ l : Fin n, ((if l = j then sign j else 0 : ℤ) : ℚ)*v l) = _
    simp [apply_ite,ite_mul]
  have full : Function.Injective (castQ C).mulVec := by
    intro u v eq; funext j; have e := congrFun eq (.inr j); rw [atR,atR] at e
    by_cases l : x j < 0 <;> simpa [sign,l] using e
  have feas' : (castQ C).mulVec x ≤ fun i => (f i : ℚ) := by
    rintro (i | j)
    · exact hx i
    · rw [atR]; by_cases l : x j < 0 <;> simp [f,sign,l] <;> linarith
  have cb (i j) : |C i j| ≤ (U : ℤ) := by
    rcases i with i | i
    · exact ha i j
    · change |(if j = i then sign i else 0)| ≤ (U : ℤ)
      have le : (1 : ℤ) ≤ U := by exact_mod_cast hU
      by_cases e : j = i <;> by_cases l : x i < 0 <;> simp [sign,e,l,le]
  have fb (i) : |f i| ≤ (U : ℤ) := by
    rcases i with i | j <;> first | exact hb _ | simp [f]
  obtain ⟨d,z,hd,bd,bz,good⟩ := full_witness C f U cb fb full ⟨x,feas'⟩
  exact ⟨d,z,hd,by simpa using bd,by simpa using bz,fun i => good (.inl i)⟩

/-! **Dense rational inequalities with a right-hand side in each row.**
A row evaluated at `some j` gives the coefficient of variable $j$; `none` gives its right-hand
side. Coordinates of solutions are unrestricted rational numbers, not necessarily nonnegative.
This includes systems with empty feasible sets, dependent rows, no rows or no columns.

Source: Arora and Barak, joint 8 January 2007 draft, §2.1, Example 2.2, p. 40,
<https://theory.cs.princeton.edu/complexity/book.pdf>.
The dense rational row representation is `IntegralWitness.System`. -/

/-- **Feasibility by a rational assignment.**
Each row's rational scalar product with the assignment must be no larger than its right-hand
side. No vertex, strict interior, pointedness or boundedness is a hypothesis on the polyhedron.

Source: Arora and Barak, joint 8 January 2007 draft, §2.1, Example 2.2, p. 40,
<https://theory.cs.princeton.edu/complexity/book.pdf>.
The source asks for a rational assignment satisfying every row. -/
def Feasible {m n} (R : IntegralWitness.System m n) : Prop := ∃ x : Fin n → ℚ, ∀ i,
  (∑ j, R i (some j)*x j) ≤ R i none
private def denom {n : ℕ} (r : Option (Fin n) → ℚ) := ∏ j, (r j).den
private def clearAt {n : ℕ} (r : Option (Fin n) → ℚ) (j : Option (Fin n)) : ℤ :=
  (r j).num * ((denom r / (r j).den : ℕ) : ℤ)
private theorem denom_pos {n : ℕ} (r : Option (Fin n) → ℚ) : 0 < denom r :=
  Finset.prod_pos fun i _ => (r i).den_pos
private theorem cleared {n : ℕ} (r : Option (Fin n) → ℚ) (j : Option (Fin n)) :
    ((clearAt r j : ℤ) : ℚ) = (denom r : ℚ)*r j := by
  have dvd : (r j).den ∣ denom r := Finset.dvd_prod_of_mem _ (mem_univ j)
  have h := Nat.div_mul_cancel dvd
  have pos : (0 : ℚ) < (r j).den := by exact_mod_cast (r j).den_pos
  simp only [clearAt,Int.cast_mul,Int.cast_natCast,←Rat.mul_den_eq_num]
  have eq : (((denom r/(r j).den : ℕ) : ℚ)*(r j).den) = denom r := by exact_mod_cast h
  rw [←eq]; ring
private def matrix {m n} (R : IntegralWitness.System m n) : Matrix (Fin m) (Fin n) ℤ :=
  Matrix.of fun i j => clearAt (R i) (some j)
private def rhs {m n} (R : IntegralWitness.System m n) (i : Fin m) := clearAt (R i) none
private theorem clear_feasible {m n} (R : IntegralWitness.System m n) : Feasible R ↔
    ∃ x, (castQ (matrix R)).mulVec x ≤ fun i => (rhs R i : ℚ) := by
  have eq (i) (x : Fin n → ℚ) : (castQ (matrix R)).mulVec x i =
      (denom (R i) : ℚ)*∑ j, R i (some j)*x j := by
    simp [castQ,matrix,Matrix.mulVec,dotProduct,cleared,Finset.mul_sum,mul_assoc]
  unfold Feasible; apply exists_congr; intro x
  change (∀ i, _ ≤ _) ↔ ∀ i, _ ≤ _; apply forall_congr'; intro i
  rw [eq,show (rhs R i : ℚ) = _ from cleared (R i) none]
  exact (mul_le_mul_iff_right₀ (by exact_mod_cast denom_pos (R i) : 0 < (denom (R i) : ℚ))).symm

/-- **Common-denominator integer certificate checker.**
Clear each row's positive denominators, including its right-hand side. Interpret the candidate
as signed numerators $z_j$ over one positive $d$. Test $A'z\le d b'$ using only integer scalar
products and comparisons; zero or negative denominators are rejected before interpretation.

Source: Arora and Barak, joint 8 January 2007 draft, §2.1, Example 2.2, p. 40,
<https://theory.cs.princeton.edu/complexity/book.pdf>.
The source identifies a rational assignment as the certificate. The integer verifier with a
common denominator is defined here. -/
@[no_expose] def check {m n} (R : IntegralWitness.System m n) (d : ℤ) (z : Fin n → ℤ) : Bool :=
  decide (0 < d ∧ ∀ i, (matrix R).mulVec z i ≤ rhs R i*d)
private theorem check_sound {m n} (R : IntegralWitness.System m n)
    (d : ℤ) (z : Fin n → ℤ) (h : check R d z = true) :
    Feasible R := by
  obtain ⟨pos,ok⟩ : 0 < d ∧ ∀ i, (matrix R).mulVec z i ≤ rhs R i*d := of_decide_eq_true h
  apply (clear_feasible R).mpr; refine ⟨fun j => (z j : ℚ)/d,fun i => ?_⟩
  have eq : (castQ (matrix R)).mulVec (fun j => (z j : ℚ)/d) i = ((matrix R).mulVec z i : ℚ)/d := by
    simp [castQ,Matrix.mulVec,dotProduct,div_eq_mul_inv,Finset.sum_mul,mul_assoc]
  rw [eq]; apply (div_le_iff₀ (by exact_mod_cast pos : (0 : ℚ) < d)).mpr
  change ((matrix R).mulVec z i : ℚ) ≤ (rhs R i : ℚ)*d; exact_mod_cast ok i

/-! **Input field-width assumption for the certificate bound.**
All reduced numerator magnitudes and positive denominators in the explicit matrix and its
right-hand side are at most $2^B$. The size bound below is polynomial in the two dimensions
and this binary width, not polynomial in the magnitudes of the coefficients.

Source: Arora and Barak, joint 8 January 2007 draft, §2.1, Example 2.2, p. 40,
<https://theory.cs.princeton.edu/complexity/book.pdf>.
This is the field-width convention `IntegralWitness.Bounded`. -/

private theorem clear_bound {m n B} (R : IntegralWitness.System m n)
    (hb : IntegralWitness.Bounded R B) (i j) :
    |clearAt (R i) j| ≤ (2 : ℤ)^(B*(n+2)) := by
  have dd : denom (R i) ≤ (2^B)^(n+1) := calc
    _ ≤ ∏ _ : Option (Fin n), 2^B := Finset.prod_le_prod fun k _ => (hb i k).2
    _ = _ := by simp
  have div := (Nat.div_le_self (denom (R i)) (R i j).den).trans dd
  simp only [clearAt,abs_mul,Int.abs_natCast]
  calc
    _ ≤ (2 : ℤ)^B * (2^B)^(n+1) := by
      apply mul_le_mul (hb i j).1 _ (by positivity) (by positivity)
      exact_mod_cast div
    _ = _ := by rw [←pow_succ',←pow_mul]

/-- **A common polynomial magnitude width for all fields of a short LP witness.**
Use $1+n(n+(m+n)+2B(n+2))$ bits per unsigned magnitude. This loose width accommodates the
determinants of the tight-row normal equations after row clearing. The sign
of each numerator needs one further bit. The formula does not require a prior vertex bound.

Source: Arora and Barak, joint 8 January 2007 draft, §2.1, Example 2.2, p. 40,
<https://theory.cs.princeton.edu/complexity/book.pdf>.
The polynomial magnitude bound is proved here; the source does not specify this width. -/
def width (m n B : ℕ) := 1+n*(n+(m+n)+2*(B*(n+2)))
private theorem capacity (m n B : ℕ) :
    n.factorial*((m+n)*(2^(B*(n+2)))^2)^n < 2^(width m n B) := by
  let k := B*(n+2)
  have h := MathlibExt.Analysis.Convex.LPBasic.factorial_mul_pow_le_two_pow n (m+n) k
  have hp : ((m+n)*(2^k)^2)^n ≤ ((m+n)*4^k+1)^n := by
    apply Nat.pow_le_pow_left; rw [← pow_mul, mul_comm k 2, pow_mul]; norm_num
  change n.factorial*((m+n)*(2^k)^2)^n < 2^(1+n*(n+(m+n)+2*k))
  apply lt_of_le_of_lt ((Nat.mul_le_mul_left _ hp).trans h); rw [pow_add]
  have := Nat.two_pow_pos (n*(n+(m+n)+2*k)); omega

/-- **Every feasible rational system has a short checked assignment.**
Consider $m$ inequalities in $n$ variables. Suppose each input numerator has absolute value at
most $2^B$ and each reduced denominator is at most $2^B$, including on the right-hand side.
Feasibility is equivalent to a checked assignment with one positive common denominator and
signed numerators, each of magnitude strictly below $2^w$ for the stated width $w$. The
feasible region need not have a vertex. The result asserts existence, not an algorithm for
finding such an assignment.

Source: Arora–Barak, joint 8 January 2007 draft, §2.1, rational linear programming in
Example 2.2, p. 40, <https://theory.cs.princeton.edu/complexity/book.pdf>. The text specifies
the assignment certificate; the common-denominator construction and size proof are supplied here. -/
theorem small_certificate {m n B} (R : IntegralWitness.System m n)
    (bound : IntegralWitness.Bounded R B) : Feasible R ↔
    ∃ (d : ℤ) (z : Fin n → ℤ), 0 < d ∧ d.natAbs < 2^(width m n B) ∧
      (∀ j, (z j).natAbs < 2^(width m n B)) ∧ check R d z = true := by
  constructor
  · intro feas
    let U := 2^(B*(n+2))
    have coeff (i j) : |matrix R i j| ≤ (U : ℤ) := by exact_mod_cast clear_bound R bound i (some j)
    have const (i) : |rhs R i| ≤ (U : ℤ) := by exact_mod_cast clear_bound R bound i none
    obtain ⟨d,z,pos,bd,bz,pass⟩ := short_int (matrix R) (rhs R) U (Nat.two_pow_pos _) coeff const
      ((clear_feasible R).mp feas)
    have lim : ((n.factorial : ℤ)*(((m+n : ℕ) : ℤ)*U^2)^n) < (2 : ℤ)^width m n B := by
      exact_mod_cast capacity m n B
    refine ⟨d,z,pos,?_,?_,by simpa [check,pos] using pass⟩
    · have eq : (d.natAbs : ℤ) = d := (Int.natCast_natAbs d).trans (abs_of_pos pos)
      exact_mod_cast (show (d.natAbs : ℤ) < (2 : ℤ)^width m n B by rw [eq]; exact bd.trans_lt lim)
    · intro j; have h := (bz j).trans_lt lim
      rw [←Int.natCast_natAbs] at h; exact_mod_cast h
  · rintro ⟨d,z,_,_,_,h⟩; exact check_sound R d z h

private def bits (w a : ℕ) := List.ofFn fun j : Fin w => a.testBit j.val
private def readBits (s : List Bool) := (BitVec.ofBoolListLE s).toNat
private theorem read_bits (w a : ℕ) (h : a < 2 ^ w) : readBits (bits w a) = a := by
  apply Nat.eq_of_testBit_eq; intro j
  rw [readBits,BitVec.testBit_toNat,BitVec.getLsbD_ofBoolListLE,List.getD_eq_getElem?_getD]
  by_cases hi : j < w
  · simp [bits,hi]
  · have clear : a.testBit j = false := Nat.testBit_lt_two_pow
      (h.trans_le (Nat.pow_le_pow_right (by decide) (show w ≤ j by omega)))
    simp [bits,hi,clear]
private def signed (w : ℕ) (z : ℤ) := decide (z < 0) :: bits w z.natAbs
private def entries (w : ℕ) : List ℤ → List Bool
  | [] => [] | z::zs => signed w z ++ entries w zs
private def getEntries (w : ℕ) : ℕ → List Bool → List ℤ
  | 0,_ => []
  | n+1,s => let a : ℤ := readBits (s.tail.take w)
             (if s.head?.getD false then -a else a) :: getEntries w n (s.tail.drop w)
private theorem sliced (w a : ℕ) (s : List Bool) : (bits w a ++ s).take w = bits w a ∧
    (bits w a ++ s).drop w = s := by
  have l : (bits w a).length = w := by simp [bits]
  exact ⟨by simpa only [l] using List.take_left (l₁ := bits w a) (l₂ := s),
    by simpa only [l] using List.drop_left (l₁ := bits w a) (l₂ := s)⟩
private theorem list_round (w : ℕ) (l : List ℤ) (h : ∀ z ∈ l, z.natAbs < 2 ^ w) :
    getEntries w l.length (entries w l) = l := by
  induction l with
  | nil => rfl
  | cons z zs ih =>
    simp only [List.length_cons,entries,signed,List.cons_append,getEntries,List.tail_cons,
      List.head?_cons,Option.getD_some,sliced,read_bits _ _ (h z (by simp)),decide_eq_true_eq,
      ih (fun t ht => h t (by simp [ht])),List.cons.injEq,and_true,Int.natCast_natAbs]
    split_ifs with neg
    · rw [abs_of_neg neg,neg_neg]
    · exact abs_of_nonneg (le_of_not_gt neg)
private theorem list_len (w : ℕ) (l : List ℤ) : (entries w l).length = l.length*(w+1) := by
  induction l with
  | nil => simp [entries]
  | cons z zs ih => simp [entries,signed,bits,ih,Nat.succ_mul]; omega

/-- **Check a fixed-width binary LP certificate.**
A word of length $w+n(w+1)$ is read as follows. Its first $w$ bits are the common denominator
$d$, an unsigned number in little-endian order. Then, for each variable in coordinate order,
come one sign bit and $w$ magnitude bits (little-endian): the numerator is minus the magnitude
when the sign bit is `true` and the magnitude when it is `false`, so a zero magnitude gives
zero with either sign bit. The word is accepted exactly when its length is $w+n(w+1)$ and
$d$ and these numerators pass the integer row check `check`, which requires $d>0$; in
particular a zero common denominator cannot pass.

Source: Arora and Barak, joint 8 January 2007 draft, §2.1, Example 2.2, p. 40,
<https://theory.cs.princeton.edu/complexity/book.pdf>.
The source identifies the assignment certificate. The fixed-width bit verifier is defined
here. -/
@[no_expose] def verify {m n} (R : IntegralWitness.System m n) (w : ℕ) (s : List Bool) : Bool :=
  if s.length = w+n*(w+1) then
    let d : ℤ := readBits (s.take w)
    let z := getEntries w n (s.drop w)
    check R d (fun j => z[j.val]?.getD 0)
  else false

/-- **A certificate of predetermined polynomial length exists exactly for feasible systems.**
Suppose every reduced input numerator magnitude and denominator, including those on the
right-hand side, is at most $2^B$. Take $w$ to be the stated magnitude width for $m$ rows and
$n$ variables. The system is feasible exactly when an accepted word of length $w+n(w+1)$
exists. Any accepted word supplies a rational solution, regardless of how the word was
obtained.

Source: Arora–Barak, joint 8 January 2007 draft, §2.1, Example 2.2 (LP), p. 40,
<https://theory.cs.princeton.edu/complexity/book.pdf>. This proves a bit-length bound and
verifier correctness; it is not a bit-level running-time theorem for a particular TM. -/
theorem binary_certificate {m n B} (R : IntegralWitness.System m n)
    (h : IntegralWitness.Bounded R B) :
    let w := width m n B
    Feasible R ↔ ∃ s : List Bool, s.length = w+n*(w+1) ∧ verify R w s = true := by
  let w := width m n B
  constructor
  · intro feas; obtain ⟨d,z,pos,hd,hz,ok⟩ := (small_certificate R h).mp feas
    let zs := List.ofFn z
    let enc := bits w d.natAbs ++ entries w zs
    have l : enc.length = w+n*(w+1) := by simp [enc,bits,list_len,zs]
    refine ⟨enc,l,?_⟩
    have dec := list_round w zs (fun a ha => by obtain ⟨i,rfl⟩ := List.mem_ofFn.mp ha; exact hz i)
    have len : zs.length = n := by simp [zs]
    rw [len] at dec
    change verify R w enc = true
    simp only [verify,l,ite_true,enc,(sliced ..).1,(sliced ..).2,dec,read_bits w _ hd,
      Int.natCast_natAbs,abs_of_pos pos]
    simpa [zs,List.getElem?_ofFn] using ok
  · rintro ⟨s,l,ok⟩; unfold verify at ok; rw [ite_eq_left l] at ok
    exact check_sound _ _ _ ok

/-- **Integer coefficient after clearing one rational row.**
Multiply by the product of the positive denominators of the entire row including its bound.
The result is integral for every field, without any assumption of coprime input denominators.

Source: Arora and Barak, joint 8 January 2007 draft, §2.1, Example 2.2, p. 40,
<https://theory.cs.princeton.edu/complexity/book.pdf>.
The positive row multiplier and coefficient representation are supplied here. -/
@[no_expose] def coefficient {m n} (R : IntegralWitness.System m n)
    (i : Fin m) (j : Option (Fin n)) : ℤ :=
  clearAt (R i) j

/-- **All partial checker dot products stay within polynomial bit width.**
Suppose input numerator magnitudes and denominators are at most $2^B$, including on the
right-hand side. Let the proposed integer denominator and each numerator have magnitude at
most $2^w$. For any row and subset of columns, its partial dot product after clearing
denominators has magnitude at most $2^{n+B(n+2)+w}$; the scaled right-hand side has the same
bound.

Source: Arora and Barak, joint 8 January 2007 draft, §2.1, Example 2.2, p. 40,
<https://theory.cs.princeton.edu/complexity/book.pdf>.
The input certificate is from the source; the intermediate integer bounds for the row checker
are proved here. -/
theorem intermediate_bits {m n B} (R : IntegralWitness.System m n)
    (hb : IntegralWitness.Bounded R B) (w : ℕ)
    (z : Fin n → ℤ) (hz : ∀ j, |z j| ≤ (2 : ℤ) ^ w) (d : ℤ) (hd : |d| ≤ (2 : ℤ) ^ w)
    (i : Fin m) (S : Finset (Fin n)) :
    |∑ j ∈ S, coefficient R i (some j)*z j| ≤ (2 : ℤ)^(n+B*(n+2)+w) ∧
      |coefficient R i none*d| ≤ (2 : ℤ)^(n+B*(n+2)+w) := by
  unfold coefficient
  let E := B*(n+2)
  have card : S.card ≤ n := by simpa using Finset.card_le_univ S
  have ct : (S.card : ℤ) ≤ 2^n := by exact_mod_cast card.trans (Nat.lt_two_pow_self (n := n)).le
  have bound (j k) (hk : |k| ≤ (2 : ℤ) ^ w) : |clearAt (R i) j*k| ≤ (2 : ℤ)^E*2^w := by
    rw [abs_mul]; exact mul_le_mul (clear_bound R hb i j) hk (abs_nonneg _) (by positivity)
  constructor
  · calc _ ≤ ∑ j ∈ S, |coefficient R i (some j)*z j| := Finset.abs_sum_le_sum_abs ..
         _ ≤ ∑ _ ∈ S, (2 : ℤ)^E*2^w := Finset.sum_le_sum fun j _ => bound _ _ (hz j)
         _ = (S.card : ℤ)*(2^E*2^w) := by simp
         _ ≤ 2^n*(2^E*2^w) := by gcongr
         _ = _ := by simp only [E,pow_add]; ring
  · apply (bound _ _ hd).trans
    rw [←pow_add]; apply pow_le_pow_right₀ (by decide); dsimp [E]; omega

end Cslib.Complexity.LinearWitness
