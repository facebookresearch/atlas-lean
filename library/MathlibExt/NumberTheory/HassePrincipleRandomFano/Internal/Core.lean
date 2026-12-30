/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.NumberTheory.HassePrincipleRandomFano.Internal.Quadrics
public import MathlibExt.NumberTheory.HassePrincipleRandomFano.Internal.Count

@[expose] public section

namespace MathlibExt.NumberTheory.HassePrincipleRandomFanoWanted

namespace HassePrincipleRandomFano

open MvPolynomial Filter Real

namespace Core

variable (d n : ℕ)

/-- Integer value of the form with coefficient vector `a` at the integer point `x`. -/
noncomputable def ev (a : Vec d n) (x : Fin (n + 1) → ℤ) : ℤ :=
  ∑ m : Mon d n, a m * ∏ i, x i ^ (m.1 i)

/-- Euclidean length of an integer point. -/
noncomputable def pnorm (x : Fin (n + 1) → ℤ) : ℝ := √(∑ i, (x i : ℝ) ^ 2)

/-- Primitive integer points. -/
def IsPrim (x : Fin (n + 1) → ℤ) : Prop := ∀ k : ℤ, (∀ i, k ∣ x i) → IsUnit k

/-- Balanced points: `n` independent integer relations of length at most `K`. -/
def Bal (K : ℝ) (x : Fin (n + 1) → ℤ) : Prop :=
  ∃ ℓ : Fin n → Fin (n + 1) → ℤ, LinearIndependent ℝ (fun j i => (ℓ j i : ℝ)) ∧
    ∀ j, ∑ i, ℓ j i * x i = 0 ∧ pnorm n (ℓ j) ≤ K

private lemma pts_finite (B : ℝ) :
    {x : Fin (n + 1) → ℤ | IsPrim n x ∧ B / 2 < pnorm n x ∧ pnorm n x ≤ B}.Finite := by
  refine (Set.Finite.pi' (ι := Fin (n + 1)) (κ := fun _ => ℤ)
    (t := fun _ => Set.Icc (-⌈B⌉) ⌈B⌉) (fun _ => Set.finite_Icc _ _)).subset ?_
  rintro x ⟨-, -, hx⟩ i
  have le : (x i : ℝ) ^ 2 ≤ ∑ j, (x j : ℝ) ^ 2 :=
    Finset.single_le_sum (f := fun j => (x j : ℝ) ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
  have habs : |(x i : ℝ)| ≤ B := by
    calc |(x i : ℝ)| = √((x i : ℝ) ^ 2) := (Real.sqrt_sq_eq_abs _).symm
      _ ≤ √(∑ j, (x j : ℝ) ^ 2) := Real.sqrt_le_sqrt le
      _ ≤ B := hx
  have h1 : |(x i : ℝ)| ≤ (⌈B⌉ : ℝ) := habs.trans (Int.le_ceil B)
  rw [abs_le] at h1
  exact ⟨by exact_mod_cast h1.1, by exact_mod_cast h1.2⟩

open Classical in
/-- Primitive points in the annulus `B/2 < |x| ≤ B`. -/
noncomputable def pts (B : ℝ) : Finset (Fin (n + 1) → ℤ) :=
  (show {x : Fin (n + 1) → ℤ | IsPrim n x ∧ B / 2 < pnorm n x ∧ pnorm n x ≤ B}.Finite by
    exact pts_finite n B).toFinset

open Classical in
/-- Balanced primitive points in the annulus. -/
noncomputable def balPts (B K : ℝ) : Finset (Fin (n + 1) → ℤ) := (pts n B).filter (Bal n K)

/-- The window: multiples of `M` in `[-T, T]`. -/
noncomputable def win (M : ℕ) (T : ℝ) : Finset ℤ :=
  (Finset.Icc (-⌊T⌋) ⌊T⌋).filter fun t => (M : ℤ) ∣ t

open Classical in
/-- Exact zeros among `X`. -/
noncomputable def zeros (X : Finset (Fin (n + 1) → ℤ)) (a : Vec d n) : ℝ :=
  (X.filter fun x => ev d n a x = 0).card

open Classical in
/-- Number of points of `X` whose value lies in `win M T`, divided by the cardinality of that window
(zero for an empty window). -/
noncomputable def near (X : Finset (Fin (n + 1) → ℤ)) (M : ℕ) (T : ℝ) (a : Vec d n) : ℝ :=
  ((X.filter fun x => ev d n a x ∈ win M T).card : ℝ) / (win M T).card

/-- Coefficient vectors of length at most `A`. -/
noncomputable def forms (A : ℝ) : Finset (Vec d n) := (bounded_finite (d := d) (n := n) A).toFinset

/-- The product of `p ^ k` over primes `p ≤ w`. -/
noncomputable def modulus (w k : ℕ) : ℕ := ∏ p ∈ (Finset.range (w + 1)).filter Nat.Prime, p ^ k

/-- Point scale. -/
noncomputable def scale (A : ℝ) : ℝ := A ^ ((1 : ℝ) / (n + 1 - d) + 1 / (8 * n * (n + 1 - d)))

/-- Reference scale `scale d n A ^ (n + 1 - d) / A` for the counts. -/
noncomputable def size (A : ℝ) : ℝ := scale d n A ^ (n + 1 - d) / A

/-! ### Assembly -/

private lemma aeval_form_ev (a : Vec d n) (x : Fin (n + 1) → ℤ) :
    aeval (fun i => (x i : ℚ)) (form d n a) = (ev d n a x : ℚ) := by
  simp [form, ev, map_sum, aeval_monomial, Finsupp.prod_fintype]

private lemma soluble_of_ev {a : Vec d n} {x : Fin (n + 1) → ℤ} (hx : x ≠ 0) (h : ev d n a x = 0) :
    HasSolutionsIn (form d n a) ℚ := by
  refine solution_field.mpr ⟨fun i => (x i : ℚ), fun h' => hx ?_, by rw [aeval_form_ev, h]; simp⟩
  funext i; simpa using congrFun h' i

/-- A primitive point is nonzero. -/
lemma prim_ne {x : Fin (n + 1) → ℤ} (hx : IsPrim n x) : x ≠ 0 := by
  rintro rfl
  have := hx 0 (fun _ => dvd_refl _)
  simp at this

/-- A point lies in `pts n B` exactly when it is primitive and has length in `(B/2,B]`. -/
lemma mem_pts {B : ℝ} {x : Fin (n + 1) → ℤ} :
    x ∈ pts n B ↔ IsPrim n x ∧ B / 2 < pnorm n x ∧ pnorm n x ≤ B := by
  simp [pts]

/-- If a form has no nonzero rational zero, its zero count on a finite set of nonzero integer points
vanishes. -/
lemma zeros_eq_zero {a : Vec d n} {X : Finset (Fin (n + 1) → ℤ)} (hX : ∀ x ∈ X, x ≠ 0)
    (h : ¬ HasSolutionsIn (form d n a) ℚ) : zeros d n X a = 0 := by
  classical
  unfold zeros
  rw [Finset.filter_false_of_mem fun x hx he => h (soluble_of_ev d n (hX x hx) he)]
  simp

/-- For `g ≥ 0` on a finite set `F` and a decidable predicate `P` implying `g ≥ t` there, the count
satisfying `P` times `t` is at most the sum of `g` over `F`. -/
lemma card_filter_mul_le {α : Type*} (F : Finset α) (g : α → ℝ) (hg : ∀ a ∈ F, 0 ≤ g a)
    (t : ℝ) (P : α → Prop) [DecidablePred P] (hP : ∀ a ∈ F, P a → t ≤ g a) :
    ((F.filter P).card : ℝ) * t ≤ ∑ a ∈ F, g a := by
  calc ((F.filter P).card : ℝ) * t = ∑ a ∈ F.filter P, t := by simp
    _ ≤ ∑ a ∈ F.filter P, g a := Finset.sum_le_sum fun a ha =>
        hP a (Finset.mem_filter.mp ha).1 (Finset.mem_filter.mp ha).2
    _ ≤ ∑ a ∈ F, g a := Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        fun a ha _ => hg a ha

/-- The reference count scale `size d n A` is positive for `A > 0`. -/
lemma size_pos {A : ℝ} (hA : 0 < A) : 0 < size d n A := by
  unfold size scale; positivity


end Core

end HassePrincipleRandomFano

end MathlibExt.NumberTheory.HassePrincipleRandomFanoWanted
