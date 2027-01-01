/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.NumberTheory.VanDerWaerdenConjecture.Internal.Hunter

/-!
# Van der Waerden's conjecture: elimination

For `n ≥ 3`, `W n q` vanishes over a field if `deg q ≤ n` and `q` shares a factor of degree at
least two with its derivative. We count box polynomials with prescribed eligible prime divisors of
`W n p` and bound `wide` and `veryWide`.
-/

@[expose] public section

namespace MathlibExt.NumberTheory.VanDerWaerdenConjecture.Internal

open Function Polynomial Filter
open MathlibExt.NumberTheory.VanDerWaerdenConjectureWanted.vanDerWaerdenConjecture (E)

noncomputable section

attribute [local instance] algClosureK algClosedK normalK galoisK splitK

open scoped Pointwise ComplexConjugate
open MulAction

variable {a b n H : ℕ} {g : Fin a → K[X]} {p : ℤ[X]}
variable {t : ℕ}
variable {p' : ℤ[X]} {g' : Fin a → K[X]}

open NumberField
open scoped NumberField

attribute [local instance] nf galL

attribute [local instance] field_nf
section Elimination

variable {A R₀ : Type} [CommRing A] [CommRing R₀]

/-- The polynomial `p` minus its constant coefficient. -/
def shift0 (p : A[X]) := p - C (p.coeff 0)

/-- The polynomial `n (p - p(0)) - X p'`. -/
def aux (n : ℕ) (p : A[X]) := C (n : A) * shift0 p - X * derivative p

/-- The `i`-th row polynomial of the test matrix: `(aux n p) ^ i` for `i < n - 1`, and `p' X ^ (i -
(n - 1))` otherwise. -/
def row (n : ℕ) (p : A[X]) (i : ℕ) :=
  if i < n - 1 then (aux n p) ^ i else derivative p * X ^ (i - (n - 1))

/-- The size `n n + 1` of the test matrix. -/
def dim (n : ℕ) := n * n + 1

/-- The square matrix of size `dim n` whose `(i, j)` entry is the coefficient of `X ^ j` in `row n p
i`. -/
def test (n : ℕ) (p : A[X]) : Matrix (Fin (dim n)) (Fin (dim n)) A :=
  Matrix.of fun i j ↦ (row n p i.val).coeff j.val

/-- The determinant of `test n p`. -/
def W (n : ℕ) (p : A[X]) := (test n p).det

/-- Applying a ring homomorphism `φ` to `W n p` gives `W n` of the polynomial `p` mapped by `φ`. -/
lemma W_map (n : ℕ) (φ : A →+* R₀) (p : A[X]) : φ (W n p) = W n (p.map φ) := by
  rw [W, RingHom.map_det, W]
  congr 1
  ext i j
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply, test, Matrix.of_apply, ← coeff_map]
  unfold row aux shift0
  split <;> simp [derivative_map, coeff_map]

private lemma W_shift (n : ℕ) (p : A[X]) (c : A) : W n (p + C c) = W n p := by
  have h : shift0 (p + C c) = shift0 p := by simp [shift0, coeff_C]
  simp [W, test, row, aux, h]

private lemma row_degree {q : A[X]} (hq : q.natDegree ≤ n) (i : Fin (dim n)) :
    (row n q i.val).natDegree < dim n := by
  have hder : (derivative q).natDegree ≤ n - 1 :=
    (natDegree_derivative_le q).trans (Nat.sub_le_sub_right hq 1)
  rw [row]
  split
  · have ht : (shift0 q).natDegree ≤ n := by
      unfold shift0
      exact (natDegree_sub_le _ _).trans (max_le hq (by simp))
    have ha : (aux n q).natDegree ≤ n := by
      unfold aux
      refine (natDegree_sub_le _ _).trans (max_le ((natDegree_C_mul_le _ _).trans ht) ?_)
      have hl := (natDegree_mul_le (p := (X : A[X])) (q := derivative q)).trans
        (Nat.add_le_add natDegree_X_le hder)
      omega
    exact lt_of_le_of_lt (natDegree_pow_le.trans (Nat.mul_le_mul (by omega : i.val ≤ n) ha))
      (Nat.lt_succ_self _)
  · refine lt_of_le_of_lt natDegree_mul_le ?_
    have hl := natDegree_X_pow_le (R := A) (n := i.val - (n - 1))
    omega

private lemma row_mod {q d : A[X]} (h : d ∣ q) (h' : d ∣ derivative q) (i : ℕ) :
    ∃ a : A, d ∣ row n q i - C a := by
  rw [row]
  split
  · have hd : d ∣ aux n q - C (-(n : A) * q.coeff 0) := by
      rw [aux, shift0, map_mul, map_neg, show C (n : A) * (q - C (q.coeff 0)) - X * derivative q -
         -C (n : A) * C (q.coeff 0) = C (n : A) * q - X * derivative q by ring]
      exact dvd_sub (dvd_mul_of_dvd_right h _) (dvd_mul_of_dvd_right h' _)
    refine ⟨(-(n : A) * q.coeff 0) ^ i, ?_⟩
    rw [map_pow]
    exact hd.trans (sub_dvd_pow_sub_pow _ _ _)
  · exact ⟨0, by rw [map_zero, sub_zero]; exact dvd_mul_of_dvd_left h' _⟩

/-- Over a field, if `n ≥ 3`, `deg q ≤ n` and a polynomial `d` of degree at least two divides both
`q` and its derivative, then `W n q = 0`. -/
lemma det_obstruction {F : Type} [Field F] {q d : F[X]} (hn : 3 ≤ n) (hq : q.natDegree ≤ n)
    (h : d ∣ q) (h' : d ∣ derivative q) (hd : 2 ≤ d.natDegree) : W n q = 0 := by
  classical
  by_contra he
  let M := test n q
  let u : Fin (dim n) := ⟨1, by unfold dim; nlinarith⟩
  let b (i : Fin (dim n)) := M⁻¹ u i
  have hM : M⁻¹ * M = 1 := M.nonsing_inv_mul (isUnit_iff_ne_zero.mpr he)
  have hX : (∑ i : Fin (dim n), C (b i) * row n q i.val) = X := by
    ext j
    rw [finsetSum_coeff]
    simp_rw [coeff_C_mul]
    by_cases hj : j < dim n
    · let v : Fin (dim n) := ⟨j, hj⟩
      have hv := congrArg (fun T : Matrix (Fin (dim n)) (Fin (dim n)) F ↦ T u v) hM
      change (M⁻¹ * M) u v = (1 : Matrix (Fin (dim n)) (Fin (dim n)) F) u v at hv
      rw [Matrix.mul_apply, Matrix.one_apply] at hv
      simp only [Fin.ext_iff] at hv
      rw [coeff_X]
      exact hv
    · rw [coeff_X, ite_eq_right (by have hu := u.isLt; change 1 < dim n at hu; omega)]
      exact Finset.sum_eq_zero fun i _ ↦ by rw [coeff_eq_zero_of_natDegree_lt
        ((row_degree hq i).trans_le (not_lt.mp hj)), mul_zero]
  choose a ha using fun i : Fin (dim n) ↦ row_mod (n := n) h h' i.val
  have hv : d ∣ (X : F[X]) - C (∑ i, b i * a i) := by
    rw [← hX, map_sum, ← Finset.sum_sub_distrib]
    apply Finset.dvd_sum
    intro i _
    rw [map_mul, ← mul_sub]
    exact dvd_mul_of_dvd_right (ha i) _
  have hl := natDegree_le_of_dvd hv (monic_X_sub_C _).ne_zero
  rw [natDegree_X_sub_C] at hl
  omega

private theorem W_dvd {ℓ : ℕ} [hℓ : Fact ℓ.Prime] (hn : 3 ≤ n) (hp : p ∈ box n H)
    (hs : strong p n ℓ) : (ℓ : ℤ) ∣ W n p := by
  rw [← CharP.intCast_eq_zero_iff (ZMod ℓ), ← eq_intCast (algebraMap ℤ (ZMod ℓ)), W_map]
  exact det_obstruction hn ((hp.1.natDegree_map _).trans
    (natDegree_eq_of_degree_eq_some hp.2.1)).le (EuclideanDomain.gcd_dvd_left _ _)
    (EuclideanDomain.gcd_dvd_right _ _) (gcd_degree hp hs)

private lemma aux_sample (hn : 3 ≤ n) :
    aux n (X ^ n + X : ℤ[X]) = C ((n : ℤ) - 1) * X := by
  have h0 : (X ^ n + X : ℤ[X]).coeff 0 = 0 := by
    rw [coeff_add, coeff_X_pow, coeff_X, ite_eq_right (by omega), ite_eq_right (by decide),
      add_zero]
  rw [aux, shift0, h0, map_zero, sub_zero, derivative_add, derivative_X_pow,
    derivative_X, map_sub, map_one]
  have hpow : (X : ℤ[X]) ^ n = X * X ^ (n - 1) := by
    rw [← pow_succ', Nat.sub_add_cancel (by omega)]
  rw [hpow]; ring

private lemma row_sample (hn : 3 ≤ n) (i : ℕ) :
    row n (X ^ n + X : ℤ[X]) i = if i < n - 1 then C (((n : ℤ) - 1) ^ i) * X ^ i
      else C (n : ℤ) * X ^ i + X ^ (i - (n - 1)) := by
  rw [row, aux_sample hn, mul_pow, map_pow, derivative_add, derivative_X_pow, derivative_X]
  split
  · rfl
  · rw [add_mul, one_mul, mul_assoc, ← pow_add, Nat.add_sub_of_le (by omega : n - 1 ≤ i)]

/-- For `n ≥ 3`, `W n (X ^ n + X : ℤ[X])` is nonzero. -/
lemma W_sample (hn : 3 ≤ n) : W n (X ^ n + X : ℤ[X]) ≠ 0 := by
  have hl : (test n (X ^ n + X : ℤ[X])).IsLowerTriangular := by
    intro i j hij
    change i.val < j.val at hij
    rw [test, Matrix.of_apply, row_sample hn]
    split
    · rw [coeff_C_mul, coeff_X_pow, ite_eq_right (by omega), mul_zero]
    · rw [coeff_add, coeff_C_mul, coeff_X_pow, coeff_X_pow, ite_eq_right (by omega),
        ite_eq_right (by omega), mul_zero, add_zero]
  rw [W, Matrix.det_of_isLowerTriangular _ hl, Finset.prod_ne_zero_iff]
  intro i _
  rw [test, Matrix.of_apply, row_sample hn]
  split
  · rw [coeff_C_mul, coeff_X_pow, ite_eq_left rfl, mul_one]
    exact pow_ne_zero _ (by omega)
  · rw [coeff_add, coeff_C_mul, coeff_X_pow, coeff_X_pow, ite_eq_left rfl, ite_eq_right (by omega),
      mul_one, add_zero]
    omega

private lemma deg_mul {f g : A[X][X]} {a b : ℕ}
    (hf : ∀ i, (f.coeff i).natDegree ≤ a) (hg : ∀ i, (g.coeff i).natDegree ≤ b) :
    ∀ i, ((f * g).coeff i).natDegree ≤ a + b := by
  intro i
  rw [coeff_mul]
  exact natDegree_sum_le_of_forall_le _ _ fun j _ ↦
    natDegree_mul_le.trans (Nat.add_le_add (hf _) (hg _))

private lemma deg_pow {f : A[X][X]} (hf : ∀ i, (f.coeff i).natDegree ≤ 1) (k : ℕ) :
    ∀ i, ((f ^ k).coeff i).natDegree ≤ k := by
  induction k with
  | zero => intro i; rw [pow_zero, coeff_one]; split <;> simp
  | succ k ih => rw [pow_succ]; exact deg_mul ih hf

private lemma deg_test {f : A[X][X]} (hf : ∀ i, (f.coeff i).natDegree ≤ 1) (hn : 3 ≤ n)
    (i j : Fin (dim n)) : ((test n f) i j).natDegree ≤ n := by
  have hder : ∀ t, ((derivative f).coeff t).natDegree ≤ 1 := by
    intro t
    rw [coeff_derivative, ← Nat.cast_succ]
    exact natDegree_mul_le.trans (by simpa using hf (t + 1))
  have hs : ∀ t, ((shift0 f).coeff t).natDegree ≤ 1 := by
    intro t
    rw [shift0, coeff_sub, coeff_C]
    refine (natDegree_sub_le _ _).trans (max_le (hf t) ?_)
    split <;> simp [hf]
  have ha : ∀ t, ((aux n f).coeff t).natDegree ≤ 1 := by
    intro t
    rw [aux, coeff_sub, coeff_C_mul]
    refine (natDegree_sub_le _ _).trans (max_le (natDegree_mul_le.trans (by simpa using hs t)) ?_)
    cases t with
    | zero => simp
    | succ k => rw [coeff_X_mul]; exact hder k
  rw [test, Matrix.of_apply, row]
  split
  · exact (deg_pow ha _ _).trans (by omega)
  · rw [coeff_mul_X_pow']
    split
    · exact (hder _).trans (by omega)
    · simp

private lemma deg_W {f : A[X][X]} (hf : ∀ i, (f.coeff i).natDegree ≤ 1) (hn : 3 ≤ n) :
    (W n f).natDegree ≤ dim n * n := by
  rw [W, Matrix.det_apply']
  apply natDegree_sum_le_of_forall_le
  intro σ _
  refine natDegree_mul_le.trans ?_
  rw [natDegree_intCast, zero_add]
  refine (natDegree_prod_le _ _).trans ?_
  exact (Finset.sum_le_sum (fun i _ ↦ deg_test hf hn (σ i) i)).trans_eq (by simp)

private def line (q : A[X]) (i : ℕ) : A[X][X] := q.map C + C X * X ^ i

private lemma line_eval (q : A[X]) (i : ℕ) (x : A) :
    (line q i).map (evalRingHom x) = q + C x * X ^ i := by
  rw [line, Polynomial.map_add, Polynomial.map_map,
    show (evalRingHom x).comp (C : A →+* A[X]) = RingHom.id A by ext; simp]
  simp

private lemma line_deg (q : A[X]) (i : ℕ) (hn : 3 ≤ n) :
    (W n (line q i)).natDegree ≤ dim n * n := by
  refine deg_W (fun k ↦ ?_) hn
  rw [line, coeff_add, coeff_map, coeff_C_mul, coeff_X_pow]
  refine (natDegree_add_le _ _).trans (max_le (by simp) ?_)
  split <;> simp [natDegree_X_le]

private lemma line_bound (q : A[X]) (i : ℕ) (hn : 3 ≤ n) [IsDomain A]
    (hg : ∃ a : A, W n (q + C a * X ^ i) ≠ 0) :
    {x : A | W n (q + C x * X ^ i) = 0}.Finite ∧
    {x : A | W n (q + C x * X ^ i) = 0}.ncard ≤ dim n * n := by
  classical
  have hev (x : A) : (W n (line q i)).eval x = W n (q + C x * X ^ i) := by
    rw [← line_eval, ← W_map]; rfl
  obtain ⟨a, ha⟩ := hg
  have hne : W n (line q i) ≠ 0 := by
    intro he; apply ha; rw [← hev, he, eval_zero]
  have he : {x : A | W n (q + C x * X ^ i) = 0} = (W n (line q i)).roots.toFinset := by
    ext x; simp [mem_roots hne, IsRoot.def, hev]
  rw [he, Set.ncard_coe_finset]
  exact ⟨Finset.finite_toSet _, (Multiset.toFinset_card_le _).trans
    ((card_roots' _).trans (line_deg q i hn))⟩

/-- The monic polynomial `X ^ n + ∑ i, v i X ^ i` with coefficients `v` below degree `n`. -/
def model (v : Fin n → A) : A[X] := X ^ n + ∑ i, C (v i) * X ^ i.val

private lemma model_coeff (v : Fin n → A) (i : ℕ) :
    (model v).coeff i = (if i = n then 1 else 0) + (if hi : i < n then v ⟨i, hi⟩ else 0) := by
  rw [model, coeff_add, coeff_X_pow, finsetSum_coeff]
  simp only [coeff_C_mul, coeff_X_pow]
  by_cases hi : i < n
  · rw [dite_eq_left hi, Finset.sum_eq_single (⟨i, hi⟩ : Fin n)]
    · simp
    · intro j _ hne
      rw [ite_eq_right (show i ≠ j.val by intro h; exact hne (Fin.ext h.symm)), mul_zero]
    · simp
  · rw [dite_eq_right hi]
    have h : ∀ j : Fin n, i ≠ j.val := by intro j; omega
    simp [h]

/-- A monic polynomial `q` of degree `n` is the `model` of its coefficients below degree `n`. -/
lemma model_eq {q : A[X]} (hm : q.Monic) (hd : q.natDegree = n) :
    model (fun i : Fin n ↦ q.coeff i.val) = q := by
  rw [model, Fin.sum_univ_eq_sum_range (fun i ↦ C (q.coeff i) * X ^ i) n, ← hd]
  exact hm.as_sum.symm

/-- Setting the coefficient `v i` of a `model` to `x` gives the model with that coefficient `0`,
plus `x X ^ i`. -/
lemma model_update (v : Fin n → A) (i : Fin n) (x : A) :
    model (update v i x) = model (update v i 0) + C x * X ^ i.val := by
  ext j
  rw [coeff_add, model_coeff, model_coeff, coeff_C_mul, coeff_X_pow]
  by_cases h : j = i.val
  · subst j; simp [i.isLt]
  · by_cases hj : j < n
    · have hne : (⟨j, hj⟩ : Fin n) ≠ i := fun he ↦ h (congrArg Fin.val he)
      simp [hj, h, hne]
    · simp [hj, h]

private lemma model_hit (hn : 3 ≤ n) : ∃ y : Fin n → ℤ, W n (model y) ≠ 0 := by
  let i : Fin n := ⟨1, by omega⟩
  have he : model (update (fun _ : Fin n ↦ (0 : ℤ)) i 1) = X ^ n + X := by
    rw [model_update, update_eq_self_iff.mpr rfl]
    simp [i, model]
  exact ⟨_, he.symm ▸ W_sample hn⟩

/-- The vector taking the entries of `y` at the indices below `j` and the entries of `x` elsewhere.
-/
def mixedVector (x y : Fin n → A) (j : ℕ) (i : Fin n) := if i.val < j then y i else x i

/-- If `W n (model x) = 0` and `W n (model y) ≠ 0`, some index `i` has `W n` zero on `model
(mixedVector x y i)` and nonzero on `model (mixedVector x y (i + 1))`. -/
lemma exists_pivot {x y : Fin n → A} (hx : W n (model x) = 0) (hy : W n (model y) ≠ 0) :
    ∃ i : Fin n, W n (model (mixedVector x y i.val)) = 0 ∧
      W n (model (mixedVector x y (i.val + 1))) ≠ 0 := by
  by_contra! h
  have hzero (k : ℕ) (hk : k ≤ n) : W n (model (mixedVector x y k)) = 0 := by
    induction k with
    | zero => rwa [show mixedVector x y 0 = x by funext i; simp [mixedVector]]
    | succ k ih => exact h ⟨k, hk⟩ (ih (by omega))
  have he : mixedVector x y n = y := by ext i; simp [mixedVector]
  exact hy (he ▸ hzero n le_rfl)

open scoped Classical in
private def sparse (B : Finset A) (i : Fin n) :=
  Fintype.piFinset (fun j ↦ if j = i then {0} else B)

private lemma sparse_card (B : Finset A) (i : Fin n) : (sparse B i).card = B.card ^ (n - 1) := by
  classical
  rw [sparse, Fintype.card_piFinset, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
  simp only [ite_eq_left, Finset.card_singleton, one_mul]
  calc
    _ = ∏ _ ∈ Finset.univ.erase i, B.card := by
      refine Finset.prod_congr rfl fun j hj ↦ ?_
      rw [ite_eq_right (Finset.mem_erase.mp hj).1]
    _ = _ := by rw [Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ i),
        Finset.card_univ, Fintype.card_fin]

/-- The vectors `update v i a` for which `W n` vanishes on the model of their mixture with `y` at
`i` but not at `i + 1`. -/
def pivotSet (y : Fin n → A) (i : Fin n) (v : Fin n → A) : Set (Fin n → A) :=
  (fun a ↦ update v i a) '' {a : A |
    W n (model (mixedVector (update v i a) y i.val)) = 0 ∧
    W n (model (mixedVector (update v i a) y (i.val + 1))) ≠ 0}

/-- Over a domain and for `n ≥ 3`, `pivotSet y i v` is finite with at most `dim n * n` elements. -/
lemma pivot_bound [IsDomain A] (hn : 3 ≤ n) (y : Fin n → A) (i : Fin n) (v : Fin n → A) :
    (pivotSet y i v).Finite ∧ (pivotSet y i v).ncard ≤ dim n * n := by
  let q := model (update (mixedVector v y i.val) i 0)
  have hx (a : A) : model (mixedVector (update v i a) y i.val) = q + C a * X ^ i.val := by
    rw [show mixedVector (update v i a) y i.val = update (mixedVector v y i.val) i a by
      funext j; by_cases hj : j = i <;> simp [mixedVector, hj], model_update]
  have hy (a : A) : model (mixedVector (update v i a) y (i.val + 1)) = q + C (y i) * X ^ i.val := by
    rw [show mixedVector (update v i a) y (i.val + 1) = update (mixedVector v y i.val) i (y i) by
      funext j
      by_cases hj : j = i
      · subst j; simp [mixedVector]
      · have he : j.val < i.val + 1 ↔ j.val < i.val := by omega
        simp [mixedVector, hj, he], model_update]
  unfold pivotSet
  simp_rw [hx, hy]
  by_cases h : W n (q + C (y i) * X ^ i.val) = 0
  · simp [h]
  · simp only [ne_eq, h, not_false_eq_true, and_true]
    obtain ⟨hf, hc⟩ := line_bound q i.val hn ⟨y i, h⟩
    exact ⟨hf.image _, (Set.ncard_image_le hf).trans hc⟩

private lemma grid_bound [IsDomain A] (hn : 3 ≤ n) (B : Finset A) {y : Fin n → A}
    (hy : W n (model y) ≠ 0) :
    {x : Fin n → A | (∀ i, x i ∈ B) ∧ W n (model x) = 0}.ncard ≤
      n * (B.card ^ (n - 1) * (dim n * n)) := by
  classical
  let U := fun i : Fin n ↦ ⋃ v ∈ sparse B i, pivotSet y i v
  have hf (i : Fin n) : (U i).Finite :=
    (sparse B i).finite_toSet.biUnion fun v _ ↦ (pivot_bound hn y i v).1
  have hsub : {x : Fin n → A | (∀ i, x i ∈ B) ∧ W n (model x) = 0} ⊆
      ⋃ i ∈ Finset.univ, U i := by
    rintro x ⟨hx, h⟩
    obtain ⟨i, hi⟩ := exists_pivot h hy
    refine Set.mem_iUnion₂.mpr ⟨i, Finset.mem_univ _, Set.mem_iUnion₂.mpr
      ⟨update x i 0, ?_, x i, ?_, ?_⟩⟩
    · apply Fintype.mem_piFinset.mpr
      intro j
      by_cases he : j = i <;> simp [he, hx]
    · simpa only [Set.mem_ofPred_eq, update_idem, update_eq_self] using hi
    · simp
  have hfin := (Finset.univ : Finset (Fin n)).finite_toSet.biUnion (fun i _ ↦ hf i)
  refine (Set.ncard_le_ncard hsub hfin).trans ((Finset.univ.set_ncard_biUnion_le U).trans ?_)
  calc
    _ ≤ ∑ _i : Fin n, B.card ^ (n - 1) * (dim n * n) := by
      apply Finset.sum_le_sum
      intro i _
      refine ((sparse B i).set_ncard_biUnion_le (pivotSet y i)).trans ?_
      refine (Finset.sum_le_sum (fun v _ ↦ (pivot_bound hn y i v).2)).trans_eq ?_
      rw [Finset.sum_const, smul_eq_mul, sparse_card]
    _ = _ := by simp

/-- The polynomials `p` of `box n H` with `W n p = 0`. -/
def nullSet (n H : ℕ) : Set ℤ[X] := {p ∈ box n H | W n p = 0}

private lemma null_card (hn : 3 ≤ n) (H : ℕ) :
    (nullSet n H).ncard ≤ n * ((2 * H + 1) ^ (n - 1) * (dim n * n)) := by
  classical
  let B := Finset.Icc (-(H : ℤ)) (H : ℤ)
  let U := {x : Fin n → ℤ | (∀ i, x i ∈ B) ∧ W n (model x) = 0}
  have hf : U.Finite := (Fintype.piFinset (fun _ : Fin n ↦ B)).finite_toSet.subset
    (fun _ h ↦ Fintype.mem_piFinset.mpr h.1)
  obtain ⟨y, hy⟩ := model_hit hn
  have hc : U.ncard ≤ n * ((2 * H + 1) ^ (n - 1) * (dim n * n)) := by
    simpa only [show B.card = 2 * H + 1 by rw [show B = _ from rfl, Int.card_Icc]; omega]
      using grid_bound hn B hy
  have hs : nullSet n H ⊆ model '' U := by
    rintro q ⟨hq, hw⟩
    have hm := model_eq hq.1 (natDegree_eq_of_degree_eq_some hq.2.1)
    exact ⟨_, ⟨fun i ↦ Finset.mem_Icc.mpr (abs_le.mp (hq.2.2 i i.isLt)), by rwa [hm]⟩, hm⟩
  exact (Set.ncard_le_ncard hs (hf.image _)).trans ((Set.ncard_image_le hf).trans hc)

private lemma null_isBigO (hn : 3 ≤ n) : (fun H ↦ ((nullSet n H).ncard : ℝ)) =O[atTop]
    (fun H ↦ (H ^ (n - 1) : ℝ)) := by
  refine Asymptotics.isBigO_iff.mpr ⟨((n * (3 ^ (n - 1) * (dim n * n)) : ℕ) : ℝ), ?_⟩
  filter_upwards [eventually_ge_atTop 1] with H hH
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (by positivity)]
  suffices (nullSet n H).ncard ≤
      n * (3 ^ (n - 1) * (dim n * n)) * H ^ (n - 1) by exact_mod_cast this
  calc
    _ ≤ _ := null_card hn H
    _ ≤ n * ((3 * H) ^ (n - 1) * (dim n * n)) := by gcongr; omega
    _ = _ := by rw [mul_pow]; ring

private lemma W_quotient {ℓ : ℕ} [hl : Fact ℓ.Prime] (hn : 3 ≤ n) (hp : p ∈ box n H)
    (hs : strong p n ℓ) : (ℓ : ℤ) ∣ W n (shift0 p) := by
  rw [shift0, sub_eq_add_neg, ← map_neg, W_shift]
  exact W_dvd hn hp hs

private lemma box_coeff (hH : 1 ≤ H) (hp : p ∈ box n H) (i : ℕ) : |p.coeff i| ≤ (H : ℤ) := by
  have hd := natDegree_eq_of_degree_eq_some hp.2.1
  rcases lt_trichotomy i n with h|rfl|h
  · exact hp.2.2 i h
  · rw [← hd, hp.1.coeff_natDegree, abs_one]; exact_mod_cast hH
  · rw [coeff_eq_zero_of_natDegree_lt (hd.trans_lt h), abs_zero]; positivity

private lemma pow_coeff {q : ℤ[X]} {m : ℕ} (hm : m ≤ H)
    (hq : ∀ i < m, |q.coeff i| ≤ (H : ℤ) ^ 3) (k i : ℕ) (hi : i < m) :
    |(q ^ k).coeff i| ≤ ((H : ℤ) ^ 4) ^ k := by
  induction k generalizing i with
  | zero => rw [pow_zero, pow_zero, coeff_one]; split <;> simp
  | succ k ih =>
    rw [pow_succ, coeff_mul]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc
      _ ≤ ∑ _ ∈ Finset.antidiagonal i, ((H : ℤ) ^ 4) ^ k * (H : ℤ) ^ 3 := by
        refine Finset.sum_le_sum fun j hj ↦ ?_
        have h := Finset.mem_antidiagonal.mp hj
        rw [abs_mul]
        exact mul_le_mul (ih j.1 (by omega)) (hq j.2 (by omega)) (abs_nonneg _) (by positivity)
      _ ≤ H * (((H : ℤ) ^ 4) ^ k * (H : ℤ) ^ 3) := by
        rw [Finset.sum_const, nsmul_eq_mul, Finset.Nat.card_antidiagonal]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast (show i + 1 ≤ H by omega))
          (by positivity)
      _ = _ := by ring

private lemma test_coeff (hn : 3 ≤ n) (hH : dim n ≤ H) (hp : p ∈ box n H) (i j : Fin (dim n)) :
    |test n p i j| ≤ ((H : ℤ) ^ 4) ^ n := by
  have hnm : n ≤ dim n := by unfold dim; nlinarith
  have h2 : (2 : ℤ) ≤ H := by omega
  have hder (k : ℕ) (hk : k < dim n) : |(derivative p).coeff k| ≤ (H : ℤ) ^ 2 := by
    rw [coeff_derivative, abs_mul, abs_of_nonneg (show (0 : ℤ) ≤ ↑k + 1 by omega), sq]
    exact mul_le_mul (box_coeff (by omega) hp _) (by omega) (by omega) (by positivity)
  have haux (k : ℕ) (hk : k < dim n) : |(aux n p).coeff k| ≤ (H : ℤ) ^ 3 := by
    have hs : |(shift0 p).coeff k| ≤ (H : ℤ) := by
      rw [shift0, coeff_sub, coeff_C]
      split
      · subst k; simp
      · rw [sub_zero]; exact box_coeff (by omega) hp k
    have h₁ : |(X * derivative p).coeff k| ≤ (H : ℤ) ^ 2 := by
      cases k with
      | zero => simp
      | succ k => rw [coeff_X_mul]; exact hder k (by omega)
    rw [aux, coeff_sub, coeff_C_mul]
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℤ) ≤ n)]
    have hx : (n : ℤ) * |(shift0 p).coeff k| ≤ (H : ℤ) ^ 2 := by
      rw [sq]; exact mul_le_mul (by omega) hs (abs_nonneg _) (by positivity)
    nlinarith [mul_le_mul_of_nonneg_right h2 (sq_nonneg (H : ℤ))]
  rw [test, Matrix.of_apply, row]
  split
  · exact (pow_coeff hH haux _ _ j.isLt).trans (pow_le_pow_right₀
      (one_le_pow₀ (by omega)) (by omega))
  · rw [coeff_mul_X_pow']
    split
    · refine (hder _ (by omega)).trans ?_
      rw [← pow_mul]
      exact pow_le_pow_right₀ (by omega) (by omega)
    · rw [abs_zero]; positivity

/-- The exponent `1 + 4 n dim n` of the height bound for `W`. -/
def expo (n : ℕ) := 1 + 4 * n * dim n

/-- If `n ≥ 3`, `dim n ≤ H` and `(dim n)! ≤ H`, then every `p ∈ box n H` has `|W n p| ≤ H ^ expo n`.
-/
lemma W_height (hn : 3 ≤ n) (hH : dim n ≤ H) (hf : (dim n).factorial ≤ H)
    (hp : p ∈ box n H) : (W n p).natAbs ≤ H ^ expo n := by
  have h : |W n p| ≤ (H : ℤ) ^ expo n := by
    rw [W, Matrix.det_apply']
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc
      _ ≤ ∑ _σ : Equiv.Perm (Fin (dim n)), (((H : ℤ) ^ 4) ^ n) ^ (dim n) := by
        apply Finset.sum_le_sum
        intro σ _
        rw [abs_mul, Int.cast_id, ← Int.natCast_natAbs, Int.units_natAbs, Nat.cast_one]
        rw [one_mul, Finset.abs_prod]
        simpa using Finset.prod_le_prod₀
          (s := Finset.univ) (fun i _ ↦ abs_nonneg (test n p (σ i) i))
          (fun i _ ↦ test_coeff hn hH hp (σ i) i)
      _ ≤ H * (((H : ℤ) ^ 4) ^ n) ^ (dim n) := by
        rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hf) (by positivity)
      _ = _ := by rw [expo, pow_add, pow_one, pow_mul, pow_mul]
  rw [← Int.natCast_natAbs] at h
  exact_mod_cast h

/-- The primes `ℓ > n` dividing `W n q` with `H ≤ ℓ ^ k`, or the empty set if `W n q = 0`. -/
def bigDiv (n H k : ℕ) (q : ℤ[X]) :=
  (W n q).natAbs.primeFactors.filter fun ℓ ↦ n < ℓ ∧ H ≤ ℓ ^ k

private lemma bigDiv_card (hn : 3 ≤ n) (hH : dim n ≤ H) (hf : (dim n).factorial ≤ H)
    (hp : p ∈ box n H) (hw : W n p ≠ 0) (k : ℕ) :
    (bigDiv n H k p).card ≤ expo n * k := by
  let S := bigDiv n H k p
  have hne := Int.natAbs_ne_zero.mpr hw
  have hsub : S ⊆ (W n p).natAbs.primeFactors := Finset.filter_subset _ _
  have hd : modulus S ∣ (W n p).natAbs :=
    (Finset.prod_dvd_prod_of_subset _ _ id hsub).trans (Nat.prod_primeFactors_dvd _)
  have hle := (Nat.le_of_dvd (Nat.pos_of_ne_zero hne) hd).trans (W_height hn hH hf hp)
  have hs : H ^ S.card ≤ H ^ (expo n * k) := by
    calc
      _ = ∏ _ℓ ∈ S, H := (Finset.prod_const _).symm
      _ ≤ ∏ ℓ ∈ S, ℓ ^ k := Finset.prod_le_prod fun _ h ↦ (Finset.mem_filter.mp h).2.2
      _ ≤ _ := by rw [Finset.prod_pow, pow_mul]; exact Nat.pow_le_pow_left hle _
  exact (Nat.pow_le_pow_iff_right (by unfold dim at hH; nlinarith : 1 < H)).mp hs

/-- `bigDiv n H k` takes the same value at `shift0 q` as at `q`. -/
lemma bigDiv_shift (n H k : ℕ) (q : ℤ[X]) : bigDiv n H k (shift0 q) = bigDiv n H k q := by
  rw [shift0, sub_eq_add_neg, ← map_neg, bigDiv, W_shift, bigDiv]

/-- The residues `x` modulo `ℓ` for which some polynomial of degree at least two divides both `p +
x` and the derivative of `p` modulo `ℓ`. -/
def critical (p : ℤ[X]) (ℓ : ℕ) :=
  {x : ZMod ℓ | ∃ d : (ZMod ℓ)[X], d ∣ reduce p ℓ + C x ∧ d ∣ derivative (reduce p ℓ) ∧
      2 ≤ d.natDegree}

/-- If `n ≥ 3`, `ℓ > n` is prime and `p ∈ box n H`, then at most `n` residues are in `critical p ℓ`.
-/
lemma critical_values {ℓ : ℕ} [hℓ : Fact ℓ.Prime] (hn : 3 ≤ n) (hl : n < ℓ)
    (hp : p ∈ box n H) : (critical p ℓ).ncard ≤ n := by
  classical
  let f := reduce p ℓ
  let F := AlgebraicClosure (ZMod ℓ)
  let φ := algebraMap (ZMod ℓ) F
  have hd : f.natDegree = n := (hp.1.natDegree_map _).trans (natDegree_eq_of_degree_eq_some hp.2.1)
  have hder : derivative f ≠ 0 := by
    intro h
    have he := congrArg (fun g : (ZMod ℓ)[X] ↦ g.coeff (n - 1)) h
    have hm : f.Monic := hp.1.map _
    have hc := hm.coeff_natDegree
    rw [hd] at hc
    change (derivative f).coeff (n - 1) = _ at he
    rw [coeff_derivative, ← Nat.cast_succ, Nat.sub_add_cancel (by omega), hc,
      one_mul, coeff_zero] at he
    rw [show (n - 1).succ = n by omega] at he
    exact (Nat.not_dvd_of_pos_of_lt (by omega) hl) ((CharP.cast_eq_zero_iff (ZMod ℓ) ℓ n).mp he)
  let S := ((derivative f).map φ).roots.toFinset
  let g := fun y : F ↦ -((f.map φ).eval y)
  have hs : (g '' (S : Set F)).ncard ≤ n := by
    refine (Set.ncard_image_le S.finite_toSet).trans ?_
    rw [Set.ncard_coe_finset]
    exact (Multiset.toFinset_card_le _).trans ((card_roots' _).trans
      (natDegree_map_le.trans ((natDegree_derivative_le _).trans (by omega))))
  refine (Set.ncard_le_ncard_of_injOn φ ?_ φ.injective.injOn (S.finite_toSet.image _)).trans hs
  rintro x ⟨d, hd₁, hd₂, hdd⟩
  have hne : d ≠ 0 := ne_zero_of_dvd_ne_zero hder hd₂
  have hpos : 0 < (d.map φ).roots.card := by
    rw [← (IsAlgClosed.splits _).natDegree_eq_card_roots, natDegree_map]; omega
  obtain ⟨y, hy⟩ := Multiset.card_pos_iff_exists_mem.mp hpos
  have hr := (mem_roots (map_ne_zero hne)).mp hy
  have hx := dvd_iff_isRoot.mpr hr
  have hr₁ := dvd_iff_isRoot.mp (hx.trans (Polynomial.map_dvd φ hd₁))
  have hr₂ := dvd_iff_isRoot.mp (hx.trans (Polynomial.map_dvd φ hd₂))
  refine ⟨y, Multiset.mem_toFinset.mpr ((mem_roots (map_ne_zero hder)).mpr hr₂), ?_⟩
  rw [IsRoot.def, Polynomial.map_add, map_C, eval_add, eval_C] at hr₁
  exact neg_eq_of_add_eq_zero_right hr₁

/-- For `n ≥ 3`, `shift0 p` lies in `box n H` whenever `p` does. -/
lemma shift0_box (hn : 3 ≤ n) (hp : p ∈ box n H) : shift0 p ∈ box n H := by
  have h₀ : (C (p.coeff 0)).degree < p.degree := by
    rw [hp.2.1]
    exact degree_C_le.trans_lt (by exact_mod_cast (by omega : 0 < n))
  refine ⟨?_, (degree_sub_eq_left_of_degree_lt h₀).trans hp.2.1, ?_⟩
  · rw [Monic, shift0, leadingCoeff_sub_of_degree_lt h₀, hp.1.leadingCoeff]
  · intro i hi
    rw [shift0, coeff_sub, coeff_C]
    split
    · subst i; simp
    · rw [sub_zero]; exact hp.2.2 i hi

private lemma critical_mem {ℓ : ℕ} [hl : Fact ℓ.Prime] (hp : p ∈ box n H)
    (hs : strong p n ℓ) : (p.coeff 0 : ZMod ℓ) ∈ critical (shift0 p) ℓ := by
  have h : reduce (shift0 p) ℓ + C (p.coeff 0 : ZMod ℓ) = reduce p ℓ := by
    simp [reduce, shift0]
  have h' : derivative (reduce (shift0 p) ℓ) = derivative (reduce p ℓ) := by
    simpa using congrArg derivative h
  exact ⟨_, h.symm ▸ (EuclideanDomain.gcd_dvd_left (reduce p ℓ) (derivative (reduce p ℓ))),
    by rw [h']; apply EuclideanDomain.gcd_dvd_right, gcd_degree hp hs⟩

private lemma sMod_unique {s : Finset ℕ} (hs : ∀ ℓ ∈ s, ℓ.Prime) {x y : ℤ}
    (hx : |x| ≤ (H : ℤ)) (hy : |y| ≤ (H : ℤ)) (hlarge : 2 * H < modulus s)
    (he : ∀ ℓ ∈ s, (x : ZMod ℓ) = (y : ZMod ℓ)) : x = y := by
  obtain ⟨hx₁, hx₂⟩ := abs_le.mp hx
  obtain ⟨hy₁, hy₂⟩ := abs_le.mp hy
  apply div_code_inj (H := H) hs he
  rw [Int.ediv_eq_zero_of_lt (by omega) (by omega), Int.ediv_eq_zero_of_lt (by omega) (by omega)]

/-- The polynomials `p` of `box n H` with `W n p ≠ 0` and a set of primes `ℓ > n` with `H ≤ ℓ ^ k`,
at which `p` is strong, whose product exceeds `2 H`. -/
def wide (n H k : ℕ) : Set ℤ[X] :=
  {p ∈ box n H | W n p ≠ 0 ∧ ∃ s : Finset ℕ, 2 * H < modulus s ∧
    ∀ ℓ ∈ s, ℓ.Prime ∧ n < ℓ ∧ H ≤ ℓ ^ k ∧ strong p n ℓ}

private def slice (n H k : ℕ) (q : ℤ[X]) := {p ∈ wide n H k | shift0 p = q}

private lemma slice_bound (hn : 3 ≤ n) (k : ℕ) (q : ℤ[X]) :
    (slice n H k q).ncard ≤ (n + 1) ^ (bigDiv n H k q).card := by
  classical
  rcases (slice n H k q).eq_empty_or_nonempty with he | ⟨p, hp⟩
  · rw [he, Set.ncard_empty]; exact Nat.zero_le _
  have hq : q ∈ box n H := hp.2 ▸ shift0_box hn hp.1.1
  let S := bigDiv n H k q
  have prime (ℓ : S) : ℓ.val.Prime :=
    Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp ℓ.property).1
  let (ℓ : S) : Fact ℓ.val.Prime := ⟨prime ℓ⟩
  let V (ℓ : S) := Option ↥(critical q ℓ.val)
  have hf (ℓ : S) : Finite (V ℓ) := by unfold V; infer_instance
  have hc (ℓ : S) : Nat.card (V ℓ) ≤ n + 1 := by
    let := Fintype.ofFinite ↥(critical q ℓ.val)
    unfold V
    rw [Nat.card_eq_fintype_card, Fintype.card_option, ← Nat.card_eq_fintype_card,
      Nat.card_coe_set_eq]
    exact Nat.succ_le_succ (critical_values hn (Finset.mem_filter.mp ℓ.property).2.1 hq)
  let A := slice n H k q
  let code : A → (∀ ℓ : S, V ℓ) := fun p ℓ ↦
    if h : (p.val.coeff 0 : ZMod ℓ.val) ∈ critical q ℓ.val then some ⟨_, h⟩ else none
  have inj : Injective code := by
    intro x y he
    obtain ⟨s, hs, hs'⟩ := x.property.1.2.2
    have hxy : x.val.coeff 0 = y.val.coeff 0 := by
      apply sMod_unique (fun ℓ h ↦ (hs' ℓ h).1) (x.property.1.1.2.2 0 (by omega))
        (y.property.1.1.2.2 0 (by omega)) hs
      intro ℓ hℓ
      obtain ⟨hpr, hnℓ, hk, hstr⟩ := hs' ℓ hℓ
      have : Fact ℓ.Prime := ⟨hpr⟩
      have hm : ℓ ∈ S := by
        unfold S
        rw [← x.property.2, bigDiv_shift]
        refine Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hpr, ?_,
          Int.natAbs_ne_zero.mpr x.property.1.2.1⟩, hnℓ, hk⟩
        simpa using Int.natAbs_dvd_natAbs.mpr (W_dvd hn x.property.1.1 hstr)
      let r : S := ⟨ℓ, hm⟩
      have hmem := critical_mem x.property.1.1 hstr
      rw [x.property.2] at hmem
      have he' := congrFun he r
      by_cases hy : (y.val.coeff 0 : ZMod ℓ) ∈ critical q ℓ
      · simp only [code, r, hmem, hy, dite_eq_left] at he'
        exact congrArg Subtype.val (Option.some.inj he')
      · simp [code, r, hmem, hy] at he'
    apply Subtype.ext
    have ht := x.property.2.trans y.property.2.symm
    rw [shift0, shift0, hxy] at ht
    exact sub_left_inj.mp ht
  have h := Nat.card_le_card_of_injective code inj
  rw [Nat.card_pi, Nat.card_coe_set_eq] at h
  refine h.trans ((Finset.prod_le_prod (fun ℓ _ ↦ hc ℓ)).trans_eq ?_)
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_coe]

private def prefixSet (n H : ℕ) : Set ℤ[X] := {p ∈ box n H | p.coeff 0 = 0}

private lemma prefix_card (n H : ℕ) : (prefixSet n H).ncard ≤ (2 * H + 1) ^ (n - 1) := by
  let B := Finset.Icc (-(H : ℤ)) (H : ℤ)
  let code : prefixSet n H → (Fin (n - 1) → ↥B) := fun q i ↦
    ⟨q.val.coeff (i.val + 1), Finset.mem_Icc.mpr (abs_le.mp (q.property.1.2.2 _ (by omega)))⟩
  have hinj : Injective code := by
    intro q r he
    have hq := model_eq q.property.1.1 (natDegree_eq_of_degree_eq_some q.property.1.2.1)
    have hr := model_eq r.property.1.1 (natDegree_eq_of_degree_eq_some r.property.1.2.1)
    apply Subtype.ext
    rw [← hq, ← hr]
    apply congrArg model
    funext i
    rcases i with ⟨_|j, hj⟩
    · exact q.property.2.trans r.property.2.symm
    · exact congrArg (fun u ↦ (u ⟨j, by omega⟩).val) he
  have hc := Nat.card_le_card_of_injective code hinj
  rw [Nat.card_coe_set_eq, Nat.card_fun, Nat.card_fin, Nat.card_eq_fintype_card,
    Fintype.card_coe, show B.card = 2 * H + 1 by unfold B; rw [Int.card_Icc]; omega] at hc
  exact hc

private lemma wide_card (hn : 3 ≤ n) (hH : dim n ≤ H) (hf : (dim n).factorial ≤ H) (k : ℕ) :
    (wide n H k).ncard ≤ (2 * H + 1) ^ (n - 1) * (n + 1) ^ (expo n * k) := by
  classical
  have hfin : (prefixSet n H).Finite := (box_finite n H).subset fun _ h ↦ h.1
  let P := hfin.toFinset
  have hs : wide n H k ⊆ ⋃ q ∈ P, slice n H k q := by
    intro p hp
    refine Set.mem_iUnion₂.mpr ⟨shift0 p, hfin.mem_toFinset.mpr ⟨shift0_box hn hp.1, ?_⟩, hp, rfl⟩
    simp [shift0]
  have hU : (⋃ q ∈ P, slice n H k q).Finite :=
    P.finite_toSet.biUnion fun q _ ↦ (box_finite n H).subset fun _ h ↦ h.1.1
  refine (Set.ncard_le_ncard hs hU).trans ((P.set_ncard_biUnion_le (slice n H k)).trans ?_)
  calc
    _ ≤ ∑ _q ∈ P, (n + 1) ^ (expo n * k) := by
      refine Finset.sum_le_sum fun q _ ↦ ?_
      rcases (slice n H k q).eq_empty_or_nonempty with h|⟨p, hp⟩
      · rw [h, Set.ncard_empty]; exact Nat.zero_le _
      refine (slice_bound hn k q).trans (Nat.pow_le_pow_right (by omega) ?_)
      rw [← hp.2, bigDiv_shift]
      exact bigDiv_card hn hH hf hp.1.1 hp.1.2.1 k
    _ ≤ _ := by
      rw [Finset.sum_const, smul_eq_mul, show P.card = (prefixSet n H).ncard from
        (Set.ncard_eq_toFinset_card _ hfin).symm]
      exact Nat.mul_le_mul_right _ (prefix_card _ _)

private lemma wide_isBigO (hn : 3 ≤ n) (k : ℕ) :
    (fun H ↦ ((wide n H k).ncard : ℝ)) =O[atTop] (fun H ↦ (H ^ (n - 1) : ℝ)) := by
  refine Asymptotics.isBigO_iff.mpr ⟨((3 ^ (n - 1) * (n + 1) ^ (expo n * k) : ℕ) : ℝ), ?_⟩
  filter_upwards [eventually_ge_atTop (dim n), eventually_ge_atTop (dim n).factorial,
    eventually_ge_atTop 1] with H hH hf hH₁
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (by positivity)]
  suffices (wide n H k).ncard ≤
      3 ^ (n - 1) * (n + 1) ^ (expo n * k) * H ^ (n - 1) by exact_mod_cast this
  calc
    _ ≤ _ := wide_card hn hH hf k
    _ ≤ (3 * H) ^ (n - 1) * (n + 1) ^ (expo n * k) := by gcongr; omega
    _ = _ := by rw [mul_pow]; ring

section Smooth

open Real

private lemma prime_mass (s : Finset ℕ) (hs : ∀ p ∈ s, p.Prime) {N : ℕ} (hn : 1 ≤ N)
    (hb : ∀ p ∈ s, p ≤ N) :
    ∑ p ∈ s, Real.log p / p ≤ 2 * Real.log N := by
  classical
  let I := Finset.Icc 1 N
  let f (p i : ℕ) := if p ∣ i then Real.log (p : ℝ) else 0
  have hi (i : ℕ) (h : i ∈ I) : ∑ p ∈ s, f p i ≤ Real.log N := by
    obtain ⟨hi₁, hi₂⟩ := Finset.mem_Icc.mp h
    let t := s.filter fun p ↦ p ∣ i
    have ht : t ⊆ i.primeFactors := by
      intro p hp
      obtain ⟨h₁, h₂⟩ := Finset.mem_filter.mp hp
      exact Nat.mem_primeFactors.mpr ⟨hs p h₁, h₂, by omega⟩
    have hd : modulus t ∣ i :=
      (Finset.prod_dvd_prod_of_subset _ _ id ht).trans (Nat.prod_primeFactors_dvd i)
    have hpos (p : ℕ) (hp : p ∈ t) := (hs p (Finset.mem_filter.mp hp).1).pos
    unfold f
    rw [← Finset.sum_filter, ← Real.log_prod (fun p hp ↦ (Nat.cast_pos.mpr (hpos p hp)).ne'),
      ← Nat.cast_prod]
    exact Real.log_le_log
      (Nat.cast_pos.mpr (modulus_pos (fun p hp ↦ hs p (Finset.mem_filter.mp hp).1)))
      (Nat.cast_le.mpr ((Nat.le_of_dvd hi₁ hd).trans hi₂))
  have hp (p : ℕ) (h : p ∈ s) :
      (N : ℝ) * (Real.log p / p) ≤ 2 * ∑ i ∈ I, f p i := by
    have hpos := (hs p h).pos
    have hlog : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by exact_mod_cast hpos)
    let T := Finset.Icc 1 (N / p)
    let U := T.image (fun j ↦ j * p)
    have hu : U ⊆ I := by
      intro i hmem
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hmem
      obtain ⟨hl, hr⟩ := Finset.mem_Icc.mp hj
      exact Finset.mem_Icc.mpr ⟨Nat.mul_pos hl hpos, (Nat.le_div_iff_mul_le hpos).mp hr⟩
    have hsum : (N / p : ℕ) * Real.log (p : ℝ) ≤ ∑ i ∈ I, f p i := by
      calc
        _ = ∑ _i ∈ U, Real.log (p : ℝ) := by
          have hcard : U.card = N / p := by
            rw [show U = _ from rfl, Finset.card_image_of_injective _
              (fun _ _ he ↦ Nat.eq_of_mul_eq_mul_right hpos he)]
            simp [T, Nat.card_Icc]
          rw [Finset.sum_const, nsmul_eq_mul, hcard]
        _ = ∑ i ∈ U, f p i := by
          refine Finset.sum_congr rfl fun i hi' ↦ ?_
          obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hi'
          simp [f]
        _ ≤ _ :=
          Finset.sum_le_sum_of_subset_of_nonneg hu (by intros; unfold f; split <;> simp [hlog])
    have hd : N ≤ 2 * (N / p) * p := by
      have hdm := Nat.mod_add_div N p
      have hlt := Nat.mod_lt N hpos
      have hq := Nat.div_pos (hb p h) hpos
      nlinarith
    have hd' : (N : ℝ) ≤ 2 * ↑(N / p) * (p : ℝ) := by exact_mod_cast hd
    rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_right hd' hlog,
      mul_le_mul_of_nonneg_right hsum (Nat.cast_nonneg (α := ℝ) p)]
  apply le_of_mul_le_mul_left _ (by positivity : (0 : ℝ) < N)
  rw [Finset.mul_sum]
  refine (Finset.sum_le_sum hp).trans ?_
  rw [← Finset.mul_sum, Finset.sum_comm]
  refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum hi) (by norm_num : (0 : ℝ) ≤ 2)).trans ?_
  simp [I, Nat.card_Icc]; linarith

private lemma determinant_residues {ℓ : ℕ} [hℓ : Fact ℓ.Prime] (hn : 3 ≤ n)
    (hs : ¬ (ℓ : ℤ) ∣ W n (X ^ n + X : ℤ[X])) :
    {x : Fin n → ZMod ℓ | W n (model x) = 0}.ncard ≤
      n * (ℓ ^ (n - 1) * (dim n * n)) := by
  have hw : W n (X ^ n + X : (ZMod ℓ)[X]) ≠ 0 := by
    rw [← CharP.intCast_eq_zero_iff (ZMod ℓ), ← eq_intCast (algebraMap ℤ (ZMod ℓ)), W_map] at hs
    simpa using hs
  let i : Fin n := ⟨1, by omega⟩
  have he : model (update (fun _ : Fin n ↦ (0:ZMod ℓ)) i 1) = X ^ n + X := by
    rw [model_update, update_eq_self_iff.mpr rfl]
    simp [i, model]
  rw [← he] at hw
  simpa [ZMod.card] using grid_bound hn Finset.univ hw

private lemma model_mod (hp : p ∈ box n H) (ℓ : ℕ) [Fact ℓ.Prime] :
    model (fun i : Fin n ↦ (p.coeff i : ZMod ℓ)) = reduce p ℓ := by
  have h := model_eq (hp.1.map (algebraMap ℤ (ZMod ℓ))) ((hp.1.natDegree_map _).trans
    (natDegree_eq_of_degree_eq_some hp.2.1))
  simpa [coeff_map, reduce] using h

private def hitSet (n H : ℕ) (s : Finset ℕ) : Set ℤ[X] :=
  {p ∈ box n H | ∀ ℓ ∈ s, (ℓ : ℤ) ∣ W n p}

private def hitPrefix (n H : ℕ) (s : Finset ℕ) : Set ℤ[X] :=
  {p ∈ prefixSet n H | ∀ ℓ ∈ s, (ℓ : ℤ) ∣ W n p}

private def cost (n : ℕ) := n * (dim n * n)

/-- `ℓ` is a prime that does not divide `W n (X ^ n + X)`. -/
def eligible (n ℓ : ℕ) := ℓ.Prime ∧ ¬ (ℓ : ℤ) ∣ W n (X ^ n + X : ℤ[X])

private lemma hit_card (hn : 3 ≤ n) (H : ℕ) {s : Finset ℕ} (hs : ∀ ℓ ∈ s, eligible n ℓ) :
    (hitSet n H s).ncard ≤
      (2 * H / modulus s + 1) ^ n * ((cost n) ^ s.card * (modulus s) ^ (n - 1)) := by
  classical
  let A := hitSet n H s
  let m := modulus s
  have hp' : ∀ ℓ ∈ s, ℓ.Prime := fun ℓ h ↦ (hs ℓ h).1
  have hm : 0 < (m : ℤ) := by exact_mod_cast modulus_pos hp'
  let inst (ℓ : s) : Fact ℓ.val.Prime := ⟨hp' ℓ.val ℓ.property⟩
  let T (ℓ : s) := {x : Fin n → ZMod ℓ.val | W n (model x) = 0}
  have hf (ℓ : s) : Finite ↥(T ℓ) := Set.toFinite _
  let code₁ : A → Fin n → Fin (2 * H / m + 1) := fun p i ↦
    ⟨((p.val.coeff i + H) / (m : ℤ)).toNat, by
      have hc := (abs_le.mp (p.property.1.2.2 i.val i.isLt)).2
      have hu : (p.val.coeff i + H) / (m : ℤ) ≤ ((2 * H / m : ℕ) : ℤ) := by
        rw [Int.natCast_ediv, Nat.cast_mul, Nat.cast_ofNat]
        exact Int.ediv_le_ediv hm (by omega)
      exact Nat.lt_succ_of_le (Int.toNat_le.mpr hu)⟩
  let code₂ : A → (∀ ℓ : s, ↥(T ℓ)) := fun p ℓ ↦ ⟨fun i ↦ (p.val.coeff i : ZMod ℓ.val), by
    change W n (model _) = 0
    rw [model_mod p.property.1, reduce, ← W_map, eq_intCast, CharP.intCast_eq_zero_iff _ ℓ.val]
    exact p.property.2 _ ℓ.property⟩
  let code (p : A) := (code₁ p, code₂ p)
  have inj : Injective code := by
    intro p q he
    have hp : p.val ∈ box n H := p.property.1
    have hq : q.val ∈ box n H := q.property.1
    apply Subtype.ext
    rw [← model_eq hp.1 (natDegree_eq_of_degree_eq_some hp.2.1),
      ← model_eq hq.1 (natDegree_eq_of_degree_eq_some hq.2.1)]
    apply congrArg model
    funext i
    refine div_code_inj (H := H) hp' (fun ℓ hℓ ↦ ?_) ?_
    · exact congrArg (fun z ↦ (z.2 ⟨ℓ, hℓ⟩).val i) he
    · have he' : ((p.val.coeff i + H) / (m : ℤ)).toNat =
          ((q.val.coeff i + H) / (m : ℤ)).toNat := congrArg (fun z ↦ (z.1 i).val) he
      have h₁ := (abs_le.mp (hp.2.2 i i.isLt)).1
      have h₂ := (abs_le.mp (hq.2.2 i i.isLt)).1
      have u := Int.ediv_nonneg (show 0 ≤ p.val.coeff i + H by omega) hm.le
      have v := Int.ediv_nonneg (show 0 ≤ q.val.coeff i + H by omega) hm.le
      change (p.val.coeff i + H) / (m : ℤ) = (q.val.coeff i + H) / (m : ℤ)
      omega
  have hcard : Nat.card (∀ ℓ : s, ↥(T ℓ)) ≤ (cost n) ^ s.card * (modulus s) ^ (n - 1) := by
    rw [Nat.card_pi]
    refine (Finset.prod_le_prod
      (fun ℓ _ ↦ show Nat.card ↥(T ℓ) ≤ cost n * ℓ.val ^ (n - 1) from ?_)).trans_eq ?_
    · rw [Nat.card_coe_set_eq]
      exact (determinant_residues hn (hs ℓ.val ℓ.property).2).trans_eq (by unfold cost; ring)
    · rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_coe,
        Finset.prod_pow, modulus, DisjointUnitSums.label]
      exact congrArg (fun t : ℕ ↦ (cost n) ^ s.card * t ^ (n - 1)) (Finset.prod_attach s id)
  have hl := Nat.card_le_card_of_injective code inj
  rw [Nat.card_prod, Nat.card_fun, Nat.card_fin, Nat.card_fin, Nat.card_coe_set_eq] at hl
  exact hl.trans (Nat.mul_le_mul_left _ hcard)

private lemma hit_prefix_bound (hn : 3 ≤ n) (hH : 1 ≤ H) {s : Finset ℕ}
    (hs : ∀ ℓ ∈ s, eligible n ℓ) (hm : modulus s ≤ H) :
    (hitPrefix n H s).ncard * modulus s ≤ 3 ^ n * H ^ (n - 1) * (cost n) ^ s.card := by
  classical
  let A := hitPrefix n H s
  have hsub : ∀ (p : A) (j : Fin H), p.val + C (j.val : ℤ) ∈ hitSet n H s := by
    intro p j
    have hp := p.property.1.1
    have h0 : (C (j.val : ℤ)).degree < p.val.degree := by
      rw [hp.2.1]; exact degree_C_le.trans_lt (by exact_mod_cast (by omega : 0 < n))
    refine ⟨⟨?_, (degree_add_eq_left_of_degree_lt h0).trans hp.2.1, ?_⟩, ?_⟩
    · rw [Monic, add_comm, leadingCoeff_add_of_degree_lt h0, hp.1.leadingCoeff]
    · intro i hi
      rw [coeff_add, coeff_C]
      split
      · subst i; rw [p.property.1.2, zero_add, abs_of_nonneg (by positivity)]; omega
      · rw [add_zero]; exact hp.2.2 i hi
    · rw [W_shift]; exact p.property.2
  let c : A × Fin H → ↥(hitSet n H s) := fun z ↦ ⟨_, hsub z.1 z.2⟩
  have cinj : Injective c := by
    rintro ⟨p, i⟩ ⟨q, j⟩ he
    have h : p.val + C (i.val : ℤ) = q.val + C (j.val : ℤ) := congrArg Subtype.val he
    have hv := congrArg (fun r : ℤ[X] ↦ r.coeff 0) h
    have hij : i = j := Fin.ext (by simpa [p.property.1.2, q.property.1.2] using hv)
    subst j
    exact Prod.ext (Subtype.ext (add_right_cancel h)) rfl
  have : Finite ↥(hitSet n H s) := (box_finite n H).subset fun _ h ↦ h.1
  have hc := Nat.card_le_card_of_injective c cinj
  rw [Nat.card_prod, Nat.card_fin, Nat.card_coe_set_eq, Nat.card_coe_set_eq] at hc
  have hmod : 0 < modulus s := modulus_pos fun ℓ h ↦ (hs ℓ h).1
  have hq : (2 * H / modulus s + 1) * modulus s ≤ 3 * H := by
    rw [add_mul, one_mul]; have := Nat.div_mul_le_self (2 * H) (modulus s); omega
  apply le_of_mul_le_mul_right _ (Nat.mul_pos hH (Nat.pow_pos (n := n - 1) hmod))
  calc
    _ = ((hitPrefix n H s).ncard * H) * modulus s ^ n := by
      rw [mul_assoc, mul_left_comm (modulus s), ← pow_succ', Nat.sub_add_cancel (by omega)]
      ring
    _ ≤ ((2 * H / modulus s + 1) ^ n * (cost n ^ s.card * modulus s ^ (n - 1))) * modulus s ^ n :=
      Nat.mul_le_mul_right _ (hc.trans (hit_card hn H hs))
    _ = ((2 * H / modulus s + 1) * modulus s) ^ n * (cost n ^ s.card * modulus s ^ (n - 1)) := by
      rw [mul_pow]; ring
    _ ≤ (3 * H) ^ n * (cost n ^ s.card * modulus s ^ (n - 1)) :=
      Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hq _)
    _ = _ := by
      rw [mul_pow, show H ^ n = H ^ (n - 1) * H by rw [← pow_succ, Nat.sub_add_cancel (by omega)]]
      ring

open scoped Classical in
private def mass (n : ℕ) (P : Finset ℕ) (q : ℤ[X]) : ℝ :=
  ∑ ℓ ∈ P, if (ℓ : ℤ) ∣ W n q then Real.log ℓ else 0

private def dense (n H : ℕ) (P s : Finset ℕ) (T : ℝ) :=
  {q ∈ hitPrefix n H s | 2 * T ≤ mass n P q}

private lemma dense_fin (n H : ℕ) (P s : Finset ℕ) (T : ℝ) : (dense n H P s T).Finite :=
  (box_finite n H).subset fun _ h ↦ h.1.1.1

private lemma dense_step {P s : Finset ℕ} (hs : s ⊆ P) {T : ℝ} {M : ℕ} (hM : 1 ≤ M)
    (hm : ∀ ℓ ∈ P, ℓ ≤ M) (ht : s.card * Real.log M ≤ T) :
    ((dense n H P s T).ncard : ℝ) * T ≤
      ∑ ℓ ∈ P \ s, Real.log ℓ * ((dense n H P (insert ℓ s) T).ncard : ℝ) := by
  classical
  let D := (dense_fin n H P s T).toFinset
  let w := fun (ℓ : ℕ) (q : ℤ[X]) ↦ if (ℓ : ℤ) ∣ W n q then Real.log ℓ else 0
  have hw (q : ℤ[X]) (hq : q ∈ D) : T ≤ ∑ ℓ ∈ P \ s, w ℓ q := by
    have h : 2 * T ≤ ∑ ℓ ∈ P, w ℓ q := ((dense_fin n H P s T).mem_toFinset.mp hq).2
    have hx : (∑ ℓ ∈ s, w ℓ q) ≤ T := by
      refine le_trans ?_ ht
      rw [← nsmul_eq_mul, ← Finset.sum_const]
      apply Finset.sum_le_sum
      intro ℓ hℓ
      have hlog : 0 ≤ Real.log M := Real.log_nonneg (by exact_mod_cast hM)
      unfold w
      by_cases he : ℓ = 0
      · simp [he, hlog]
      split
      · exact Real.log_le_log (by positivity) (by exact_mod_cast hm ℓ (hs hℓ))
      · exact hlog
    have he := Finset.sum_sdiff hs (f := fun ℓ ↦ w ℓ q)
    linarith
  have he : (dense n H P s T).ncard = D.card := Set.ncard_eq_toFinset_card _ _
  rw [he, ← nsmul_eq_mul, ← Finset.sum_const]
  refine (Finset.sum_le_sum hw).trans ?_
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun ℓ _ ↦ ?_
  have hfilter : D.filter (fun q ↦ (ℓ : ℤ) ∣ W n q) =
      (dense_fin n H P (insert ℓ s) T).toFinset := by
    ext q
    simp [D, dense, hitPrefix, and_left_comm, and_comm]
  unfold w
  rw [← Finset.sum_filter, hfilter, Finset.sum_const, nsmul_eq_mul, mul_comm,
    Set.ncard_eq_toFinset_card _ (dense_fin n H P (insert ℓ s) T)]

private lemma dense_moment (hn : 3 ≤ n) (hH : 1 ≤ H) {P : Finset ℕ}
    (hp : ∀ ℓ ∈ P, eligible n ℓ) {M : ℕ} (hM : 1 ≤ M) (hm : ∀ ℓ ∈ P, ℓ ≤ M)
    {T : ℝ} (hT : 0 ≤ T) (r : ℕ) (s : Finset ℕ) (hs : s ⊆ P)
    (hsize : M ^ (s.card + r) ≤ H) (ht : ((s.card : ℝ) + r) * Real.log M ≤ T) :
    ((dense n H P s T).ncard : ℝ) * modulus s * T ^ r ≤
      3 ^ n * (H : ℝ) ^ (n - 1) * (cost n : ℝ) ^ (s.card + r) * (2 * Real.log M) ^ r := by
  have hlog : 0 ≤ Real.log M := Real.log_nonneg (by exact_mod_cast hM)
  induction r generalizing s with
  | zero =>
    have hms : modulus s ≤ H := by
      rw [Nat.add_zero] at hsize
      refine le_trans ?_ hsize
      rw [← Finset.prod_const]
      exact Finset.prod_le_prod fun i hi ↦ hm _ (hs hi)
    have hfin : (hitPrefix n H s).Finite := (box_finite n H).subset fun _ h ↦ h.1.1
    have hsub : dense n H P s T ⊆ hitPrefix n H s := fun _ h ↦ h.1
    have hb := (Nat.mul_le_mul_right (modulus s) (Set.ncard_le_ncard hsub hfin)).trans
      (hit_prefix_bound hn hH (fun i hi ↦ hp i (hs hi)) hms)
    rw [pow_zero, pow_zero, mul_one, mul_one, Nat.add_zero]
    exact_mod_cast hb
  | succ r ih =>
    let U := 3 ^ n * (H : ℝ) ^ (n - 1) * (cost n : ℝ) ^ (s.card + r.succ) * (2 * Real.log M) ^ r
    have hu : 0 ≤ U := by unfold U; positivity
    have hstep := dense_step (n := n) (H := H) hs hM hm (show s.card * Real.log M ≤ T by
      exact (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (Nat.cast_nonneg _)) hlog).trans ht)
    calc
      _ = ((dense n H P s T).ncard : ℝ) * T * (modulus s * T ^ r) := by ring
      _ ≤ (∑ ℓ ∈ P \ s, Real.log ℓ * ((dense n H P (insert ℓ s) T).ncard : ℝ)) *
          (modulus s * T ^ r) := mul_le_mul_of_nonneg_right hstep (by positivity)
      _ ≤ ∑ ℓ ∈ P \ s, (Real.log ℓ / ℓ) * U := by
        rw [Finset.sum_mul]
        refine Finset.sum_le_sum fun ℓ hℓ ↦ ?_
        obtain ⟨hi, hni⟩ := Finset.mem_sdiff.mp hℓ
        have he : (insert ℓ s).card + r = s.card + r.succ := by
          rw [Finset.card_insert_of_notMem hni]; omega
        have hr := ih (insert ℓ s) (Finset.insert_subset hi hs) (by rwa [he]) (by
          rw [← Nat.cast_add, he, Nat.cast_add]; exact ht)
        rw [he, show modulus (insert ℓ s) =
          ℓ * modulus s by unfold modulus DisjointUnitSums.label; rw [Finset.prod_insert hni],
            Nat.cast_mul] at hr
        have hl : (1 : ℝ) ≤ ℓ := by exact_mod_cast (hp ℓ hi).1.pos
        refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left hr
          (div_nonneg (Real.log_nonneg hl) (by positivity)))
        field_simp
      _ ≤ _ := by
        rw [← Finset.sum_mul]
        have hb := prime_mass (P \ s) (fun _ h ↦ (hp _ (Finset.mem_sdiff.mp h).1).1)
          hM (fun _ h ↦ hm _ (Finset.mem_sdiff.mp h).1)
        exact (mul_le_mul_of_nonneg_right hb hu).trans_eq
          (by unfold U; rw [Nat.succ_eq_add_one]; ring)

open scoped Classical in
private def smoothPrimes (n H t : ℕ) :=
  (Finset.Icc 1 H).filter fun ℓ ↦ eligible n ℓ ∧ ℓ ^ t ≤ H

private lemma smooth_char {ℓ t : ℕ}
    (ht : 1 ≤ t) : ℓ ∈ smoothPrimes n H t ↔ eligible n ℓ ∧ ℓ ^ t ≤ H := by
  classical
  refine ⟨fun h ↦ (Finset.mem_filter.mp h).2, fun h ↦ Finset.mem_filter.mpr ⟨?_, h⟩⟩
  exact Finset.mem_Icc.mpr ⟨h.1.1.pos, (Nat.le_self_pow (by omega) ℓ).trans h.2⟩

/-- The number `log H / (2 L)`. -/
def threshold (H L : ℕ) : ℝ := Real.log H / (2 * L)

private def cutoff (L m r : ℕ) := 2 * L * (m + r)

private def denseAt (n H L m r : ℕ) :=
  dense n H (smoothPrimes n H (cutoff L m r)) ∅ (threshold H L)

private lemma dense_decay (hn : 3 ≤ n) (hH : 2 ≤ H) {L m c : ℕ} (hl : 1 ≤ L) (hc : 1 ≤ c)
    (hm : 1 ≤ m) (hmc : 4 * c * cost n ≤ m) (r : ℕ) :
    ((denseAt n H L m r).ncard : ℝ) * (2 * c : ℝ) ^ r ≤ 3 ^ n * (H : ℝ) ^ (n - 1) := by
  classical
  let t := cutoff L m r
  let T := threshold H L
  let P := smoothPrimes n H t
  have ht : 1 ≤ t := by unfold t cutoff; exact Nat.mul_pos (Nat.mul_pos (by decide) hl) (by omega)
  have hT : 0 < T := by
    unfold T threshold
    have : (1 : ℝ) < H := by exact_mod_cast hH
    exact div_pos (Real.log_pos this) (by positivity)
  let S := insert 1 P
  have hs : S.Nonempty := ⟨1, Finset.mem_insert_self _ _⟩
  let M := S.max' hs
  have hM : 1 ≤ M := Finset.le_max' _ _ (Finset.mem_insert_self _ _)
  have hp : ∀ ℓ ∈ P, eligible n ℓ := fun _ h ↦ ((smooth_char ht).mp h).1
  have hb : ∀ ℓ ∈ P, ℓ ≤ M := fun _ h ↦ Finset.le_max' _ _ (Finset.mem_insert_of_mem h)
  have hpow : M ^ t ≤ H := by
    have h : M ∈ S := Finset.max'_mem _ _
    rcases Finset.mem_insert.mp h with he|he
    · rw [he, one_pow]; omega
    · exact ((smooth_char ht).mp he).2
  have hsize : M ^ r ≤ H := by
    refine (Nat.pow_le_pow_right hM ?_).trans hpow
    unfold t cutoff; nlinarith
  have hmT : ((m : ℝ) + r) * Real.log M ≤ T := by
    have hlog := Real.log_le_log (by positivity : (0 : ℝ) < (M : ℝ) ^ t)
      (show (M : ℝ) ^ t ≤ H by exact_mod_cast hpow)
    rw [Real.log_pow] at hlog
    unfold t cutoff at hlog
    push_cast at hlog
    unfold T threshold
    rw [le_div_iff₀ (by positivity)]
    linarith
  have hlog := Real.log_nonneg (show (1 : ℝ) ≤ M by exact_mod_cast hM)
  have hmt : (r : ℝ) * Real.log M ≤ T := by nlinarith [Nat.cast_nonneg (α := ℝ) m]
  have he := dense_moment (n := n) (H := H) hn (by omega) hp hM hb hT.le r ∅
    (Finset.empty_subset _) (by simpa using hsize) (by simpa using hmt)
  simp only [Finset.card_empty, zero_add,
    show modulus ∅ = 1 by simp [modulus, DisjointUnitSums.label], Nat.cast_one,
    mul_one] at he
  have hcl : (cost n : ℝ) * (2 * Real.log M) * (2 * c) ≤ T := by
    have hl' : (4 : ℝ) * c * cost n ≤ m := by exact_mod_cast hmc
    nlinarith [mul_le_mul_of_nonneg_right hl' hlog, mul_nonneg (Nat.cast_nonneg (α := ℝ) r) hlog]
  apply le_of_mul_le_mul_right _ (pow_pos hT r)
  calc
    _ = ((dense n H P ∅ T).ncard : ℝ) * T ^ r * (2 * c : ℝ) ^ r := by
      change ((dense n H P ∅ T).ncard : ℝ) * _ * _ = _; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right he (show 0 ≤ (2 * c : ℝ) ^ r by positivity)
    _ = 3 ^ n * (H : ℝ) ^ (n - 1) * ((cost n : ℝ) * (2 * Real.log M) * (2 * c)) ^ r := by
      simp only [mul_pow]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hcl r) (by positivity)

/-- The polynomials `p` of `box n H` with `W n p ≠ 0` and a set `s` of eligible primes `ℓ > n`, at
which `p` is strong, with `log (2 H) + 2 threshold H L < log (modulus s)`. -/
def veryWide (n H L : ℕ) : Set ℤ[X] :=
  {p ∈ box n H | W n p ≠ 0 ∧ ∃ s : Finset ℕ,
    Real.log (2 * (H : ℝ)) + 2 * threshold H L < Real.log (modulus s) ∧
    ∀ ℓ ∈ s, eligible n ℓ ∧ n < ℓ ∧ strong p n ℓ}

private lemma wide_of_light_mass (hn : 3 ≤ n) (hH : 2 ≤ H) {L t : ℕ} (ht : 1 ≤ t)
    (hp : p ∈ veryWide n H L)
    (h : mass n (smoothPrimes n H t) (shift0 p) < 2 * threshold H L) : p ∈ wide n H t := by
  classical
  obtain ⟨hb, hw, s, hs, hp⟩ := hp
  let P := smoothPrimes n H t
  have hspos (ℓ : ℕ) (h : ℓ ∈ s) := (hp ℓ h).1.1.pos
  have he : Real.log (modulus s) = ∑ ℓ ∈ s, Real.log ℓ := by
    rw [modulus, DisjointUnitSums.label, Nat.cast_prod,
      Real.log_prod (fun ℓ h ↦ (Nat.cast_pos.mpr (hspos ℓ h)).ne')]
  have hsmall : ∑ ℓ ∈ s ∩ P, Real.log ℓ ≤ mass n P (shift0 p) := by
    unfold mass
    rw [← Finset.sum_filter]
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro ℓ hℓ
      obtain ⟨hi, hj⟩ := Finset.mem_inter.mp hℓ
      have : Fact ℓ.Prime := ⟨(hp ℓ hi).1.1⟩
      exact Finset.mem_filter.mpr ⟨hj, W_quotient hn hb (hp ℓ hi).2.2⟩
    · intro ℓ hℓ _
      exact Real.log_nonneg
        (by exact_mod_cast (((smooth_char ht).mp (Finset.mem_filter.mp hℓ).1).1.1.pos))
  refine ⟨hb, hw, s \ P, ?_, ?_⟩
  · have htotal := Finset.sum_sdiff (show s ∩ P ⊆ s from Finset.inter_subset_left)
      (f := fun ℓ : ℕ ↦ Real.log (ℓ : ℝ))
    rw [show s \ (s ∩ P) = s \ P by ext; simp] at htotal
    have hlog : Real.log (2 * (H : ℝ)) < Real.log (modulus (s \ P)) := by
      rw [modulus, DisjointUnitSums.label, Nat.cast_prod, Real.log_prod (fun ℓ h ↦
        (Nat.cast_pos.mpr (hspos ℓ (Finset.mem_sdiff.mp h).1)).ne')]
      linarith
    have hpos := modulus_pos (s := s \ P) (fun ℓ h ↦ (hp ℓ (Finset.mem_sdiff.mp h).1).1.1)
    exact_mod_cast (Real.log_lt_log_iff (by positivity) (by positivity)).mp hlog
  · intro ℓ hℓ
    obtain ⟨hi, hj⟩ := Finset.mem_sdiff.mp hℓ
    obtain ⟨hel, hln, hstr⟩ := hp ℓ hi
    exact ⟨hel.1, hln, le_of_not_ge (fun h ↦ hj ((smooth_char ht).mpr ⟨hel, h⟩)), hstr⟩

private def layer (n H L m r : ℕ) := ⋃ q ∈ denseAt n H L m r, slice n H (cutoff L m (r + 1)) q

private lemma layer_finite (n H L m r : ℕ) : (layer n H L m r).Finite := by
  refine (box_finite n H).subset fun p hp ↦ ?_
  obtain ⟨q, _, hq⟩ := Set.mem_iUnion₂.mp hp
  exact hq.1.1

private def factorCost (n L : ℕ) := (n + 1) ^ (expo n * (2 * L))

private lemma layer_bound (hn : 3 ≤ n) (hH : dim n ≤ H) (hf : (dim n).factorial ≤ H)
    {L m : ℕ} (hl : 1 ≤ L) (hm : 1 ≤ m) (hmc : 4 * factorCost n L * cost n ≤ m) (r : ℕ) :
    ((layer n H L m r).ncard : ℝ) ≤
      (3 ^ n * (H : ℝ) ^ (n - 1) * (factorCost n L : ℝ) ^ (m + 1)) * (1 / 2 : ℝ) ^ r := by
  classical
  have h2 : 2 ≤ H := by unfold dim at hH; nlinarith
  have hc : 1 ≤ factorCost n L := Nat.one_le_pow _ _ (by omega)
  have hd := dense_decay hn h2 hl hc hm hmc r
  let t := cutoff L m (r + 1)
  let S := (dense_fin n H (smoothPrimes n H (cutoff L m r)) ∅ (threshold H L)).toFinset
  have he : layer n H L m r = ⋃ q ∈ S, slice n H t q := by simp [S, t, layer, denseAt]
  have hcard : (layer n H L m r).ncard ≤ (denseAt n H L m r).ncard * (n + 1) ^ (expo n * t) := by
    rw [he]
    refine (S.set_ncard_biUnion_le (slice n H t)).trans ?_
    have heq : (denseAt n H L m r).ncard = S.card := Set.ncard_eq_toFinset_card _ _
    rw [heq, show S.card * (n + 1) ^ (expo n * t) = ∑ _ ∈ S, (n + 1) ^ (expo n * t) by simp]
    refine Finset.sum_le_sum fun q _ ↦ ?_
    rcases (slice n H t q).eq_empty_or_nonempty with h|⟨p, hp⟩
    · rw [h, Set.ncard_empty]; exact Nat.zero_le _
    refine (slice_bound hn t q).trans (Nat.pow_le_pow_right (by omega) ?_)
    rw [← hp.2, bigDiv_shift]
    exact bigDiv_card hn hH hf hp.1.1 hp.1.2.1 t
  have he' : (n + 1) ^ (expo n * t) = (factorCost n L) ^ (m + 1) * (factorCost n L) ^ r := by
    unfold t cutoff factorCost
    rw [← pow_add, ← pow_mul]; congr 1; ring
  rw [he'] at hcard
  refine (Nat.cast_le.mpr hcard).trans ?_
  rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_pow, Nat.cast_pow, div_pow, one_pow,
    ← mul_div_assoc, mul_one, le_div_iff₀ (by positivity)]
  exact (show _ = ((denseAt n H L m r).ncard : ℝ) * (2 * factorCost n L : ℝ) ^ r *
    (factorCost n L : ℝ) ^ (m + 1) from by rw [mul_pow]; ring).trans_le
      (mul_le_mul_of_nonneg_right hd (by positivity))

private lemma wide_cover (hn : 3 ≤ n) (hH : 2 ≤ H) {L m : ℕ} (hl : 1 ≤ L) (hm : 1 ≤ m) :
    veryWide n H L ⊆ wide n H (cutoff L m 0) ∪ ⋃ r ∈ Finset.range H, layer n H L m r := by
  classical
  intro p hp
  let goodr (r : ℕ) := mass n (smoothPrimes n H (cutoff L m r)) (shift0 p) < 2 * threshold H L
  have hpos (r : ℕ) : 1 ≤ cutoff L m r := Nat.mul_pos (Nat.mul_pos (by decide) hl) (by omega)
  have hfinal : goodr H := by
    have he : smoothPrimes n H (cutoff L m H) = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro ℓ hℓ
      obtain ⟨he, hb⟩ := (smooth_char (hpos H)).mp hℓ
      have hle : H ≤ cutoff L m H := by unfold cutoff; nlinarith
      exact (Nat.lt_two_pow_self (n := H)).not_ge ((Nat.pow_le_pow_left he.1.two_le H).trans
        ((Nat.pow_le_pow_right he.1.pos hle).trans hb))
    unfold goodr mass threshold
    rw [he, Finset.sum_empty]
    have hlog := Real.log_pos (show (1 : ℝ) < H by exact_mod_cast hH)
    positivity
  have hex : ∃ r, goodr r := ⟨H, hfinal⟩
  have hmin := Nat.find_spec hex
  have hle := Nat.find_min' hex hfinal
  have hlt : ∀ {r : ℕ}, r < Nat.find hex → ¬ goodr r := fun h ↦ Nat.find_min hex h
  cases he : Nat.find hex with
  | zero =>
    rw [he] at hmin
    exact Or.inl (wide_of_light_mass hn hH (hpos 0) hp hmin)
  | succ r =>
    rw [he] at hmin hle
    have hmass : ¬ goodr r := hlt (by omega)
    refine Or.inr (Set.mem_iUnion₂.mpr ⟨r, Finset.mem_range.mpr hle, ?_⟩)
    refine Set.mem_iUnion₂.mpr ⟨shift0 p, ⟨⟨⟨shift0_box hn hp.1, by simp [shift0]⟩,
      by simp⟩, le_of_not_gt hmass⟩, wide_of_light_mass hn hH (hpos _) hp hmin, rfl⟩

private lemma veryWide_isBigO (hn : 3 ≤ n) {L : ℕ} (hl : 1 ≤ L) :
    (fun H ↦ ((veryWide n H L).ncard : ℝ)) =O[atTop] (fun H ↦ (H ^ (n - 1) : ℝ)) := by
  let m := 4 * factorCost n L * cost n + 1
  have hm : 1 ≤ m := by unfold m; omega
  obtain ⟨A, hA⟩ := Asymptotics.isBigO_iff.mp (wide_isBigO hn (cutoff L m 0))
  refine Asymptotics.isBigO_iff.mpr ⟨A + 3 ^ n * (factorCost n L : ℝ) ^ (m + 1) * 2, ?_⟩
  filter_upwards [hA, eventually_ge_atTop (dim n), eventually_ge_atTop (dim n).factorial,
    eventually_ge_atTop 2] with H ha hH hf h2
  have hfin : (wide n H (cutoff L m 0) ∪ ⋃ r ∈ Finset.range H, layer n H L m r).Finite :=
    (show (wide n H (cutoff L m 0)).Finite from (box_finite n H).subset (fun _ h ↦ h.1)).union
      ((Finset.range H).finite_toSet.biUnion (fun r _ ↦ layer_finite n H L m r))
  have h := (Set.ncard_le_ncard (wide_cover hn h2 hl hm) hfin).trans
    ((Set.ncard_union_le _ _).trans (Nat.add_le_add le_rfl
      ((Finset.range H).set_ncard_biUnion_le (layer n H L m))))
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (by positivity)] at ha ⊢
  refine (Nat.cast_le.mpr h).trans ?_
  rw [Nat.cast_add, Nat.cast_sum, add_mul]
  apply add_le_add ha
  have hmc : 4 * factorCost n L * cost n ≤ m := Nat.le_succ _
  refine (Finset.sum_le_sum (fun r _ ↦ layer_bound hn hH hf hl hm hmc r)).trans ?_
  rw [← Finset.mul_sum]
  have hg : ∑ r ∈ Finset.range H, (1 / 2 : ℝ) ^ r ≤ 2 := by
    rw [geom_sum_eq (by norm_num : (1 / 2 : ℝ) ≠ 1), div_le_iff_of_neg (by norm_num)]
    linarith [show 0 ≤ (1 / 2 : ℝ) ^ H by positivity]
  exact (mul_le_mul_of_nonneg_left hg (by positivity : 0 ≤ 3 ^ n * (H : ℝ) ^ (n - 1) *
    (factorCost n L : ℝ) ^ (m + 1))).trans_eq (by ring)

end Smooth

end Elimination

/-- The polynomials of `tailSet n H N k D` outside `nullSet n H` and `wide n H j`. -/
def pending (n H N k D j : ℕ) :=
  tailSet n H N k D \ (nullSet n H ∪ wide n H j)

private theorem of_pending (n : ℕ) (hn : 3 ≤ n) (N k D j : ℕ)
    (hrem : (fun H ↦ ((pending n H N k D j).ncard : ℝ)) =O[atTop]
      (fun H ↦ (H ^ (n - 1) : ℝ))) :
    (fun H ↦ (E n H : ℝ)) =O[atTop] (fun H ↦ (H ^ (n - 1) : ℝ)) := by
  apply of_tail n hn N k D
  obtain ⟨A, hA⟩ := Asymptotics.isBigO_iff.mp (null_isBigO hn)
  obtain ⟨B, hB⟩ := Asymptotics.isBigO_iff.mp (wide_isBigO hn j)
  obtain ⟨C, hC⟩ := Asymptotics.isBigO_iff.mp hrem
  refine Asymptotics.isBigO_iff.mpr ⟨A + B + C, ?_⟩
  filter_upwards [hA, hB, hC] with H ha hb hc
  have hf : ((nullSet n H ∪ wide n H j) ∪ pending n H N k D j).Finite := by
    refine (box_finite n H).subset ?_
    rintro p ((hp | hp) | hp)
    · exact hp.1
    · exact hp.1
    · have ht := hp.1
      rw [tailSet] at ht
      split at ht
      · exact ht.1.1.1.1
      · exact ht.1.1.1
  have hs : tailSet n H N k D ⊆ (nullSet n H ∪ wide n H j) ∪ pending n H N k D j :=
    fun _ h ↦ or_iff_not_imp_left.mpr fun h' ↦ ⟨h, h'⟩
  have h := (Set.ncard_le_ncard hs hf).trans ((Set.ncard_union_le _ _).trans
    (Nat.add_le_add (Set.ncard_union_le _ _) le_rfl))
  simp only [Real.norm_of_nonneg (Nat.cast_nonneg _)] at ha hb hc ⊢
  rw [add_mul, add_mul]
  refine (Nat.cast_le.mpr h).trans ?_
  rw [Nat.cast_add, Nat.cast_add]
  exact add_le_add (add_le_add ha hb) hc

/-- The polynomials of `pending n H N k D j` outside `veryWide n H m`. -/
def residual (n H N k D j m : ℕ) := pending n H N k D j \ veryWide n H m

/-- If `p ∈ residual n H N k D j m` and `s` is a set of eligible primes `ℓ > n` dividing the
discriminant of `L p`, then `log (modulus s) ≤ log (2 H) + 2 threshold H m`. -/
theorem support_bound {N k D j m : ℕ} (hp : p ∈ residual n H N k D j m)
    {s : Finset ℕ} (hs : ∀ ℓ ∈ s, eligible n ℓ ∧ n < ℓ ∧ (ℓ : ℤ) ∣ NumberField.discr (L p)) :
    Real.log (modulus s) ≤ Real.log (2 * (H : ℝ)) + 2 * threshold H m := by
  have he : p ∈ primitiveExceptions n H := by
    have ht := hp.1.1
    rw [tailSet] at ht
    split at ht
    · exact ht.1.1
    · exact ht.1
  by_contra! h
  have hw : W n p ≠ 0 := fun hz ↦ hp.1.2 (Or.inl ⟨he.1.1, hz⟩)
  exact hp.2 ⟨he.1.1, hw, s, h, fun ℓ hℓ ↦ ⟨(hs ℓ hℓ).1, (hs ℓ hℓ).2.1,
    strong_of_ramified he.1 he.2.2 (Nat.prime_iff_prime_int.mp (hs ℓ hℓ).1.1) (hs ℓ hℓ).2.2⟩⟩

/-- For `n ≥ 3` and `m ≥ 1`, if `residual n H N k D j m` has `O(H ^ (n - 1))` elements, then `E n H`
is `O(H ^ (n - 1))`. -/
theorem of_residual (n : ℕ) (hn : 3 ≤ n) (N k D j m : ℕ) (hm : 1 ≤ m)
    (hrem : (fun H ↦ ((residual n H N k D j m).ncard : ℝ)) =O[atTop]
      (fun H ↦ (H ^ (n - 1) : ℝ))) :
    (fun H ↦ (E n H : ℝ)) =O[atTop] (fun H ↦ (H ^ (n - 1) : ℝ)) := by
  apply of_pending n hn N k D j
  obtain ⟨A, hA⟩ := Asymptotics.isBigO_iff.mp (veryWide_isBigO hn hm)
  obtain ⟨B, hB⟩ := Asymptotics.isBigO_iff.mp hrem
  refine Asymptotics.isBigO_iff.mpr ⟨A + B, ?_⟩
  filter_upwards [hA, hB] with H ha hb
  have hf : (veryWide n H m ∪ residual n H N k D j m).Finite := by
    refine (box_finite n H).subset ?_
    rintro p (hp | hp)
    · exact hp.1
    · have ht := hp.1.1
      rw [tailSet] at ht
      split at ht
      · exact ht.1.1.1.1
      · exact ht.1.1.1
  have hs : pending n H N k D j ⊆ veryWide n H m ∪ residual n H N k D j m :=
    fun _ h ↦ or_iff_not_imp_left.mpr fun h' ↦ ⟨h, h'⟩
  have hu := (Set.ncard_le_ncard hs hf).trans (Set.ncard_union_le _ _)
  simp only [Real.norm_of_nonneg (Nat.cast_nonneg _)] at ha hb ⊢
  rw [add_mul]
  refine (Nat.cast_le.mpr hu).trans ?_
  rw [Nat.cast_add]
  exact add_le_add ha hb

end

end MathlibExt.NumberTheory.VanDerWaerdenConjecture.Internal
