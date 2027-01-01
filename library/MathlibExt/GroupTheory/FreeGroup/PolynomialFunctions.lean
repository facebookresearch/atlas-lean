/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.GroupTheory.FreeGroup.Reduce
public import Mathlib.LinearAlgebra.FreeModule.Basic
public import Mathlib.RingTheory.Finiteness.Defs
public import MathlibExt.GroupTheory.PolynomialFunctions
import Mathlib.Algebra.EuclideanDomain.Int
import Mathlib.Data.Set.Finite.List
import Mathlib.GroupTheory.SemidirectProduct
import Mathlib.LinearAlgebra.FreeModule.PID
import MathlibExt.GroupTheory.SL2ZFreeSubgroup

/-!
# Integer-valued polynomial functions on free groups

A polynomial function of degree less than `d` on a free group is zero if it vanishes on all
products of fewer than `d` generators. On a free group of finite rank these functions form a free
abelian group of finite rank. Two different elements of length at most `R` in the free group of
rank `n` are separated by a polynomial function of degree at most `(2 * n + 1) * R`.
-/

namespace FreeGroup

open MathlibExt.GroupTheory.PolynomialFunctions Polynomial Matrix

section Values

variable {α : Type*}

-- A function which is invariant under right multiplication by the generators is constant.
private theorem eq_of_forall_mul_of {g : FreeGroup α → ℤ} (h : ∀ i w, g (w * of i) = g w)
    (w : FreeGroup α) : g w = g 1 := by
  have key : ∀ w v : FreeGroup α, g (v * w) = g v := by
    intro w
    induction w using FreeGroup.induction_on with
    | one => intro v; rw [mul_one]
    | of i => exact h i
    | inv_of i _ =>
      intro v
      have := h i (v * (of i)⁻¹)
      rw [inv_mul_cancel_right] at this
      exact this.symm
    | mul x y hx hy => intro v; rw [← mul_assoc, hy, hx]
  rw [← key w 1, one_mul]

/-- **A polynomial function on a free group that vanishes on short positive words is zero.** Let
$F$ be the free group on a set $A$, finite or infinite, and let $g : F \to \mathbb{Z}$ be a
polynomial function of degree less than $d$: all its $d$-fold differences vanish, where the
difference in the direction $h \in F$ is $w \mapsto g(wh) - g(w)$. If $g(a_1 \cdots a_k) = 0$ for
all $k < d$ and all generators $a_1, \dots, a_k \in A$, where the empty product is $1$, then
$g = 0$. -/
public theorem eq_zero_of_mem_polyLT {d : ℕ} {g : FreeGroup α → ℤ}
    (hg : g ∈ polyLT (FreeGroup α) d)
    (h : ∀ l : List α, l.length < d → g (l.map of).prod = 0) : g = 0 := by
  induction d generalizing g with
  | zero => exact mem_polyLT_zero.mp hg
  | succ d ih =>
    have hd : ∀ i, (fun w => g (w * of i) - g w) = 0 := by
      intro i
      refine ih (hg (of i)) fun l hl => ?_
      have hl' : (l.map of).prod * of i = ((l ++ [i]).map of).prod := by simp
      change g ((l.map of).prod * of i) - g (l.map of).prod = 0
      rw [hl', h _ (by simp; omega), h _ (by omega), sub_zero]
    ext w
    rw [eq_of_forall_mul_of (fun i w => sub_eq_zero.mp (congrFun (hd i) w)) w]
    exact h [] (Nat.succ_pos d)

-- Evaluation of polynomial functions of degree less than `d` on products of fewer than `d`
-- generators.
private def evalShort (α : Type*) (d : ℕ) :
    polyLT (FreeGroup α) d →ₗ[ℤ] ({l : List α // l.length < d} → ℤ) where
  toFun g l := g.1 (l.1.map of).prod
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private theorem evalShort_injective (α : Type*) (d : ℕ) :
    Function.Injective (evalShort α d) := by
  rw [injective_iff_map_eq_zero]
  intro g hg
  exact Subtype.ext (eq_zero_of_mem_polyLT g.2 fun l hl => congrFun hg ⟨l, hl⟩)

/-- **The polynomial functions of bounded degree on a free group of finite rank form a finitely
generated group.** Let $F$ be the free group on a finite set and let $d$ be a natural number. Under
pointwise addition, the polynomial functions $g : F \to \mathbb{Z}$ of degree less than $d$ form a
finitely generated abelian group. These are the functions whose $d$-fold differences all vanish,
where the difference in the direction $h \in F$ is $w \mapsto g(wh) - g(w)$. -/
public instance instFinitePolyLT (α : Type*) [Finite α] (d : ℕ) :
    Module.Finite ℤ (polyLT (FreeGroup α) d) :=
  have : Finite {l : List α // l.length < d} := (List.finite_length_lt α d).to_subtype
  Module.Finite.of_injective (evalShort α d) (evalShort_injective α d)

/-- **The polynomial functions of bounded degree on a free group of finite rank form a free abelian
group.** Let $F$ be the free group on a finite set and let $d$ be a natural number. Under pointwise
addition, the polynomial functions $g : F \to \mathbb{Z}$ of degree less than $d$ form a free
abelian group. These are the functions whose $d$-fold differences all vanish, where the difference
in the direction $h \in F$ is $w \mapsto g(wh) - g(w)$. -/
public instance instFreePolyLT (α : Type*) [Finite α] (d : ℕ) :
    Module.Free ℤ (polyLT (FreeGroup α) d) := by
  have : Module.IsTorsionFree ℤ (polyLT (FreeGroup α) d) :=
    (evalShort_injective α d).moduleIsTorsionFree _ fun c x => map_smul (evalShort α d) c x
  infer_instance

end Values

section Coefficients

variable {G : Type*} [Group G] {k : ℕ}

private abbrev PolyMatrix (k : ℕ) := Matrix (Fin k) (Fin k) ℤ[X]

-- Coefficients of a representation which is trivial modulo `X` are polynomial functions.
private theorem coeff_mem_polyLT (ρ : G →* PolyMatrix k)
    (hρ : ∀ h i j, (ρ h i j).coeff 0 = (1 : Matrix (Fin k) (Fin k) ℤ) i j) (d : ℕ) :
    ∀ i j, (fun w => (ρ w i j).coeff d) ∈ polyLT G (d + 1) := by
  induction d using Nat.strong_induction_on with
  | _ d ih =>
    intro i j h
    have hz : ∀ a b, ((ρ h - 1) a b).coeff 0 = 0 := by
      intro a b
      rw [Matrix.sub_apply, coeff_sub, hρ, Matrix.one_apply, Matrix.one_apply]
      split_ifs <;> simp
    have hd : (fun w => (ρ (w * h) i j).coeff d - (ρ w i j).coeff d) =
        ∑ a : Fin k, ∑ e ∈ Finset.range d,
          ((ρ h - 1) a j).coeff (d - e) • fun w => (ρ w i a).coeff e := by
      ext w
      have h1 : ρ (w * h) i j - ρ w i j = ∑ a, ρ w i a * (ρ h - 1) a j := by
        rw [_root_.map_mul, ← Matrix.mul_apply, mul_sub, mul_one, Matrix.sub_apply]
      rw [← coeff_sub, h1, finsetSum_coeff, Finset.sum_apply]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_range_succ,
        Nat.sub_self, hz, mul_zero, add_zero, Finset.sum_apply]
      refine Finset.sum_congr rfl fun e _ => ?_
      rw [Pi.smul_apply, smul_eq_mul, mul_comm]
    rw [hd]
    refine Submodule.sum_mem _ fun a _ => Submodule.sum_mem _ fun e he => ?_
    refine Submodule.smul_mem _ _ (polyLT_mono ?_ (ih e (Finset.mem_range.mp he) i a))
    exact Finset.mem_range.mp he

end Coefficients

section Shears

private noncomputable def shear (i : Fin 2) (c : ℤ[X]) : PolyMatrix 2 :=
  match i with
  | 0 => !![1, c; 0, 1]
  | 1 => !![1, 0; c, 1]

private theorem shear_mul (i : Fin 2) (c d : ℤ[X]) : shear i c * shear i d = shear i (c + d) := by
  fin_cases i <;> simp [shear, add_comm]

private theorem shear_zero (i : Fin 2) : shear i 0 = 1 := by
  fin_cases i <;> simp [shear, Matrix.one_fin_two]

private noncomputable def shearUnit (i : Fin 2) : (PolyMatrix 2)ˣ where
  val := shear i X
  inv := shear i (-X)
  val_inv := by rw [shear_mul, add_neg_cancel, shear_zero]
  inv_val := by rw [shear_mul, neg_add_cancel, shear_zero]

private noncomputable def rep : FreeGroup (Fin 2) →* PolyMatrix 2 :=
  (Units.coeHom (PolyMatrix 2)).comp (FreeGroup.lift shearUnit)

private theorem rep_of (i : Fin 2) : rep (of i) = shear i X := by simp [rep, shearUnit]

private theorem rep_inv_of (i : Fin 2) : rep (of i)⁻¹ = shear i (-X) := by
  simp [rep, shearUnit]

-- The property used to control the entries of the representation on words of length `l`.
private def Good (l : ℕ) (A : PolyMatrix 2) : Prop :=
  (∀ i j, (A i j).coeff 0 = (1 : Matrix (Fin 2) (Fin 2) ℤ) i j) ∧ ∀ i j, (A i j).natDegree ≤ l

private theorem good_mul {l l' : ℕ} {A B : PolyMatrix 2} (hA : Good l A) (hB : Good l' B) :
    Good (l + l') (A * B) := by
  refine ⟨fun i j => ?_, fun i j => ?_⟩
  · have : (1 : Matrix (Fin 2) (Fin 2) ℤ) i j =
        ((1 : Matrix (Fin 2) (Fin 2) ℤ) * (1 : Matrix (Fin 2) (Fin 2) ℤ)) i j := by
      rw [mul_one]
    rw [this, Matrix.mul_apply, Matrix.mul_apply, finsetSum_coeff]
    exact Finset.sum_congr rfl fun a _ => by rw [mul_coeff_zero, hA.1, hB.1]
  · rw [Matrix.mul_apply]
    refine natDegree_sum_le_of_forall_le _ _ fun a _ => ?_
    exact natDegree_mul_le.trans (add_le_add (hA.2 _ _) (hB.2 _ _))

private theorem good_shear (i : Fin 2) {c : ℤ[X]} (h0 : c.coeff 0 = 0) (h1 : c.natDegree ≤ 1) :
    Good 1 (shear i c) := by
  constructor
  · intro a b
    fin_cases i <;> fin_cases a <;> fin_cases b <;> simp [shear, h0]
  · intro a b
    fin_cases i <;> fin_cases a <;> fin_cases b <;> simp [shear, h1]

private theorem good_rep (l : List (Fin 2 × Bool)) : Good l.length (rep (mk l)) := by
  induction l with
  | nil =>
    rw [← one_eq_mk, _root_.map_one]
    refine ⟨fun i j => ?_, fun i j => ?_⟩
    · rw [Matrix.one_apply, Matrix.one_apply]; split_ifs <;> simp
    · rw [Matrix.one_apply]; split_ifs <;> simp
  | cons x l ih =>
    obtain ⟨a, b⟩ := x
    have hx : (mk ((a, b) :: l) : FreeGroup (Fin 2)) = mk [(a, b)] * mk l := by rw [mul_mk]; rfl
    rw [hx, _root_.map_mul, List.length_cons, add_comm]
    refine good_mul ?_ ih
    cases b with
    | true =>
      have : (mk [(a, true)] : FreeGroup (Fin 2)) = of a := rfl
      rw [this, rep_of]
      exact good_shear a (by simp) (by simp)
    | false =>
      have : (mk [(a, false)] : FreeGroup (Fin 2)) = (of a)⁻¹ := rfl
      rw [this, rep_inv_of]
      exact good_shear a (by simp) (by simp)

-- Specialising `X` to `2` gives the two standard shears, so the representation is faithful.
private theorem rep_injective : Function.Injective rep := by
  have key : ((Polynomial.evalRingHom (2 : ℤ)).mapMatrix.toMonoidHom : PolyMatrix 2 →* _).comp rep =
      (Matrix.SpecialLinearGroup.coeMonoidHom (ι := Fin 2) (R := ℤ)).comp
        MathlibExt.GroupTheory.SL2ZFreeSubgroup.shearMap := by
    apply FreeGroup.ext_hom
    intro i
    rw [MonoidHom.comp_apply, MonoidHom.comp_apply, rep_of,
      MathlibExt.GroupTheory.SL2ZFreeSubgroup.shearMap_of]
    ext a b
    fin_cases i <;> fin_cases a <;> fin_cases b <;>
      simp [shear, MathlibExt.GroupTheory.SL2ZFreeSubgroup.generators,
        Matrix.SpecialLinearGroup.transvection_coe]
  intro x y h
  apply MathlibExt.GroupTheory.SL2ZFreeSubgroup.shearMap_injective
  apply Subtype.ext
  have hx := DFunLike.congr_fun key x
  have hy := DFunLike.congr_fun key y
  rw [MonoidHom.comp_apply, MonoidHom.comp_apply] at hx hy
  rw [h, hy] at hx
  exact hx.symm

end Shears

section Embedding

-- The conjugates `a ^ i * b * a⁻¹ ^ i` in the free group on `a` and `b`.
private def conjWord (i : ℕ) : FreeGroup (Fin 2) := of 0 ^ i * of 1 * (of 0)⁻¹ ^ i

private def embed (n : ℕ) : FreeGroup (Fin n) →* FreeGroup (Fin 2) :=
  FreeGroup.lift fun i => conjWord i

private theorem norm_embed_le {n : ℕ} (l : List (Fin n × Bool)) :
    (embed n (mk l)).norm ≤ (2 * n + 1) * l.length := by
  have hw : ∀ i : Fin n, (conjWord i).norm ≤ 2 * n + 1 := by
    intro i
    have h1 := norm_mul_le (of (0 : Fin 2) ^ (i : ℕ) * of 1) ((of 0)⁻¹ ^ (i : ℕ))
    have h2 := norm_mul_le (of (0 : Fin 2) ^ (i : ℕ)) (of 1)
    rw [inv_pow, norm_inv_eq] at h1
    rw [norm_of_pow, norm_of] at h2
    rw [norm_of_pow] at h1
    have h3 := i.isLt
    rw [conjWord, inv_pow]
    omega
  induction l with
  | nil => simp [← one_eq_mk]
  | cons x l ih =>
    obtain ⟨a, b⟩ := x
    have hx : (mk ((a, b) :: l) : FreeGroup (Fin n)) = mk [(a, b)] * mk l := by rw [mul_mk]; rfl
    have hl : (embed n (mk [(a, b)])).norm ≤ 2 * n + 1 := by
      cases b with
      | true =>
        have : (mk [(a, true)] : FreeGroup (Fin n)) = of a := rfl
        rw [this, embed, lift_apply_of]; exact hw a
      | false =>
        have : (mk [(a, false)] : FreeGroup (Fin n)) = (of a)⁻¹ := rfl
        rw [this, _root_.map_inv, norm_inv_eq, embed, lift_apply_of]; exact hw a
    rw [hx, _root_.map_mul, List.length_cons, Nat.mul_succ]
    have := norm_mul_le (embed n (mk [(a, b)])) (embed n (mk l))
    omega

private def shiftHom : Multiplicative ℤ →* MulAut (FreeGroup ℤ) :=
  zpowersHom _ (freeGroupCongr (Equiv.addRight (1 : ℤ)))

-- Conjugates of the second generator become free generators in a semidirect product.
private def detect : FreeGroup (Fin 2) →* FreeGroup ℤ ⋊[shiftHom] Multiplicative ℤ :=
  FreeGroup.lift ![SemidirectProduct.inr (Multiplicative.ofAdd 1), SemidirectProduct.inl (of 0)]

private theorem detect_conjWord (i : ℕ) :
    detect (conjWord i) = SemidirectProduct.inl (of (i : ℤ)) := by
  induction i with
  | zero => simp [conjWord, detect]
  | succ i ih =>
    have : conjWord (i + 1) = of 0 * conjWord i * (of 0)⁻¹ := by
      rw [conjWord, conjWord, pow_succ', pow_succ]; group
    rw [this, _root_.map_mul, _root_.map_mul, ih, _root_.map_inv]
    have h0 : detect (of 0) = SemidirectProduct.inr (Multiplicative.ofAdd 1) := by simp [detect]
    rw [h0, ← _root_.map_inv, ← SemidirectProduct.inl_aut]
    simp [shiftHom]

private theorem embed_injective (n : ℕ) : Function.Injective (embed n) := by
  have h : detect.comp (embed n) = (SemidirectProduct.inl).comp
      (FreeGroup.map fun i : Fin n => ((i : ℕ) : ℤ)) := by
    apply FreeGroup.ext_hom
    intro i
    simp [embed, detect_conjWord]
  have hinj : Function.Injective (detect.comp (embed n)) := by
    rw [h]
    refine SemidirectProduct.inl_injective.comp (FreeGroup.map_injective ?_)
    intro i j hij
    exact Fin.ext (Int.ofNat_injective hij)
  exact Function.Injective.of_comp hinj

/-- **Polynomial functions of bounded degree separate short elements of a free group.** Let $F_n$ be
the free group on $n$ generators, and let $u \neq v$ be elements of $F_n$ whose reduced words have
length at most $R$. (There are none if $n = 0$ or $R = 0$.) Then there is a polynomial function
$g : F_n \to \mathbb{Z}$ of degree at most $D = (2n + 1)R$ with $g(u) \neq g(v)$. Degree at most $D$
means that all $(D + 1)$-fold differences of $g$ vanish, where the difference in the direction
$h \in F_n$ is $w \mapsto g(wh) - g(w)$. -/
public theorem exists_polyLT_ne {n R : ℕ} {u v : FreeGroup (Fin n)} (hu : u.norm ≤ R)
    (hv : v.norm ≤ R) (huv : u ≠ v) :
    ∃ g ∈ polyLT (FreeGroup (Fin n)) ((2 * n + 1) * R + 1), g u ≠ g v := by
  have hne : rep (embed n u) ≠ rep (embed n v) := fun h =>
    huv (embed_injective n (rep_injective h))
  obtain ⟨i, j, hij⟩ : ∃ i j, rep (embed n u) i j ≠ rep (embed n v) i j := by
    by_contra! h
    exact hne (Matrix.ext h)
  obtain ⟨d, hd⟩ : ∃ d, (rep (embed n u) i j).coeff d ≠ (rep (embed n v) i j).coeff d := by
    by_contra! h
    exact hij (AddMonoidAlgebra.ext (Finsupp.ext h))
  have hdeg : ∀ w : FreeGroup (Fin n), w.norm ≤ R →
      (rep (embed n w) i j).natDegree ≤ (2 * n + 1) * R := by
    intro w hw
    have h1 := (good_rep (embed n w).toWord).2 i j
    rw [mk_toWord] at h1
    have h2 := norm_embed_le w.toWord
    rw [mk_toWord] at h2
    exact h1.trans (h2.trans (Nat.mul_le_mul_left _ hw))
  have hdR : d ≤ (2 * n + 1) * R := by
    by_contra! hc
    exact hd ((coeff_eq_zero_of_natDegree_lt ((hdeg u hu).trans_lt hc)).trans
      (coeff_eq_zero_of_natDegree_lt ((hdeg v hv).trans_lt hc)).symm)
  have hmem := coeff_mem_polyLT rep (fun h i j => by
    have := (good_rep h.toWord).1 i j
    rwa [mk_toWord] at this) d i j
  exact ⟨_, polyLT_mono (Nat.succ_le_succ hdR) (comp_mem_polyLT (embed n) hmem), hd⟩

end Embedding

end FreeGroup
