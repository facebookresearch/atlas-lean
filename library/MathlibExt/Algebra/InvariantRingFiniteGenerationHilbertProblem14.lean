/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.Algebra.CharZero.Infinite
import Mathlib.Algebra.MvPolynomial.Division
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.RingTheory.MvPolynomial.Tower
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring

/-!
# Finite generation of rings of invariants (Hilbert's fourteenth problem)

Hilbert's fourteenth problem, in the form of the UnsolvedMath record HIL-014: is the ring of
invariants of a linear algebraic group acting on a polynomial ring always finitely generated?
`invariantRingsFinitelyGenerated_refuted` proves that it is not.

Source: D. Hilbert, Mathematical problems (Paris, 1900), Bull. Amer. Math. Soc. 8 (1902), 437-479,
Problem 14, as stated in the UnsolvedMath record HIL-014. UnsolvedMath record UM-00000088
(`HIL-014`), dataset ulamai/UnsolvedMath v1.8.0, CC BY 4.0.

The ground field is `ℂ`. A linear algebraic group acting linearly on `ℂ[x₀, …, x_{n-1}]` is
represented by its image in `GL_n(ℂ)`, a Zariski closed subgroup (`IsAlgebraic`: the invertible
matrices whose entries satisfy a family of polynomial equations); its invariants are the invariants
of the representation. The group acts by linear substitutions, `f(x) ↦ f(g x)`; the convention
`f(g⁻¹ x)` has the same invariants. Finitely generated means generated as a `ℂ`-algebra by finitely
many invariants. Over a finite field the statement would differ: the group of rational points of a
unipotent group is then finite, with finitely generated invariants, which is why the target fixes
`ℂ`.
-/

@[expose] public section

namespace MathlibExt.Algebra.InvariantRingFiniteGenerationHilbertProblem14Wanted

section LinearSubstitution

open MvPolynomial

/-- The linear change of variables `xᵢ ↦ ∑ⱼ gᵢⱼ xⱼ` of `ℂ[x₀, …, x_{n-1}]` given by an invertible
matrix `g`, so that `(linearSubst g f)(x) = f(g x)`. -/
noncomputable def linearSubst {n : ℕ} (g : GL (Fin n) ℂ) :
    MvPolynomial (Fin n) ℂ →ₐ[ℂ] MvPolynomial (Fin n) ℂ :=
  aeval fun i => ∑ j, C ((g : Matrix (Fin n) (Fin n) ℂ) i j) * X j

/-- `f` is invariant under every element of `G`. -/
def IsInvariant {n : ℕ} (G : Subgroup (GL (Fin n) ℂ)) (f : MvPolynomial (Fin n) ℂ) : Prop :=
  ∀ g ∈ G, linearSubst g f = f

/-- `G` is a linear algebraic group: a Zariski closed subgroup of `GL_n(ℂ)`, the set of invertible
matrices whose entries satisfy some family of polynomial equations. -/
def IsAlgebraic {n : ℕ} (G : Subgroup (GL (Fin n) ℂ)) : Prop :=
  ∃ S : Set (MvPolynomial (Fin n × Fin n) ℂ), ∀ g : GL (Fin n) ℂ,
    g ∈ G ↔ ∀ p ∈ S, eval (fun ij => (g : Matrix (Fin n) (Fin n) ℂ) ij.1 ij.2) p = 0

/-- The ring of invariants of `G` is a finitely generated `ℂ`-algebra: finitely many invariants
generate every invariant. -/
def InvariantsFG {n : ℕ} (G : Subgroup (GL (Fin n) ℂ)) : Prop :=
  ∃ s : Finset (MvPolynomial (Fin n) ℂ), (∀ f ∈ s, IsInvariant G f) ∧
    ∀ f, IsInvariant G f → f ∈ Algebra.adjoin ℂ (s : Set (MvPolynomial (Fin n) ℂ))

/-- Hilbert's fourteenth problem for linear actions: the ring of invariants of every linear
algebraic group `G ≤ GL_n(ℂ)` acting on `ℂ[x₀, …, x_{n-1}]` by linear substitutions is finitely
generated. -/
def invariantRingsFinitelyGenerated : Prop :=
  ∀ (n : ℕ) (G : Subgroup (GL (Fin n) ℂ)), IsAlgebraic G → InvariantsFG G

/-! ### Groups defined by their invariants -/

private theorem linearSubst_one {n : ℕ} (f : MvPolynomial (Fin n) ℂ) : linearSubst 1 f = f := by
  have h : linearSubst (1 : GL (Fin n) ℂ) = AlgHom.id ℂ _ := by
    ext i : 1
    simp [linearSubst, Matrix.one_apply]
  rw [h, AlgHom.id_apply]

private theorem linearSubst_mul {n : ℕ} (g h : GL (Fin n) ℂ) (f : MvPolynomial (Fin n) ℂ) :
    linearSubst (g * h) f = linearSubst h (linearSubst g f) := by
  suffices H : linearSubst (g * h) = (linearSubst h).comp (linearSubst g) by
    rw [H, AlgHom.comp_apply]
  ext i : 1
  simp only [linearSubst, aeval_X, AlgHom.comp_apply, map_sum, map_mul, algHom_C, algebraMap_eq,
    Units.val_mul, Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by ring

/-- The group of all invertible matrices that fix every polynomial fixed by all members of `T`. -/
private def fixator {n : ℕ} (T : Set (GL (Fin n) ℂ)) : Subgroup (GL (Fin n) ℂ) where
  carrier := {g | ∀ f, (∀ t ∈ T, linearSubst t f = f) → linearSubst g f = f}
  one_mem' f _ := linearSubst_one f
  mul_mem' {g h} hg hh f hf := by rw [linearSubst_mul, hg f hf, hh f hf]
  inv_mem' {g} hg f hf := by
    conv_lhs => rw [← hg f hf]
    rw [← linearSubst_mul, mul_inv_cancel, linearSubst_one]

private theorem isInvariant_fixator_iff {n : ℕ} (T : Set (GL (Fin n) ℂ))
    (f : MvPolynomial (Fin n) ℂ) :
    IsInvariant (fixator T) f ↔ ∀ t ∈ T, linearSubst t f = f :=
  ⟨fun h t ht => h t fun _ hf => hf t ht, fun h _ hg => hg f h⟩

private theorem isAlgebraic_fixator {n : ℕ} (T : Set (GL (Fin n) ℂ)) : IsAlgebraic (fixator T) := by
  let Φ : MvPolynomial (Fin n) ℂ →ₐ[ℂ] MvPolynomial (Fin n) (MvPolynomial (Fin n × Fin n) ℂ) :=
    aeval fun i => ∑ j, C (X (i, j)) * X j
  have hΦ (g : GL (Fin n) ℂ) (f : MvPolynomial (Fin n) ℂ) :
      map (eval fun ij : Fin n × Fin n => (g : Matrix (Fin n) (Fin n) ℂ) ij.1 ij.2) (Φ f) =
        linearSubst g f := by
    induction f using MvPolynomial.induction_on with
    | C a => simp [Φ, linearSubst, MvPolynomial.algebraMap_apply]
    | add p q hp hq => rw [map_add, map_add, map_add, hp, hq]
    | mul_X p i hp => rw [map_mul, map_mul, map_mul, hp]; simp [Φ, linearSubst]
  refine ⟨{p | ∃ f, (∀ t ∈ T, linearSubst t f = f) ∧ ∃ m, p = (Φ f).coeff m - C (f.coeff m)},
    fun g => ⟨?_, fun h f hf => ?_⟩⟩
  · rintro hg _ ⟨f, hf, m, rfl⟩
    rw [map_sub, eval_C, ← coeff_map, hΦ, hg f hf, sub_self]
  · ext m
    have := h _ ⟨f, hf, m, rfl⟩
    rwa [map_sub, eval_C, ← coeff_map, hΦ, sub_eq_zero] at this

end LinearSubstitution

/-! ### Nine points on a cuspidal cubic -/

/-- The nine parameters `5, 6, …, 13`. -/
private noncomputable def node (i : Fin 9) : ℂ := ((i + 5 : ℕ) : ℂ)

private theorem node_injective : Function.Injective node := fun i j h => by
  have : (i : ℕ) + 5 = j + 5 := Nat.cast_injective h
  exact Fin.ext (by omega)

/-- The exponents `0, 1, 3` of the coordinates of the point `(1 : a : a ^ 3)`. -/
private def expo : Fin 3 → ℕ := ![0, 1, 3]

section Univariate

open Polynomial

/-- The polynomial `(X - 5)(X - 6)⋯(X - 13)`. -/
private noncomputable def nodal : ℂ[X] := ∏ i, (X - C (node i))

/-- `p` has degree at most `3 * d` and, if `d` is positive, no term of degree `3 * d - 1`. -/
private def IsCuspidal (d : ℕ) (p : ℂ[X]) : Prop :=
  ∀ j, p.coeff j ≠ 0 → ∃ u, u ≠ 1 ∧ j + u = 3 * d

private theorem isCuspidal_zero (d : ℕ) : IsCuspidal d 0 := fun j hj => absurd (coeff_zero j) hj

private theorem isCuspidal_C (c : ℂ) : IsCuspidal 0 (C c) := fun j hj => by
  rw [coeff_C] at hj
  exact ⟨0, zero_ne_one, by split_ifs at hj with h <;> simp_all⟩

private theorem IsCuspidal.add {d : ℕ} {p q : ℂ[X]} (hp : IsCuspidal d p) (hq : IsCuspidal d q) :
    IsCuspidal d (p + q) := fun j hj => by
  by_cases h : p.coeff j = 0
  · exact hq j (by simpa [h] using hj)
  · exact hp j h

private theorem IsCuspidal.sum {ι : Type*} {d : ℕ} (s : Finset ι) (p : ι → ℂ[X])
    (hp : ∀ i ∈ s, IsCuspidal d (p i)) : IsCuspidal d (∑ i ∈ s, p i) :=
  Finset.sum_induction p (IsCuspidal d) (fun _ _ => IsCuspidal.add) (isCuspidal_zero d) hp

private theorem IsCuspidal.mul {d e : ℕ} {p q : ℂ[X]} (hp : IsCuspidal d p)
    (hq : IsCuspidal e q) : IsCuspidal (d + e) (p * q) := fun j hj => by
  rw [coeff_mul] at hj
  obtain ⟨⟨a, b⟩, hab, h⟩ := Finset.exists_ne_zero_of_sum_ne_zero hj
  obtain ⟨u, hu, hu'⟩ := hp a (left_ne_zero_of_mul h)
  obtain ⟨v, hv, hv'⟩ := hq b (right_ne_zero_of_mul h)
  replace hab : a + b = j := by simpa using hab
  exact ⟨u + v, by omega, by omega⟩

private theorem natDegree_le_of_isCuspidal {d : ℕ} {p : ℂ[X]} (hp : IsCuspidal d p) :
    p.natDegree ≤ 3 * d := by
  by_cases h : p = 0
  · simp [h]
  · obtain ⟨u, -, hu⟩ := hp p.natDegree (by simpa using h)
    omega

/-- If `nodal ^ d * p` is the product of `∏ᵢ (X - aᵢ) ^ nᵢ`, over the nine parameters `aᵢ`, and a
polynomial `r` with `IsCuspidal d r`, where `d ≠ 0` and `∑ᵢ nᵢ ≤ 6 * d`, then `p = 0`. -/
private theorem eq_zero_of_nodal_pow_mul_eq {d : ℕ} (hd : d ≠ 0) (n : Fin 9 → ℕ)
    (hn : ∑ i, n i ≤ 6 * d) {p r : ℂ[X]} (hr : IsCuspidal d r)
    (h : nodal ^ d * p = (∏ i, (X - C (node i)) ^ n i) * r) : p = 0 := by
  by_contra hp
  have hnod : nodal.Monic := monic_prod_of_monic _ _ fun i _ => monic_X_sub_C _
  have hnod' : nodal.natDegree = 9 := by
    rw [nodal, natDegree_prod_of_monic _ _ fun i _ => monic_X_sub_C _]
    simp
  have hprod : (∏ i, (X - C (node i)) ^ n i).Monic :=
    monic_prod_of_monic _ _ fun i _ => (monic_X_sub_C _).pow _
  have hprod' : (∏ i, (X - C (node i)) ^ n i).natDegree = ∑ i, n i := by
    rw [natDegree_prod_of_monic _ _ fun i _ => (monic_X_sub_C _).pow _]
    simp
  have hr0 : r ≠ 0 := by
    rintro rfl
    rw [mul_zero] at h
    exact mul_ne_zero (pow_ne_zero _ hnod.ne_zero) hp h
  have hdeg := congrArg natDegree h
  rw [natDegree_mul (pow_ne_zero _ hnod.ne_zero) hp, natDegree_mul hprod.ne_zero hr0, hprod',
    hnod.natDegree_pow, hnod'] at hdeg
  have hr' := natDegree_le_of_isCuspidal hr
  have hsum : ∑ i, n i = 6 * d := by omega
  have hrd : r.natDegree = 3 * d := by omega
  obtain ⟨c, rfl⟩ : ∃ c, p = C c := ⟨_, eq_C_of_natDegree_eq_zero (by omega)⟩
  have hc : c ≠ 0 := by rintro rfl; simp at hp
  have hlead := congrArg leadingCoeff h
  rw [leadingCoeff_mul, leadingCoeff_mul, (hnod.pow d).leadingCoeff, hprod.leadingCoeff, one_mul,
    one_mul, leadingCoeff_C] at hlead
  -- after division by `c` both sides are monic: compare the coefficients after the leading ones
  have hr'm : (C c⁻¹ * r).Monic := by
    rw [Monic, leadingCoeff_mul, leadingCoeff_C, ← hlead, inv_mul_cancel₀ hc]
  have h' : nodal ^ d = (∏ i, (X - C (node i)) ^ n i) * (C c⁻¹ * r) := by
    rw [mul_left_comm, ← h, mul_left_comm, ← C_mul, inv_mul_cancel₀ hc, C_1, mul_one]
  have hr'n : (C c⁻¹ * r).nextCoeff = 0 := by
    rw [nextCoeff_C_mul, nextCoeff_of_natDegree_pos (by omega), hrd]
    by_contra hne
    obtain ⟨u, hu, hu'⟩ := hr _ (right_ne_zero_of_mul hne)
    omega
  have hnext := congrArg nextCoeff h'
  rw [hnod.nextCoeff_pow, hprod.nextCoeff_mul hr'm, hr'n, add_zero,
    Monic.nextCoeff_prod _ _ fun i _ => (monic_X_sub_C _).pow _, nodal,
    prod_X_sub_C_nextCoeff] at hnext
  simp only [(monic_X_sub_C _).nextCoeff_pow, nextCoeff_X_sub_C, nsmul_eq_mul, mul_neg,
    Finset.sum_neg_distrib, neg_inj] at hnext
  have hnat : d * ∑ i : Fin 9, ((i : ℕ) + 5) = ∑ i : Fin 9, n i * ((i : ℕ) + 5) := by
    have : ((d * ∑ i : Fin 9, ((i : ℕ) + 5) : ℕ) : ℂ) =
        ((∑ i : Fin 9, n i * ((i : ℕ) + 5) : ℕ) : ℂ) := by
      simpa [node] using hnext
    exact_mod_cast this
  have hle : ∑ i : Fin 9, n i * ((i : ℕ) + 5) ≤ ∑ i : Fin 9, n i * 13 :=
    Finset.sum_le_sum fun i _ => Nat.mul_le_mul_left _ (by omega)
  rw [← Finset.sum_mul, hsum, ← hnat, show ∑ i : Fin 9, ((i : ℕ) + 5) = 81 by decide] at hle
  omega

/-- The weights of Lagrange interpolation at the nine parameters. -/
private noncomputable def weight (i : Fin 9) : ℂ := Lagrange.nodalWeight Finset.univ node i

private theorem sum_weight_mul (k : Fin 3) :
    ∑ i, C (node i ^ expo k) * (C (weight i) * ∏ l ∈ Finset.univ.erase i, (X - C (node l))) =
      X ^ expo k := by
  have hk : ((X : ℂ[X]) ^ expo k).degree < (Finset.univ : Finset (Fin 9)).card := by
    rw [degree_X_pow]
    fin_cases k <;> decide
  rw [Lagrange.eq_interpolate (v := node) node_injective.injOn hk, Lagrange.interpolate_apply]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [Lagrange.basis_eq_prod_sub_inv_mul_nodal_div hi, ← Lagrange.nodal_erase_eq_nodal_div hi,
    Lagrange.nodal_eq, eval_pow, eval_X, weight]

/-- The polynomial `b X ^ 3 + c X + d`. -/
private noncomputable def cubic (b c d : ℂ) : ℂ[X] := C b * X ^ 3 + C c * X + C d

/-- Coefficients that write `(1, X, X ^ 3)` as a combination of the nine vectors `(1, a, a ^ 3)`.
Only those of the vectors with `a = 5, 6, 7` are nonzero. -/
private noncomputable def coord : Fin 9 → ℂ[X] :=
  ![cubic (1 / 36) (-127 / 36) (546 / 36), cubic (-1 / 18) (109 / 18) (-420 / 18),
    cubic (1 / 36) (-91 / 36) (330 / 36), cubic 0 0 0, cubic 0 0 0, cubic 0 0 0, cubic 0 0 0,
    cubic 0 0 0, cubic 0 0 0]

private theorem isCuspidal_coord (i : Fin 9) : IsCuspidal 1 (coord i) := by
  have h (b c d : ℂ) : IsCuspidal 1 (cubic b c d) := fun j hj => by
    have : j = 0 ∨ j = 1 ∨ j = 3 := by
      by_contra! h
      apply hj
      simp [cubic, coeff_X, coeff_C, coeff_X_pow, h.1, h.2.1.symm, h.2.2]
    rcases this with rfl | rfl | rfl
    · exact ⟨3, by decide, rfl⟩
    · exact ⟨2, by decide, rfl⟩
    · exact ⟨0, by decide, rfl⟩
  fin_cases i <;> exact h _ _ _

private theorem sum_coord_mul (a : ℂ) (k : Fin 3) :
    ∑ i, (coord i).eval a * node i ^ expo k = a ^ expo k := by
  fin_cases k <;> simp [Fin.sum_univ_succ, coord, cubic, expo, node] <;> ring

end Univariate

open MvPolynomial

/-! ### Shears and their invariants

The variables `Sum.inl i` and `Sum.inr i` of `MvPolynomial (Fin 9 ⊕ Fin 9) ℂ` are written `xᵢ` and
`yᵢ`. -/

/-- The shear `xᵢ ↦ xᵢ`, `yᵢ ↦ yᵢ + tᵢ xᵢ`. -/
private noncomputable def shear (t : Fin 9 → ℂ) :
    MvPolynomial (Fin 9 ⊕ Fin 9) ℂ →ₐ[ℂ] MvPolynomial (Fin 9 ⊕ Fin 9) ℂ :=
  aeval (Sum.elim (fun i => X (.inl i)) fun i => X (.inr i) + C (t i) * X (.inl i))

/-- `t` is a linear relation between the nine vectors `(1, a, a ^ 3)`. -/
private def IsRelation (t : Fin 9 → ℂ) : Prop := ∀ k, ∑ i, t i * node i ^ expo k = 0

/-- `f` is fixed by the shears along all linear relations between the nine vectors. -/
private def IsShearInvariant (f : MvPolynomial (Fin 9 ⊕ Fin 9) ℂ) : Prop :=
  ∀ t, IsRelation t → shear t f = f

/-- The substitution `xᵢ ↦ uᵢ λᵢ`, `yᵢ ↦ vᵢ λᵢ μ`, where `λᵢ` is the variable `some i` and `μ` is
the variable `none`. -/
private noncomputable def substHom (u v : Fin 9 → Polynomial ℂ) :
    MvPolynomial (Fin 9 ⊕ Fin 9) ℂ →ₐ[ℂ] MvPolynomial (Option (Fin 9)) (Polynomial ℂ) :=
  aeval (Sum.elim (fun i => C (u i) * X (some i)) fun i => C (v i) * X (some i) * X none)

private theorem substHom_C (u v : Fin 9 → Polynomial ℂ) (c : ℂ) :
    substHom u v (C c) = C (.C c) := AlgHom.commutes _ c

private theorem substHom_X_inl (u v : Fin 9 → Polynomial ℂ) (i : Fin 9) :
    substHom u v (X (.inl i)) = C (u i) * X (some i) := by
  rw [substHom, aeval_X, Sum.elim_inl]

private theorem substHom_X_inr (u v : Fin 9 → Polynomial ℂ) (i : Fin 9) :
    substHom u v (X (.inr i)) = C (v i) * X (some i) * X none := by
  rw [substHom, aeval_X, Sum.elim_inr]

private theorem eval_map_substHom (u v : Fin 9 → Polynomial ℂ) (a : ℂ) (s : Option (Fin 9) → ℂ)
    (f : MvPolynomial (Fin 9 ⊕ Fin 9) ℂ) :
    eval s (map (Polynomial.evalRingHom a) (substHom u v f)) =
      eval (Sum.elim (fun i => (u i).eval a * s (some i))
        fun i => (v i).eval a * s (some i) * s none) f := by
  induction f using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p i hp =>
    simp only [map_mul, hp, eval_X]
    refine congrArg _ ?_
    rcases i with i | i <;> simp [substHom_X_inl, substHom_X_inr]

private theorem eval_shear (t x y : Fin 9 → ℂ) (f : MvPolynomial (Fin 9 ⊕ Fin 9) ℂ) :
    eval (Sum.elim x y) (shear t f) = eval (Sum.elim x fun i => y i + t i * x i) f := by
  induction f using MvPolynomial.induction_on with
  | C c => simp [shear]
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p i hp =>
    simp only [map_mul, hp, eval_X]
    refine congrArg _ ?_
    rcases i with i | i <;> simp [shear]

private theorem eq_of_eval_map_eq {σ : Type*} {p q : MvPolynomial σ (Polynomial ℂ)}
    (h : ∀ a s, eval s (map (Polynomial.evalRingHom a) p) =
      eval s (map (Polynomial.evalRingHom a) q)) : p = q := by
  ext1 e
  refine Polynomial.funext fun a => ?_
  exact (coeff_map _ _ _).symm.trans
    ((congrArg (·.coeff e) (MvPolynomial.funext (h a))).trans (coeff_map _ _ _))

private theorem substHom_weight_eq_substHom_coord {f : MvPolynomial (Fin 9 ⊕ Fin 9) ℂ}
    (hf : IsShearInvariant f) :
    substHom (fun i => .X - .C (node i)) (fun i => nodal * .C (weight i)) f =
      substHom (fun i => .X - .C (node i)) (fun i => (.X - .C (node i)) * coord i) f := by
  refine eq_of_eval_map_eq fun a s => ?_
  rw [eval_map_substHom, eval_map_substHom]
  have ht : IsRelation fun i => s none * ((coord i).eval a -
      weight i * ∏ l ∈ Finset.univ.erase i, (a - node l)) := fun k => by
    have h := congrArg (Polynomial.eval a) (sum_weight_mul k)
    simp only [Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_pow] at h
    calc _ = s none * (∑ i, (coord i).eval a * node i ^ expo k - ∑ i, node i ^ expo k *
          (weight i * ∏ l ∈ Finset.univ.erase i, (a - node l))) := by
          rw [← Finset.sum_sub_distrib, Finset.mul_sum]
          exact Finset.sum_congr rfl fun i _ => by ring
      _ = 0 := by rw [h, sum_coord_mul, sub_self, mul_zero]
  conv_lhs => rw [← hf _ ht, eval_shear]
  congr 2
  funext i
  rcases i with i | i
  · rfl
  · have : nodal.eval a = (a - node i) * ∏ l ∈ Finset.univ.erase i, (a - node l) := by
      rw [Finset.mul_prod_erase _ (fun l => a - node l) (Finset.mem_univ i)]
      simp [nodal, Polynomial.eval_prod]
    simp only [Sum.elim_inr, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_sub,
      Polynomial.eval_X, this]
    ring

/-- The substitution `X_j ↦ s_j X_j`. -/
private noncomputable def rescale (s : Option (Fin 9) → Polynomial ℂ) :
    MvPolynomial (Option (Fin 9)) (Polynomial ℂ) →ₐ[Polynomial ℂ]
      MvPolynomial (Option (Fin 9)) (Polynomial ℂ) :=
  aeval fun j => C (s j) * X j

private theorem coeff_rescale (s : Option (Fin 9) → Polynomial ℂ)
    (p : MvPolynomial (Option (Fin 9)) (Polynomial ℂ)) (e : Option (Fin 9) →₀ ℕ) :
    (rescale s p).coeff e = (∏ j, s j ^ e j) * p.coeff e := by
  induction p using MvPolynomial.induction_on' with
  | monomial m c =>
    have : rescale s (monomial m c) = monomial m ((∏ j, s j ^ m j) * c) := by
      rw [rescale, aeval_monomial, Finsupp.prod_fintype _ _ fun _ => pow_zero _]
      simp only [mul_pow, Finset.prod_mul_distrib, ← map_pow, ← map_prod, algebraMap_eq]
      rw [monomial_eq (s := m), Finsupp.prod_fintype _ _ fun _ => pow_zero _, map_mul]
      ring
    classical
    rw [this, coeff_monomial, coeff_monomial]
    split_ifs with h
    · rw [h]
    · rw [mul_zero]
  | add p q hp hq =>
    simp only [map_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, hp, hq, mul_add]

private theorem coeff_substHom_mul (a u v : Fin 9 → Polynomial ℂ) (b : Polynomial ℂ)
    (f : MvPolynomial (Fin 9 ⊕ Fin 9) ℂ) (e : Option (Fin 9) →₀ ℕ) :
    (substHom (fun i => a i * u i) (fun i => a i * b * v i) f).coeff e =
      b ^ e none * (∏ i, a i ^ e (some i)) * (substHom u v f).coeff e := by
  have h : substHom (fun i => a i * u i) (fun i => a i * b * v i) f =
      rescale (fun j => j.elim b a) (substHom u v f) := by
    induction f using MvPolynomial.induction_on with
    | C c => simp [rescale]
    | add p q hp hq => simp only [map_add, hp, hq]
    | mul_X p i hp =>
      simp only [map_mul, hp]
      refine congrArg _ ?_
      rcases i with i | i <;> simp [substHom_X_inl, substHom_X_inr, rescale] <;> ring
  rw [h, coeff_rescale, Fintype.prod_option]
  rfl

private theorem isCuspidal_coeff_mul {p q : MvPolynomial (Option (Fin 9)) (Polynomial ℂ)}
    (hp : ∀ e, IsCuspidal (e none) (p.coeff e)) (hq : ∀ e, IsCuspidal (e none) (q.coeff e))
    (e : Option (Fin 9) →₀ ℕ) : IsCuspidal (e none) ((p * q).coeff e) := by
  classical
  rw [coeff_mul]
  refine IsCuspidal.sum _ _ fun x hx => ?_
  have h : x.1 none + x.2 none = e none := by
    rw [← Finsupp.add_apply, Finset.HasAntidiagonal.mem_antidiagonal.1 hx]
  exact h ▸ (hp x.1).mul (hq x.2)

private theorem isCuspidal_coeff_substHom (f : MvPolynomial (Fin 9 ⊕ Fin 9) ℂ)
    (e : Option (Fin 9) →₀ ℕ) :
    IsCuspidal (e none) ((substHom (fun _ => 1) coord f).coeff e) := by
  classical
  have hmon (m : Option (Fin 9) →₀ ℕ) (c : Polynomial ℂ) (hc : IsCuspidal (m none) c)
      (e : Option (Fin 9) →₀ ℕ) :
      IsCuspidal (e none) ((monomial m c : MvPolynomial _ (Polynomial ℂ)).coeff e) := by
    rw [coeff_monomial]
    split_ifs with h
    · exact h ▸ hc
    · exact isCuspidal_zero _
  induction f using MvPolynomial.induction_on generalizing e with
  | C c => exact substHom_C _ _ c ▸ hmon 0 _ (isCuspidal_C c) e
  | add p q hp hq =>
    rw [map_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply]
    exact (hp e).add (hq e)
  | mul_X p i hp =>
    rw [map_mul]
    refine isCuspidal_coeff_mul hp (fun e => ?_) e
    rcases i with i | i
    · rw [substHom_X_inl, X, C_mul_monomial]
      exact hmon _ _ (by simpa using isCuspidal_C 1) e
    · rw [substHom_X_inr, X, X, C_mul_monomial, monomial_mul_monomial, mul_one, mul_one]
      exact hmon _ _ (by simpa using isCuspidal_coord i) e

/-- The substitution `xᵢ ↦ (X - aᵢ) λᵢ`, `yᵢ ↦ wᵢ λᵢ μ`, where the `aᵢ` are the nine parameters and
the `wᵢ` their interpolation weights. -/
private noncomputable def curveHom :
    MvPolynomial (Fin 9 ⊕ Fin 9) ℂ →ₐ[ℂ] MvPolynomial (Option (Fin 9)) (Polynomial ℂ) :=
  substHom (fun i => .X - .C (node i)) fun i => .C (weight i)

/-- `curveHom` sends a shear-invariant polynomial to a combination of monomials whose degree in the
`λᵢ` exceeds six times their degree in `μ`, unless the latter is zero. -/
private theorem coeff_curveHom_eq_zero {f : MvPolynomial (Fin 9 ⊕ Fin 9) ℂ}
    (hf : IsShearInvariant f) {e : Option (Fin 9) →₀ ℕ} (he : e none ≠ 0)
    (he' : ∑ i, e (some i) ≤ 6 * e none) : (curveHom f).coeff e = 0 := by
  refine eq_zero_of_nodal_pow_mul_eq he (fun i => e (some i)) he'
    (isCuspidal_coeff_substHom f e) ?_
  have h := congrArg (·.coeff e) (substHom_weight_eq_substHom_coord hf)
  have h1 := coeff_substHom_mul (fun _ => 1) (fun i => .X - .C (node i)) (fun i => .C (weight i))
    nodal f e
  have h2 := coeff_substHom_mul (fun i => .X - .C (node i)) (fun _ => 1) coord 1 f e
  simp only [one_mul, mul_one, one_pow, Finset.prod_const_one] at h h1 h2
  rw [curveHom, ← h1, ← h2, h]

/-- The polynomials whose exponents satisfy `(6 D + 1) e_μ ≤ D ∑ᵢ e_{λᵢ}`. -/
private noncomputable def slopeSubalgebra (D : ℕ) :
    Subalgebra ℂ (MvPolynomial (Option (Fin 9)) (Polynomial ℂ)) where
  carrier := {p | ∀ e, p.coeff e ≠ 0 → (6 * D + 1) * e none ≤ D * ∑ i, e (some i)}
  add_mem' {p q} hp hq e he := by
    by_cases h : p.coeff e = 0
    · exact hq e (by simpa [h] using he)
    · exact hp e h
  mul_mem' {p q} hp hq e he := by
    classical
    rw [coeff_mul] at he
    obtain ⟨x, hx, h⟩ := Finset.exists_ne_zero_of_sum_ne_zero he
    rw [← Finset.HasAntidiagonal.mem_antidiagonal.1 hx]
    simp only [Finsupp.add_apply, Finset.sum_add_distrib, mul_add]
    exact add_le_add (hp _ (left_ne_zero_of_mul h)) (hq _ (right_ne_zero_of_mul h))
  algebraMap_mem' c e he := by
    classical
    rw [MvPolynomial.algebraMap_apply, coeff_C] at he
    have h : 0 = e := by by_contra h; simp [h] at he
    simp [← h]

/-- `curveHom` maps the algebra generated by finitely many shear-invariant polynomials into some
`slopeSubalgebra D`. -/
private theorem exists_adjoin_le_comap_curveHom
    (s : Finset (MvPolynomial (Fin 9 ⊕ Fin 9) ℂ)) (hs : ∀ f ∈ s, IsShearInvariant f) :
    ∃ D, Algebra.adjoin ℂ (s : Set (MvPolynomial (Fin 9 ⊕ Fin 9) ℂ)) ≤
      (slopeSubalgebra D).comap curveHom := by
  let D := s.sup fun g => (curveHom g).support.sup fun e => e none
  refine ⟨D, Algebra.adjoin_le fun g hg e he => ?_⟩
  have hle : e none ≤ D :=
    (Finset.le_sup (f := fun e : Option (Fin 9) →₀ ℕ => e none) (mem_support_iff.2 he)).trans
      (Finset.le_sup (f := fun g => (curveHom g).support.sup fun e => e none) hg)
  by_cases h0 : e none = 0
  · simp [h0]
  · have h6 : 6 * e none + 1 ≤ ∑ i, e (some i) := by
      by_contra! hlt
      exact he (coeff_curveHom_eq_zero (hs g hg) h0 (by omega))
    calc (6 * D + 1) * e none = D * (6 * e none) + e none := by ring
      _ ≤ D * (6 * e none) + D := by omega
      _ = D * (6 * e none + 1) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ h6

/-! ### Ternary forms with assigned multiplicities at the nine points -/

/-- The cuspidal cubic form `X₀ ^ 2 X₂ - X₁ ^ 3`. -/
private noncomputable def cuspForm : MvPolynomial (Fin 3) ℂ := X 0 ^ 2 * X 2 - X 1 ^ 3

/-- Restriction of a ternary form to the parametrised cuspidal cubic `(1 : a : a ^ 3)`. -/
private noncomputable def restrict : MvPolynomial (Fin 3) ℂ →ₐ[ℂ] Polynomial ℂ :=
  aeval fun k => .X ^ expo k

/-- The linear map that sends `X ^ n` to the monomial of degree `d` in `X₀, X₁, X₂` that restricts
to `X ^ n` and has degree at most two in `X₁`. -/
private noncomputable def normalForm (d : ℕ) : Polynomial ℂ →ₗ[ℂ] MvPolynomial (Fin 3) ℂ :=
  Polynomial.lsum fun n => LinearMap.toSpanSingleton ℂ _
    (X 0 ^ (d - n % 3 - n / 3) * X 1 ^ (n % 3) * X 2 ^ (n / 3))

private theorem monomial_fin_three (e : Fin 3 →₀ ℕ) (c : ℂ) :
    monomial e c = c • (X 0 ^ e 0 * X 1 ^ e 1 * X 2 ^ e 2 : MvPolynomial (Fin 3) ℂ) := by
  rw [monomial_eq, Finsupp.prod_fintype _ _ fun _ => pow_zero _, Fin.prod_univ_three,
    MvPolynomial.smul_eq_C_mul]

private theorem eq_sum_of_mem_support {P : MvPolynomial (Fin 3) ℂ} {d : ℕ}
    (hP : P.IsHomogeneous d) {e : Fin 3 →₀ ℕ} (he : e ∈ P.support) : d = e 0 + e 1 + e 2 := by
  rw [hP.degree_eq_sum_deg_support he, ← Fin.sum_univ_three]
  exact Finset.sum_subset (Finset.subset_univ _) fun i _ hi => Finsupp.notMem_support_iff.1 hi

private theorem restrict_monomial (e : Fin 3 →₀ ℕ) (c : ℂ) :
    restrict (monomial e c) = Polynomial.monomial (e 1 + 3 * e 2) c := by
  rw [monomial_fin_three, map_smul, map_mul, map_mul, map_pow, map_pow, map_pow,
    ← Polynomial.C_mul_X_pow_eq_monomial, ← Polynomial.smul_eq_C_mul, pow_add, pow_mul]
  simp [restrict, expo]

/-- An algebra homomorphism `π` with `π X₁ ^ 3 = π X₀ ^ 2 * π X₂` takes the same value at a form of
degree `d` and at the normal form of its restriction to the cuspidal cubic. -/
private theorem map_normalForm_restrict {A : Type*} [CommRing A] [Algebra ℂ A]
    (π : MvPolynomial (Fin 3) ℂ →ₐ[ℂ] A) (hπ : π (X 1) ^ 3 = π (X 0) ^ 2 * π (X 2))
    {P : MvPolynomial (Fin 3) ℂ} {d : ℕ} (hP : P.IsHomogeneous d) :
    π (normalForm d (restrict P)) = π P := by
  have key : ∀ e ∈ P.support, π (normalForm d (restrict (monomial e (P.coeff e)))) =
      π (monomial e (P.coeff e)) := by
    intro e he
    have hd := eq_sum_of_mem_support hP he
    rw [restrict_monomial, normalForm, Polynomial.lsum_apply,
      Polynomial.sum_monomial_index _ _ (LinearMap.map_zero _), LinearMap.toSpanSingleton_apply,
      monomial_fin_three, map_smul, map_smul]
    refine congrArg _ ?_
    obtain ⟨q, r, hr3, hqr⟩ : ∃ q r, r < 3 ∧ e 1 = r + 3 * q :=
      ⟨e 1 / 3, e 1 % 3, Nat.mod_lt _ (by decide), (Nat.mod_add_div _ _).symm⟩
    rw [show (e 1 + 3 * e 2) % 3 = r by omega, show (e 1 + 3 * e 2) / 3 = q + e 2 by omega,
      show d - r - (q + e 2) = e 0 + 2 * q by omega, hqr]
    simp only [map_mul, map_pow]
    rw [pow_add (π (X 1)), pow_mul (π (X 1)), hπ]
    ring
  conv_lhs => rw [← support_sum_monomial_coeff P]
  conv_rhs => rw [← support_sum_monomial_coeff P]
  simp only [map_sum]
  exact Finset.sum_congr rfl key

/-- A form that vanishes on the cuspidal cubic is a multiple of its equation. -/
private theorem exists_eq_cuspForm_mul {P : MvPolynomial (Fin 3) ℂ} {d : ℕ}
    (hP : P.IsHomogeneous (d + 3)) (h : restrict P = 0) :
    ∃ Q : MvPolynomial (Fin 3) ℂ, Q.IsHomogeneous d ∧ P = cuspForm * Q := by
  have hπ := map_normalForm_restrict (Ideal.Quotient.mkₐ ℂ (Ideal.span {cuspForm})) (by
    rw [← map_pow, ← map_pow, ← map_mul, eq_comm, ← sub_eq_zero, ← map_sub]
    exact Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton_self _)) hP
  rw [h, map_zero, map_zero] at hπ
  obtain ⟨Q, rfl⟩ := Ideal.mem_span_singleton.1 (Ideal.Quotient.eq_zero_iff_mem.1 hπ.symm)
  have hF : cuspForm.IsHomogeneous 3 :=
    (((isHomogeneous_X ℂ 0).pow 2).mul (isHomogeneous_X ℂ 2)).sub ((isHomogeneous_X ℂ 1).pow 3)
  refine ⟨homogeneousComponent d Q, homogeneousComponent_isHomogeneous _ _, ?_⟩
  rw [← homogeneousComponent_eq_self hP, mul_comm cuspForm Q, mul_comm cuspForm]
  exact (weightedHomogeneousComponent_mul_of_isWeightedHomogeneous_right hF
    (Nat.le_add_left 3 d)).trans (by rw [Nat.add_sub_cancel]; rfl)

/-- The substitution `X₀ ↦ X₀`, `X_k ↦ a ^ e_k X₀ + X_k` for `k ≠ 0`. -/
private noncomputable def translate (a : ℂ) :
    MvPolynomial (Fin 3) ℂ →ₐ[ℂ] MvPolynomial (Fin 3) ℂ :=
  aeval fun k => C (a ^ expo k) * X 0 + if k = 0 then 0 else X k

/-- The substitution `X₀ ↦ X₀`, `X_k ↦ T X_k` for `k ≠ 0`. -/
private noncomputable def dilate :
    MvPolynomial (Fin 3) ℂ →ₐ[ℂ] Polynomial (MvPolynomial (Fin 3) ℂ) :=
  aeval fun k => if k = 0 then .C (X 0) else .C (X k) * .X

/-- The substitution `X₀ ↦ X₀`, `X_k ↦ a ^ e_k X₀ + T X_k` for `k ≠ 0`. Divisibility of the image
of a form by `T ^ m` expresses that the form vanishes to order at least `m` at `(1 : a : a ^ 3)`. -/
private noncomputable def blowup (a : ℂ) :
    MvPolynomial (Fin 3) ℂ →ₐ[ℂ] Polynomial (MvPolynomial (Fin 3) ℂ) :=
  dilate.comp (translate a)

private theorem blowup_X (a : ℂ) (k : Fin 3) :
    blowup a (X k) = .C (C (a ^ expo k)) * .C (X 0) + if k = 0 then 0 else .C (X k) * .X := by
  have hC (c : ℂ) : dilate (C c) = .C (C c) := AlgHom.commutes dilate c
  rw [blowup, AlgHom.comp_apply, translate, aeval_X, map_add, map_mul, hC]
  split_ifs <;> simp [dilate, *]

private theorem blowup_cuspForm (a : ℂ) : ∃ G, blowup a cuspForm = .X * G ∧ ¬ .X ∣ G := by
  refine ⟨.C (X 0 ^ 2 * X 2 - 3 * C a ^ 2 * X 0 ^ 2 * X 1) -
    .C (3 * C a * X 0 * X 1 ^ 2) * .X - .C (X 1 ^ 3) * .X ^ 2, ?_, fun h => ?_⟩
  · simp only [cuspForm, expo, map_sub, map_mul, map_pow, blowup_X, map_ofNat]
    simp
    ring
  · rw [Polynomial.X_dvd_iff, Polynomial.coeff_zero_eq_eval_zero] at h
    simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
      Polynomial.eval_pow, mul_zero, sub_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow] at h
    have := congrArg (eval ![1, 0, 1]) h
    simp at this

/-- The forms of degree `3 m + 1` that vanish to order at least `m` at each of the nine points. -/
private noncomputable def vanishing (m : ℕ) : Submodule ℂ (MvPolynomial (Fin 3) ℂ) where
  carrier := {P | P.IsHomogeneous (3 * m + 1) ∧ ∀ i, .X ^ m ∣ blowup (node i) P}
  add_mem' hP hQ := ⟨hP.1.add hQ.1, fun i => by rw [map_add]; exact dvd_add (hP.2 i) (hQ.2 i)⟩
  zero_mem' := ⟨isHomogeneous_zero _ _ _, fun i => by rw [map_zero]; exact dvd_zero _⟩
  smul_mem' c P hP := ⟨(homogeneousSubmodule _ ℂ _).smul_mem c hP.1, fun i => by
    rw [map_smul, Algebra.smul_def]; exact (hP.2 i).mul_left _⟩

private instance finiteDimensional_vanishing (m : ℕ) : FiniteDimensional ℂ (vanishing m) := by
  have : FiniteDimensional ℂ (homogeneousSubmodule (Fin 3) ℂ (3 * m + 1)) :=
    Module.Finite.iff_fg.2 (homogeneousSubmodule_fg _ _ _)
  exact Submodule.finiteDimensional_of_le (S₂ := homogeneousSubmodule (Fin 3) ℂ (3 * m + 1))
    fun P hP => hP.1

/-- If every form in `vanishing (m + 1)` vanishes on the cuspidal cubic, then the dimension of
`vanishing (m + 1)` is at most that of `vanishing m`. -/
private theorem finrank_vanishing_succ_le {m : ℕ} (h : ∀ P ∈ vanishing (m + 1), restrict P = 0) :
    Module.finrank ℂ (vanishing (m + 1)) ≤ Module.finrank ℂ (vanishing m) := by
  refine le_trans (Submodule.finrank_mono fun P hP => ?_)
    (Submodule.finrank_map_le (LinearMap.mulLeft ℂ cuspForm) (vanishing m))
  obtain ⟨Q, hQ, rfl⟩ := exists_eq_cuspForm_mul (d := 3 * m + 1) (by
    have := hP.1; rwa [show 3 * (m + 1) + 1 = 3 * m + 1 + 3 by ring] at this) (h P hP)
  refine ⟨Q, ⟨hQ, fun i => ?_⟩, rfl⟩
  obtain ⟨G, hG, hG'⟩ := blowup_cuspForm (node i)
  have h1 := hP.2 i
  rw [map_mul, hG, pow_succ', mul_assoc,
    mul_dvd_mul_iff_left (Polynomial.X_ne_zero (R := MvPolynomial (Fin 3) ℂ))] at h1
  exact Polynomial.prime_X.pow_dvd_of_dvd_mul_left m hG' h1

/-- The exponents `(d - j, k, j - k)` with `k ≤ j < n`. -/
private noncomputable def expOf (d : ℕ) {n : ℕ} (x : Σ j : Fin n, Fin (j + 1)) : Fin 3 →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm ![d - x.1, x.2, x.1 - x.2]

private theorem expOf_injective (d : ℕ) : Function.Injective (expOf d (n := d + 1)) := by
  rintro ⟨⟨j, hj⟩, k, hk⟩ ⟨⟨j', hj'⟩, k', hk'⟩ h
  have h0 := DFunLike.congr_fun h 0
  have h1 := DFunLike.congr_fun h 1
  simp only [expOf, Finsupp.equivFunOnFinite_symm_apply_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one] at h0 h1 hk hk'
  obtain rfl : j = j' := by omega
  obtain rfl : k = k' := h1
  rfl

private theorem degree_expOf (d : ℕ) (x : Σ j : Fin (d + 1), Fin (j + 1)) :
    (expOf d x).degree = d := by
  obtain ⟨⟨j, hj⟩, k, hk⟩ := x
  rw [Finsupp.degree_eq_sum, Fin.sum_univ_three]
  simp only [expOf, Finsupp.equivFunOnFinite_symm_apply_apply, Matrix.cons_val] at hk ⊢
  omega

private theorem two_mul_card_sigma (n : ℕ) :
    2 * Fintype.card (Σ j : Fin n, Fin (j + 1)) = n * (n + 1) := by
  rw [Fintype.card_sigma]
  simp only [Fintype.card_fin]
  rw [Fin.sum_univ_eq_sum_range (fun j => j + 1) n]
  induction n with
  | zero => rfl
  | succ n ih => rw [Finset.sum_range_succ, mul_add, ih]; ring

private theorem isHomogeneous_translate {P : MvPolynomial (Fin 3) ℂ} {d : ℕ}
    (hP : P.IsHomogeneous d) (a : ℂ) : (translate a P).IsHomogeneous d := by
  rw [← one_mul d]
  refine hP.aeval _ fun k => (isHomogeneous_C_mul_X _ _).add ?_
  split_ifs
  · exact isHomogeneous_zero _ _ _
  · exact isHomogeneous_X _ _

private theorem pow_dvd_dilate_monomial {m : ℕ} {e : Fin 3 →₀ ℕ} (he : m ≤ e 1 + e 2) (c : ℂ) :
    .X ^ m ∣ dilate (monomial e c) := by
  have h1 : dilate (X 1) = .C (X 1) * .X := by simp [dilate]
  have h2 : dilate (X 2) = .C (X 2) * .X := by simp [dilate]
  rw [monomial_fin_three, map_smul, map_mul, map_mul, map_pow, map_pow, map_pow, h1, h2,
    Algebra.smul_def, mul_pow, mul_pow]
  refine Dvd.dvd.mul_left ((pow_dvd_pow _ he).trans
    ⟨dilate (X 0) ^ e 0 * .C (X 1) ^ e 1 * .C (X 2) ^ e 2, ?_⟩) _
  rw [pow_add]
  ring

/-- A form of degree `d` vanishes to order at least `m` at `(1 : a : a ^ 3)` when the coefficients
of `X₀ ^ (d - j) X₁ ^ k X₂ ^ (j - k)`, `k ≤ j < m`, in its translate vanish. -/
private theorem pow_dvd_blowup {P : MvPolynomial (Fin 3) ℂ} {d m : ℕ} (hP : P.IsHomogeneous d)
    (a : ℂ) (h : ∀ x : Σ j : Fin m, Fin (j + 1), (translate a P).coeff (expOf d x) = 0) :
    .X ^ m ∣ blowup a P := by
  rw [blowup, AlgHom.comp_apply, ← support_sum_monomial_coeff (translate a P), map_sum]
  refine Finset.dvd_sum fun e he => pow_dvd_dilate_monomial ?_ _
  have hd := eq_sum_of_mem_support (isHomogeneous_translate hP a) he
  by_contra! hlt
  refine mem_support_iff.1 he ?_
  convert h ⟨⟨e 1 + e 2, hlt⟩, ⟨e 1, by simp⟩⟩
  ext i
  fin_cases i <;> simp [expOf]
  omega

/-- The forms in `vanishing m` make up a space of dimension at least `3 m + 3`. -/
private theorem le_finrank_vanishing (m : ℕ) : 3 * m + 3 ≤ Module.finrank ℂ (vanishing m) := by
  let d := 3 * m + 1
  let B : ((Σ j : Fin (d + 1), Fin (j + 1)) → ℂ) →ₗ[ℂ] MvPolynomial (Fin 3) ℂ :=
    Fintype.linearCombination ℂ fun x => monomial (expOf d x) 1
  have hB : Function.Injective B := by
    have h := (basisMonomials (Fin 3) ℂ).linearIndependent.comp _ (expOf_injective d)
    rw [coe_basisMonomials] at h
    exact h.fintypeLinearCombination_injective
  have hBh (c) : (B c).IsHomogeneous d := by
    refine IsHomogeneous.sum _ _ _ fun x _ => ?_
    rw [smul_monomial]
    exact isHomogeneous_monomial _ (degree_expOf d x)
  let L : ((Σ j : Fin (d + 1), Fin (j + 1)) → ℂ) →ₗ[ℂ]
      (Fin 9 × (Σ j : Fin m, Fin (j + 1)) → ℂ) :=
    LinearMap.pi fun y => (lcoeff ℂ (expOf d y.2)) ∘ₗ (translate (node y.1)).toLinearMap ∘ₗ B
  have hL : (LinearMap.ker L).map B ≤ vanishing m := by
    rintro _ ⟨c, hc, rfl⟩
    exact ⟨hBh c, fun i => pow_dvd_blowup (hBh c) _ fun x => congrFun hc (i, x)⟩
  have h1 := Submodule.finrank_mono hL
  rw [← (Submodule.equivMapOfInjective B hB (LinearMap.ker L)).finrank_eq] at h1
  have h2 := L.finrank_range_add_finrank_ker
  have h3 := (LinearMap.range L).finrank_le
  rw [Module.finrank_fintype_fun_eq_card] at h2 h3
  rw [Fintype.card_prod, Fintype.card_fin] at h3
  have h4 := two_mul_card_sigma (d + 1)
  have h5 := two_mul_card_sigma m
  have h6 : (d + 1) * (d + 1 + 1) = 9 * (m * (m + 1)) + (6 * m + 6) := by simp only [d]; ring
  omega

/-- For arbitrarily large `M` some form of degree `3 M + 1` vanishes to order at least `M` at the
nine points and does not vanish on the cuspidal cubic. -/
private theorem exists_restrict_ne_zero (m : ℕ) :
    ∃ M ≥ m, ∃ P ∈ vanishing M, restrict P ≠ 0 := by
  by_contra! H
  have h (k : ℕ) : Module.finrank ℂ (vanishing (m + k)) ≤ Module.finrank ℂ (vanishing m) := by
    induction k with
    | zero => exact le_rfl
    | succ k ih => exact (finrank_vanishing_succ_le (H (m + k + 1) (by omega))).trans ih
  have h1 := h (Module.finrank ℂ (vanishing m))
  have h2 := le_finrank_vanishing (m + Module.finrank ℂ (vanishing m))
  omega

/-! ### Invariants from ternary forms -/

/-- The invariant `∑ᵢ aᵢ ^ e_k yᵢ ∏_{l ≠ i} x_l`. -/
private noncomputable def coordInvariant (k : Fin 3) : MvPolynomial (Fin 9 ⊕ Fin 9) ℂ :=
  ∑ i, C (node i ^ expo k) * (X (.inr i) * ∏ l ∈ Finset.univ.erase i, X (.inl l))

private theorem shear_prod (t : Fin 9 → ℂ) (s : Finset (Fin 9)) :
    shear t (∏ l ∈ s, X (.inl l)) = ∏ l ∈ s, X (.inl l) := by
  simp [shear]

private theorem shear_coordInvariant {t : Fin 9 → ℂ} (ht : IsRelation t) (k : Fin 3) :
    shear t (coordInvariant k) = coordInvariant k := by
  have h : shear t (coordInvariant k) =
      coordInvariant k + C (∑ i, t i * node i ^ expo k) * ∏ l, X (.inl l) := by
    simp only [coordInvariant, map_sum, map_mul, shear_prod, Finset.sum_mul,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [← Finset.mul_prod_erase _ _ hi]
    simp only [shear, algHom_C, algebraMap_eq, aeval_X, Sum.elim_inr]
    ring
  rw [h, ht k, C_0, zero_mul, add_zero]

private theorem exists_coordInvariant_eq (i : Fin 9) :
    ∃ A, ∃ R : Fin 3 → MvPolynomial (Fin 9 ⊕ Fin 9) ℂ,
      ∀ k, coordInvariant k = C (node i ^ expo k) * A + R k * X (.inl i) := by
  refine ⟨X (.inr i) * ∏ l ∈ Finset.univ.erase i, X (.inl l),
    fun k => ∑ j ∈ Finset.univ.erase i, C (node j ^ expo k) *
      (X (.inr j) * ∏ l ∈ (Finset.univ.erase j).erase i, X (.inl l)), fun k => ?_⟩
  rw [coordInvariant, ← Finset.add_sum_erase _ _ (Finset.mem_univ i), Finset.sum_mul]
  refine congrArg _ (Finset.sum_congr rfl fun j hj => ?_)
  rw [← Finset.mul_prod_erase (Finset.univ.erase j) _
    (Finset.mem_erase.2 ⟨(Finset.ne_of_mem_erase hj).symm, Finset.mem_univ i⟩)]
  ring

/-- If `T ^ m` divides `blowup aᵢ P`, then `xᵢ ^ m` divides the value of `P` at the three
invariants `coordInvariant`. -/
private theorem pow_dvd_aeval_coordInvariant {P : MvPolynomial (Fin 3) ℂ} {m : ℕ} (i : Fin 9)
    (hP : .X ^ m ∣ blowup (node i) P) : X (.inl i) ^ m ∣ aeval coordInvariant P := by
  obtain ⟨A, R, hR⟩ := exists_coordInvariant_eq i
  let g : Fin 3 → MvPolynomial (Fin 9 ⊕ Fin 9) ℂ :=
    fun k => if k = 0 then coordInvariant 0 else R k - C (node i ^ expo k) * R 0
  let η : Polynomial (MvPolynomial (Fin 3) ℂ) →ₐ[ℂ] MvPolynomial (Fin 9 ⊕ Fin 9) ℂ :=
    ((Polynomial.aeval (X (.inl i))).restrictScalars ℂ).comp (Polynomial.mapAlgHom (aeval g))
  have hC (Q : MvPolynomial (Fin 3) ℂ) : η (.C Q) = aeval g Q := by
    simp only [η, AlgHom.comp_apply, Polynomial.coe_mapAlgHom, Polynomial.map_C,
      AlgHom.restrictScalars_apply, Polynomial.aeval_C]
    rfl
  have hX : η .X = X (.inl i) := by simp [η]
  have h : aeval coordInvariant = η.comp (blowup (node i)) := by
    refine MvPolynomial.algHom_ext fun k => ?_
    rw [aeval_X, AlgHom.comp_apply, blowup_X, map_add, map_mul, hC, hC, aeval_X, algHom_C,
      algebraMap_eq]
    by_cases hk : k = 0
    · subst hk
      simp [g, expo]
    · have h0 : coordInvariant 0 = A + R 0 * X (.inl i) := by simpa [expo] using hR 0
      rw [ite_eq_right hk, map_mul, hC, hX, aeval_X, hR k,
        show g 0 = coordInvariant 0 from ite_eq_left rfl,
        show g k = R k - C (node i ^ expo k) * R 0 from ite_eq_right hk, h0]
      ring
  have h' := map_dvd η hP
  rwa [map_pow, hX, ← AlgHom.comp_apply, ← h] at h'

/-- The value of `P ∈ vanishing m` at the three invariants `coordInvariant` is `(∏ᵢ xᵢ) ^ m` times a
shear-invariant polynomial. -/
private theorem exists_isShearInvariant {P : MvPolynomial (Fin 3) ℂ} {m : ℕ}
    (hP : P ∈ vanishing m) :
    ∃ f, IsShearInvariant f ∧ aeval coordInvariant P = (∏ i, X (.inl i)) ^ m * f := by
  have hrel : Pairwise fun i j : Fin 9 => IsRelPrime
      (X (.inl i) ^ m : MvPolynomial (Fin 9 ⊕ Fin 9) ℂ) (X (.inl j) ^ m) := fun i j h => by
    refine IsRelPrime.pow ?_
    rw [prime_X.irreducible.isRelPrime_iff_not_dvd, X_dvd_X]
    simpa using h
  obtain ⟨f, hf⟩ : (∏ i, X (.inl i)) ^ m ∣ aeval coordInvariant P := by
    rw [← Finset.prod_pow]
    exact Fintype.prod_dvd_of_isRelPrime hrel fun i => pow_dvd_aeval_coordInvariant i (hP.2 i)
  refine ⟨f, fun t ht => ?_, hf⟩
  have h : (shear t).comp (aeval coordInvariant) = aeval coordInvariant :=
    MvPolynomial.algHom_ext fun k => by rw [AlgHom.comp_apply, aeval_X, shear_coordInvariant ht]
  have h' : shear t (aeval coordInvariant P) = aeval coordInvariant P :=
    congrArg (fun ψ => ψ P) h
  rw [hf, map_mul, map_pow, shear_prod] at h'
  exact mul_left_cancel₀ (pow_ne_zero m (Finset.prod_ne_zero_iff.2 fun i _ => X_ne_zero _)) h'

/-- The exponent vector of `∏ᵢ λᵢ`. -/
private noncomputable def ones : Option (Fin 9) →₀ ℕ := ∑ i : Fin 9, .single (some i) 1

private theorem ones_none : ones none = 0 := by simp [ones, Finsupp.finsetSum_apply]

private theorem ones_some (i : Fin 9) : ones (some i) = 1 := by
  simp [ones, Finsupp.finsetSum_apply, Finsupp.single_apply]

private theorem monomial_ones (c : Polynomial ℂ) :
    monomial ones c = C c * ∏ l : Fin 9, X (some l) := by
  rw [← mul_one c, ← C_mul_monomial, ones, monomial_sum_one, mul_one]
  rfl

private theorem curveHom_prod (s : Finset (Fin 9)) :
    curveHom (∏ l ∈ s, X (.inl l)) = C (∏ l ∈ s, (.X - .C (node l))) * ∏ l ∈ s, X (some l) := by
  rw [map_prod, map_prod, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun l _ => substHom_X_inl _ _ l

private theorem curveHom_coordInvariant (k : Fin 3) :
    curveHom (coordInvariant k) = monomial (ones + .single none 1) 1 * C (.X ^ expo k) := by
  have h : (monomial (ones + .single none 1) 1 :
      MvPolynomial (Option (Fin 9)) (Polynomial ℂ)) = (∏ l, X (some l)) * X none := by
    rw [← mul_one (1 : Polynomial ℂ), ← monomial_mul_monomial, monomial_ones, C_1, one_mul]
    rfl
  rw [h, ← sum_weight_mul k, coordInvariant, map_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [map_mul, map_mul, curveHom_prod, ← Finset.mul_prod_erase _ (fun l => X (some l)) hi,
    map_mul, map_mul, curveHom, substHom_C, substHom_X_inr]
  ring

/-- For arbitrarily large `M` some shear-invariant polynomial has a nonzero component of degree
`3 M + 1` in `μ` and `9 (2 M + 1)` in the `λᵢ` under `curveHom`. -/
private theorem exists_coeff_curveHom_ne_zero (m : ℕ) :
    ∃ M ≥ m, ∃ f, IsShearInvariant f ∧ ∃ e : Option (Fin 9) →₀ ℕ,
      (curveHom f).coeff e ≠ 0 ∧ e none = 3 * M + 1 ∧
        ∑ i, e (some i) = 9 * (2 * M + 1) := by
  obtain ⟨M, hM, P, hP, hP0⟩ := exists_restrict_ne_zero m
  obtain ⟨f, hf, hPf⟩ := exists_isShearInvariant hP
  refine ⟨M, hM, f, hf, (2 * M + 1) • ones + (3 * M + 1) • .single none 1, fun h0 => hP0 ?_,
    by simp [ones_none], by simp [ones_some, mul_comm]⟩
  have h1 : curveHom (aeval coordInvariant P) =
      monomial ((3 * M + 1) • (ones + .single none 1)) 1 * C (restrict P) := by
    have h2 : curveHom (aeval coordInvariant P) =
        aeval ((monomial (ones + .single none 1) 1 :
          MvPolynomial (Option (Fin 9)) (Polynomial ℂ)) • fun k => C (.X ^ expo k)) P := by
      rw [← AlgHom.comp_apply, comp_aeval]
      exact congrArg (fun g => aeval g P) (funext curveHom_coordInvariant)
    have h3 : aeval (fun k => C (.X ^ expo k)) P =
        (C (restrict P) : MvPolynomial (Option (Fin 9)) (Polynomial ℂ)) :=
      aeval_algebraMap_apply _ _ P
    rw [h2, ← aeval_map_algebraMap (MvPolynomial (Option (Fin 9)) (Polynomial ℂ)),
      (hP.1.map _).aeval_smul, aeval_map_algebraMap, h3, monomial_pow, one_pow, smul_eq_mul]
  have h4 : curveHom (∏ i, X (.inl i)) = monomial ones nodal := by
    rw [curveHom_prod, monomial_ones, nodal]
  rw [hPf, map_mul, map_pow, h4, monomial_pow] at h1
  have h5 := congrArg (·.coeff ((3 * M + 1) • (ones + .single none 1))) h1
  have h6 : (3 * M + 1) • (ones + .single none 1) =
      M • ones + ((2 * M + 1) • ones + (3 * M + 1) • .single none 1) := by
    module
  conv_lhs at h5 => rw [h6]
  rw [coeff_monomial_mul, h0, mul_zero, mul_comm, coeff_C_mul, coeff_monomial, ite_eq_left rfl,
    mul_one] at h5
  exact h5.symm

/-- No finite set of shear-invariant polynomials generates all of them. -/
private theorem not_exists_finset_isShearInvariant :
    ¬ ∃ s : Finset (MvPolynomial (Fin 9 ⊕ Fin 9) ℂ), (∀ f ∈ s, IsShearInvariant f) ∧
      ∀ f, IsShearInvariant f →
        f ∈ Algebra.adjoin ℂ (s : Set (MvPolynomial (Fin 9 ⊕ Fin 9) ℂ)) := by
  rintro ⟨s, hs, hgen⟩
  obtain ⟨D, hD⟩ := exists_adjoin_le_comap_curveHom s hs
  obtain ⟨M, hM, f, hf, e, he, hd, hn⟩ := exists_coeff_curveHom_ne_zero D
  have h := hD (hgen f hf) e he
  rw [hd, hn] at h
  have h' : 18 * (D * M) + 6 * D + 3 * M + 1 ≤ 18 * (D * M) + 9 * D := by
    calc _ = (6 * D + 1) * (3 * M + 1) := by ring
      _ ≤ D * (9 * (2 * M + 1)) := h
      _ = _ := by ring
  omega

/-! ### The group of shears in `GL₁₈(ℂ)` -/

/-- The matrix of the shear `xᵢ ↦ xᵢ`, `yᵢ ↦ yᵢ + tᵢ xᵢ` in the variables `x₀, …, x₈, y₀, …, y₈`. -/
private noncomputable def shearGL (t : Fin 9 → ℂ) : GL (Fin (9 + 9)) ℂ :=
  Matrix.GeneralLinearGroup.mkOfDetNeZero
    ((Matrix.fromBlocks 1 0 (Matrix.diagonal t) 1).submatrix finSumFinEquiv.symm
      finSumFinEquiv.symm) (by simp)

private theorem linearSubst_shearGL (t : Fin 9 → ℂ) (f : MvPolynomial (Fin 9 ⊕ Fin 9) ℂ) :
    linearSubst (shearGL t) (rename finSumFinEquiv f) = rename finSumFinEquiv (shear t f) := by
  have h : (linearSubst (shearGL t)).comp (rename finSumFinEquiv) =
      (rename finSumFinEquiv).comp (shear t) := by
    refine MvPolynomial.algHom_ext fun i => ?_
    rw [AlgHom.comp_apply, AlgHom.comp_apply, rename_X, linearSubst, aeval_X, shear, aeval_X,
      ← Equiv.sum_comp finSumFinEquiv, Fintype.sum_sum_type]
    rcases i with i | i <;>
      simp [shearGL, Matrix.GeneralLinearGroup.mkOfDetNeZero, Matrix.one_apply,
        Matrix.diagonal_apply, apply_ite (C : ℂ → MvPolynomial (Fin (9 + 9)) ℂ), add_comm]
  exact congrArg (fun ψ => ψ f) h

/-- The Zariski closed subgroup of `GL₁₈(ℂ)` of all matrices that fix the common invariants of the
shears along the linear relations between the nine vectors. -/
private def shearGroup : Subgroup (GL (Fin (9 + 9)) ℂ) :=
  fixator {g | ∃ t, IsRelation t ∧ shearGL t = g}

private theorem isInvariant_shearGroup_iff (f : MvPolynomial (Fin 9 ⊕ Fin 9) ℂ) :
    IsInvariant shearGroup (rename finSumFinEquiv f) ↔ IsShearInvariant f := by
  rw [shearGroup, isInvariant_fixator_iff]
  refine ⟨fun h t ht => rename_injective _ finSumFinEquiv.injective ?_, ?_⟩
  · rw [← linearSubst_shearGL, h _ ⟨t, ht, rfl⟩]
  · rintro h _ ⟨t, ht, rfl⟩
    rw [linearSubst_shearGL, h t ht]

/--
Resolved false: Nagata gave the first counterexample, a representation of the additive group
`G_a^13` over a field of large transcendence degree (Totaro, introduction; Kuttler and Wallach,
Theorem 1, state it as a linear action of `(F^+)^13` on `F^32`), and Totaro (Theorem 0.1) gives,
over every field and in particular over `ℂ`, explicit linear representations of `G_a^3` on `ℂ^18`,
of `G_a^4` on `ℂ^16` and of `G_a^6` on `ℂ^18` whose rings of invariants are not finitely generated.
The image of such a representation is a Zariski closed subgroup of `GL_n(ℂ)` with the same
invariants. Source: D. Hilbert, Mathematical problems (Paris, 1900), Bull. Amer. Math. Soc. 8
(1902), 437-479, Problem 14, as stated in the UnsolvedMath record HIL-014; resolution: M. Nagata, On
the 14-th problem of Hilbert, Amer. J. Math. 81 (1959), 766-772, https://doi.org/10.2307/2372927; B.
Totaro, Hilbert's 14th problem over finite fields and a conjecture on the cone of curves, Compos.
Math. 144 (2008), 1176-1198, introduction: Nagata's counterexample is a representation of G_a^13
over a field of large transcendence degree (J. Kuttler and N. R. Wallach, arXiv:math/0211245,
Theorem 1: a linear action of (F^+)^13 on F^32 with a ring of invariants that is not finitely
generated); Totaro, Theorem 0.1: over any field k there are explicit linear representations of G_a^3
on A^18, G_a^4 on A^16 and G_a^6 on A^18 whose rings of invariants are not finitely generated,
https://doi.org/10.1112/S0010437X08003667.
-/
theorem invariantRingsFinitelyGenerated_refuted : ¬ invariantRingsFinitelyGenerated := by
  intro H
  obtain ⟨s, hs, hgen⟩ := H (9 + 9) shearGroup (isAlgebraic_fixator _)
  classical
  let θ := renameEquiv ℂ (finSumFinEquiv (m := 9) (n := 9))
  refine not_exists_finset_isShearInvariant ⟨s.image θ.symm, fun f hf => ?_, fun f hf => ?_⟩
  · obtain ⟨g, hg, rfl⟩ := Finset.mem_image.1 hf
    rw [← isInvariant_shearGroup_iff]
    exact (θ.apply_symm_apply g).symm ▸ hs g hg
  · have h : θ.symm (θ f) ∈ (Algebra.adjoin ℂ (s : Set (MvPolynomial (Fin (9 + 9)) ℂ))).map
        (θ.symm : _ →ₐ[ℂ] _) := ⟨_, hgen _ ((isInvariant_shearGroup_iff f).2 hf), rfl⟩
    rw [AlgHom.map_adjoin, θ.symm_apply_apply] at h
    rw [Finset.coe_image]
    exact h

end MathlibExt.Algebra.InvariantRingFiniteGenerationHilbertProblem14Wanted
