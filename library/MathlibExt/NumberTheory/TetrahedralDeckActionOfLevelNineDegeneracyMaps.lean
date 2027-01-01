/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.FieldTheory.RatFunc.IntermediateField
public import Mathlib.GroupTheory.SpecificGroups.Alternating
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import Mathlib.Tactic

/-!
# The two degeneracy maps at level nine and their tetrahedral cusp action
-/

namespace LevelNineCover
open Polynomial Finset IntermediateField
private abbrev down {K : Type*} [Field K] (u : K) : K :=
  (u + 3) ^ 3 - 27

private abbrev up {K : Type*} [Field K] (u : K) : K :=
  u ^ 3 / (u ^ 2 + 9 * u + 27)

private abbrev inv {K : Type*} [Field K] (u : K) : K :=
  27 / u

private lemma fricke {K : Type*} [Field K] [CharZero K] (u : K) (un : u ≠ 0)
    (ok : u ^ 2 + 9 * u + 27 ≠ 0) : up u = 729 / down (inv u) := by
  dsimp [up, inv, down]
  have ne : (27 / u + 3) ^ 3 - 27 ≠ 0 := by
    intro eq; field_simp at eq; apply ok
    linear_combination (norm := ring_nf) eq / 729
  apply (div_eq_div_iff ok ne).mpr; field_simp; ring

private lemma jet (b c d : ℚ)
    (data :
      (X : ℚ[X]) ^ 4 ∣
        let A : ℚ[X] := 1 - 3 * X + 5 * X ^ 3
        A ^ 3 + C b * X * A ^ 2 + C c * X ^ 2 * A + C d * X ^ 3 - (1 - 12 * X ^ 3)) :
    b = 9 ∧ c = 27 ∧ d = 0 := by
  let D : ℚ[X] :=
    C (b - 9) * X + C (27 - 6 * b + c) * X ^ 2 + C (-12 + 9 * b - 3 * c + d + 12) * X ^ 3
  have h : X ^ 4 ∣ D := by
    let R : ℚ[X] := 1 - 3 * X + 5 * X ^ 3
    change
      X ^ 4 ∣
        R ^ 3 + C b * X * R ^ 2 + C c * X ^ 2 * R + C d * X ^ 3 - (1 - 12 * X ^ 3) at data
    obtain ⟨v, h⟩ := data
    refine
      ⟨v -
          (-90 + 135 * X + 75 * X ^ 2 - 225 * X ^ 3 + 125 * X ^ 5 +
              C b * (10 - 30 * X + 25 * X ^ 3) +
            C c * (5 * X)),
        ?_⟩
    dsimp [D, R] at *; simp only [map_sub, map_add, map_mul, map_neg, map_ofNat]
    linear_combination (norm := ring_nf) h
  have small (n : ℕ) (hn : n < 4) : D.coeff n = 0 := Polynomial.X_pow_dvd_iff.mp h n hn
  have x := small 1 (by decide); have y := small 2 (by decide)
  have z := small 3 (by decide)
  simp only [D, coeff_add, coeff_C_mul, coeff_X_pow, coeff_X] at x y z; norm_num at x y z
  exact ⟨by linarith, by linarith, by linarith⟩

private lemma oddRat (x y : RatFunc ℚ) (h : x ^ 3 = y ^ 3) : x = y := by
  let f := algebraMap ℚ[X] (RatFunc ℚ)
  have nz (p : ℚ[X]) (hn : p ≠ 0) : f p ≠ 0 := fun e =>
    hn ((IsFractionRing.injective ℚ[X] (RatFunc ℚ)) (e.trans (map_zero f).symm))
  have eq : x.num ^ 3 * y.denom ^ 3 = y.num ^ 3 * x.denom ^ 3 := by
    apply (IsFractionRing.injective ℚ[X] (RatFunc ℚ)); change f _ = f _
    rw [map_mul, map_mul, map_pow, map_pow, map_pow, map_pow]; have e := h
    rw [← RatFunc.num_div_denom x, ← RatFunc.num_div_denom y, div_pow, div_pow] at e
    exact
      (div_eq_div_iff (pow_ne_zero _ (nz _ x.denom_ne_zero))
            (pow_ne_zero _ (nz _ y.denom_ne_zero))).mp
        e
  have p : x.num * y.denom = y.num * x.denom := by
    apply Polynomial.funext; intro t
    have v := congrArg (Polynomial.eval t) eq; simp only [eval_mul, eval_pow] at v
    rw [eval_mul, eval_mul]; apply (Odd.strictMono_pow (by decide : Odd 3)).injective
    simpa only [mul_pow] using v
  rw [← RatFunc.num_div_denom x, ← RatFunc.num_div_denom y,
    div_eq_div_iff (nz _ x.denom_ne_zero) (nz _ y.denom_ne_zero), ← map_mul, ← map_mul, p]

private lemma cubicFiber {K : Type*} [Field K] (z : K) (root : z ^ 2 + z + 1 = 0)
    (x y : K) : down x = down y ↔ x = y ∨ x = z * (y + 3) - 3 ∨ x = z ^ 2 * (y + 3) - 3 := by
  have z3 : z ^ 3 = 1 := by linear_combination (z - 1) * root
  have e :
    (x - y) * (x - (z * (y + 3) - 3)) * (x - (z ^ 2 * (y + 3) - 3)) = down x - down y := by
    dsimp [down]
    linear_combination (norm := ring_nf)
      -(x + 3) ^ 2 * (y + 3) * root + (x + 3) * (y + 3) ^ 2 * (root + z3) -
        (y + 3) ^ 3 * (z3)
  rw [← sub_eq_zero, ← e, mul_eq_zero, mul_eq_zero, sub_eq_zero, sub_eq_zero,
    sub_eq_zero]
  tauto

private def turn {K : Type*} [Field K] (z : K) : Option K → Option K :=
  Option.map (fun u => z * (u + 3) - 3)

private def flip {K : Type*} [Field K] [DecidableEq K] : Option K → Option K
  | none => some 0
  | some u => if u = 0 then none else some (inv u)

private def label {K : Type*} [Field K] (z : K) : Fin 4 → Option K :=
  ![none, some 0, some (3 * z - 3), some (3 * z ^ 2 - 3)]

private def s : Equiv.Perm (Fin 4) :=
  Equiv.swap 1 2 * Equiv.swap 2 3

private def w : Equiv.Perm (Fin 4) :=
  Equiv.swap 0 1 * Equiv.swap 2 3

private def t : Equiv.Perm (Fin 4) :=
  w * s * w

private lemma tetra :
    Subgroup.closure ({ s, t } : Set (Equiv.Perm (Fin 4))) = alternatingGroup (Fin 4) := by
  let H := Subgroup.closure ({ s, t } : Set (Equiv.Perm (Fin 4)))
  have hs : s ∈ H := Subgroup.subset_closure (by simp)
  have ht : t ∈ H := Subgroup.subset_closure (by simp)
  apply le_antisymm
  · apply (Subgroup.closure_le _).mpr; rintro g (rfl | e)
    · exact (by decide +kernel : Equiv.Perm.sign s = 1)
    · obtain rfl : g = t := e; exact (by decide +kernel : Equiv.Perm.sign t = 1)
  · intro g hg; have sign : Equiv.Perm.sign g = 1 := hg
    have all :
      ∀ g : Equiv.Perm (Fin 4),
        Equiv.Perm.sign g = 1 →
          (∃ i : Fin 3, g = s ^ i.val) ∨ (∃ i j : Fin 3, g = s ^ i.val * t * s ^ j.val) :=
      by decide +kernel
    rcases all g sign with ⟨i, rfl⟩ | ⟨i, j, rfl⟩
    · exact H.pow_mem hs _
    · exact H.mul_mem (H.mul_mem (H.pow_mem hs _) ht) (H.pow_mem hs _)

private lemma cusp {K : Type*} [Field K] [CharZero K] [DecidableEq K] (z : K)
    (root : z ^ 2 + z + 1 = 0) :
    Function.Injective (label z) ∧
      (∀ i, turn z (label z i) = label z (s i)) ∧
        (∀ i, flip (label z i) = label z (w i)) := by
  let a := 3 * z - 3; let b := 3 * z ^ 2 - 3
  have z3 : z ^ 3 = 1 := by linear_combination (z - 1) * root
  have z1 : z ≠ 1 := by rintro rfl; norm_num at root
  have zab : a * b = 27 := by
    dsimp [a, b]
    linear_combination (norm := ring_nf) 9 * z3 - 9 * root
  have an : a ≠ 0 := fun h =>
    (by norm_num : (0 : K) ≠ 27) (by simpa only [h, zero_mul] using zab)
  have bn : b ≠ 0 := fun h =>
    (by norm_num : (0 : K) ≠ 27) (by simpa only [h, mul_zero] using zab)
  have ab : a ≠ b := by
    intro h; have zz : z = z ^ 2 := by dsimp [a, b] at h; linear_combination h / 3
    have eq : z * (z - 1) = 0 := by linear_combination -zz
    rcases mul_eq_zero.mp eq with e | e
    · rw [e] at root; norm_num at root
    · exact z1 (sub_eq_zero.mp e)
  have A : (3 * z - 3) ≠ 0 := an; have B : (3 * z ^ 2 - 3) ≠ 0 := bn
  have D : (3 * z - 3) ≠ (3 * z ^ 2 - 3) := ab
  constructor
  · intro i j
    fin_cases i <;> fin_cases j <;> simp [label, A, B, D, Ne.symm A, Ne.symm B, Ne.symm D]
  constructor
  · intro i; fin_cases i <;> simp [label, turn, s, Equiv.swap_apply_def] <;> ring_nf
    simp [z3]
  · have fa : 27 / a = b := (div_eq_iff an).mpr (by rw [mul_comm, zab])
    have fb : 27 / b = a := (div_eq_iff bn).mpr zab.symm; intro i
    fin_cases i <;>
      simp [label, flip, w, Equiv.swap_apply_def, A, B, inv,
        show 27 / (3 * z - 3) = 3 * z ^ 2 - 3 from fa,
        show 27 / (3 * z ^ 2 - 3) = 3 * z - 3 from fb]

private lemma degrees (K : Type*) [Field K] [CharZero K] :
    let x := RatFunc.X (K := K)
    Module.finrank K⟮down x⟯ (RatFunc K) = 3 ∧ Module.finrank K⟮up x⟯ (RatFunc K) = 3 := by
  classical
  intro x; let p : K[X] := X ^ 3; let q : K[X] := X ^ 2 + 9 * X + 27
  let g : K[X] := (X + 3) ^ 3 - 27; let f := algebraMap K[X] (RatFunc K)
  have gx : f g = down x := by simp [f, g, x, RatFunc.algebraMap_X, down, map_ofNat]
  have px : f p / f q = up x := by simp [f, p, q, x, RatFunc.algebraMap_X, up, map_ofNat]
  have nd : g.natDegree = 3 := by dsimp [g]; compute_degree!
  have qd : q.natDegree = 2 := by dsimp [q]; compute_degree!
  have mon : q.Monic := by dsimp [q]; monicity!
  have unit : IsCoprime (X : K[X]) q := by
    refine ⟨-C ((27 : K)⁻¹) * (X + 9), C ((27 : K)⁻¹), ?_⟩; dsimp [q]
    calc
      _ = C ((27 : K)⁻¹) * (27 : K[X]) := by ring
      _ = 1 := by rw [← map_ofNat C 27, ← map_mul, inv_mul_cancel₀ (by norm_num), map_one]
  have cop : IsCoprime p q := unit.pow_left
  have gcd : GCDMonoid.gcd p q = 1 := by
    rw [← _root_.normalize_gcd, normalize_eq_one]
    exact cop.isRelPrime (GCDMonoid.gcd_dvd_left ..) (GCDMonoid.gcd_dvd_right ..)
  constructor
  · rw [RatFunc.finrank_eq_max_natDegree, ← gx, RatFunc.num_algebraMap,
      RatFunc.denom_algebraMap, nd, natDegree_one]
    decide
  · rw [RatFunc.finrank_eq_max_natDegree, ← px, RatFunc.num_div,
      RatFunc.denom_div _ mon.ne_zero, gcd]
    simp only [EuclideanDomain.div_one, mon.leadingCoeff, inv_one, map_one, one_mul, qd,
      p, natDegree_X_pow]
    decide

private def F {K : Type*} [Field K] [DecidableEq K] (a : K) : Option K → Option K
  | none => some 0
  | some x => if x = 0 then none else some (a / x)

private def D {K : Type*} [Field K] : Option K → Option K :=
  Option.map down

private lemma fi {K : Type*} [Field K] [DecidableEq K] [CharZero K] :
    Function.Involutive (flip (K := K)) := by
  rintro (_ | u)
  · simp [flip]
  · by_cases h : u = 0 <;> simp [flip, inv, h]

private lemma invariance {K : Type*} [Field K] [DecidableEq K] [CharZero K] (z : K)
    (h : z ^ 2 + z + 1 = 0) :
    (∀ p : Option K, D (turn z p) = D p) ∧
      (∀ p : Option K,
        (F (729 : K) ∘ D ∘ flip) ((flip ∘ turn z ∘ flip) p) =
          (F (729 : K) ∘ D ∘ flip) p) := by
  have k (p : Option K) : D (turn z p) = D p := by
    cases p with
    | none => rfl
    | some u => exact congrArg some ((cubicFiber z h _ u).mpr (Or.inr (Or.inl rfl)))
  exact ⟨k, fun p => by simp only [Function.comp_apply, fi _, k]⟩

private lemma rational :
    (∀ u v : RatFunc ℚ, down u = down v → u = v) ∧
      ∀ u v : RatFunc ℚ,
        u ≠ 0 →
          v ≠ 0 → u ^ 2 + 9 * u + 27 ≠ 0 → v ^ 2 + 9 * v + 27 ≠ 0 → up u = up v → u = v := by
  have faithful (u v : RatFunc ℚ) (e : down u = down v) : u = v := by
    change (u + 3) ^ 3 - 27 = (v + 3) ^ 3 - 27 at e
    exact add_right_cancel (oddRat _ _ (sub_left_inj.mp e))
  refine ⟨faithful, ?_⟩; intro u v un vn ok1 ok2 eq
  rw [fricke _ un ok1, fricke _ vn ok2] at eq
  have inj (a : RatFunc ℚ) (ha : a ≠ 0) {p q : RatFunc ℚ} (e : a / p = a / q) : p = q :=
    by simp only [div_eq_mul_inv, mul_right_inj' ha, inv_inj] at e; exact e
  exact inj 27 (by norm_num) (faithful _ _ (inj 729 (by norm_num) eq))

/-- **The tetrahedral deck action of the two level-nine degeneracy maps.**
Use the cusp parameters given by the cube of the eta quotient of levels one
and nine and the twelfth power of the eta quotient of levels one and three.
In the first parameter $u$ the two maps are $u^3/(u^2+9u+27)$ and
$(u+3)^3-27$. Both have degree three. Use the eta transformation and cusp-order
comparisons: the second function has only a triple pole at infinity, and the
Fricke involutions on the two parameters are $27/u$ and $729/t$. The required
leading Fourier terms of $qu$ and $q^3t(3z)$ are respectively $1-3q+5q^3$
and $1-12q^3$ through degree three. They determine the three lower coefficients
of the monic cubic in $u$.

Over the field containing a primitive cube root of unity $z$, one cubic deck
generator is $u\mapsto z(u+3)-3$, the other its Fricke conjugate. They preserve
their respective maps, and act on the four cusps as distinct three-cycles
generating the alternating group. A fractional linear transformation is
determined by three points, so this permutation action is faithful. Over the
rationals neither cubic has a nonidentity deck transformation. The three
possibilities over the larger field are obtained by factoring the difference
of cubes, not by assuming the cubic maps are Galois over the rationals.

Source: J. S. Milne, [*Modular Functions and Modular Forms*](https://www.jmilne.org/math/CourseNotes/MF.pdf#page=88),
§6, Theorem 6.1, pp. 87–90; the modular curve maps on pp. 95–99 and the
product on p. 57. The level-nine formulas and deck action are deductions. -/
public theorem tetrahedral_deck_action_of_level_nine_degeneracy_maps :
    (∀ b c d : ℚ,
        (X : ℚ[X]) ^ 4 ∣
            (let A : ℚ[X] := 1 - 3 * X + 5 * X ^ 3
            A ^ 3 + C b * X * A ^ 2 + C c * X ^ 2 * A + C d * X ^ 3 - (1 - 12 * X ^ 3)) →
          b = 9 ∧ c = 27 ∧ d = 0) ∧
      (∀ (K : Type) [Field K] [CharZero K],
          let u := RatFunc.X (K := K)
          Module.finrank K⟮(u + 3) ^ 3 - 27⟯ (RatFunc K) = 3 ∧
            Module.finrank K⟮u ^ 3 / (u ^ 2 + 9 * u + 27)⟯ (RatFunc K) = 3) ∧
        (∀ u v : RatFunc ℚ, (u + 3) ^ 3 - 27 = (v + 3) ^ 3 - 27 → u = v) ∧
          (∀ u v : RatFunc ℚ,
              u ≠ 0 →
                v ≠ 0 →
                  u ^ 2 + 9 * u + 27 ≠ 0 →
                    v ^ 2 + 9 * v + 27 ≠ 0 →
                      u ^ 3 / (u ^ 2 + 9 * u + 27) = v ^ 3 / (v ^ 2 + 9 * v + 27) →
                        u = v) ∧
            ∀ (K : Type) [Field K] [CharZero K] [DecidableEq K] (z : K),
              z ^ 2 + z + 1 = 0 →
                let label : Fin 4 → Option K :=
                  ![none, some 0, some (3 * z - 3), some (3 * z ^ 2 - 3)]
                let rot := Option.map (fun u : K => z * (u + 3) - 3)
                let reciprocal (c : K) (p : Option K) : Option K :=
                  match p with
                  | none => some 0
                  | some u => if u = 0 then none else some (c / u)
                let w := reciprocal 27
                let D := Option.map (fun u : K => (u + 3) ^ 3 - 27)
                let U := reciprocal 729 ∘ D ∘ w
                (∀ u : K,
                    u ≠ 0 →
                      u ^ 2 + 9 * u + 27 ≠ 0 →
                        u ^ 3 / (u ^ 2 + 9 * u + 27) = 729 / ((27 / u + 3) ^ 3 - 27)) ∧
                  (∀ u v : K,
                      (u + 3) ^ 3 - 27 = (v + 3) ^ 3 - 27 ↔
                        u = v ∨ u = z * (v + 3) - 3 ∨ u = z ^ 2 * (v + 3) - 3) ∧
                    Function.Injective label ∧
                      (∀ p, D (rot p) = D p) ∧
                        (∀ p, U ((w ∘ rot ∘ w) p) = U p) ∧
                          ∃ a b : Equiv.Perm (Fin 4),
                            (∀ j, rot (label j) = label (a j)) ∧
                              (∀ j, (w ∘ rot ∘ w) (label j) = label (b j)) ∧
                                Subgroup.closure ({ a, b } : Set (Equiv.Perm (Fin 4))) =
                                  alternatingGroup (Fin 4) := by
  refine ⟨jet, degrees, rational.1, rational.2, ?_⟩
  intro K _ _ _ z root lab rot reci flip D U; obtain ⟨inj, r, f⟩ := cusp z root
  refine
    ⟨fricke, cubicFiber z root, inj, (invariance z root).1, (invariance z root).2, s, t,
      r, ?_, tetra⟩
  intro j
  change
    LevelNineCover.flip (turn z (LevelNineCover.flip (label z j))) =
      label z (w (s (w j)))
  rw [f, r, f]


end LevelNineCover
