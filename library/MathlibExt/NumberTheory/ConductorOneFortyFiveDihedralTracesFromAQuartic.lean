/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.GroupTheory.SpecificGroups.Dihedral
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
public import Mathlib.RingTheory.Polynomial.Cyclotomic.Factorization
import Mathlib

/-! # Quartic reductions and the dihedral plane of conductor 145 -/

namespace MetaMathlibExt

open DihedralGroup Matrix Finset Polynomial

private abbrev G :=
  DihedralGroup 4

private def R : Matrix (Fin 2) (Fin 2) ℤ :=
  !![0, -1; 1, 0]

private def S : Matrix (Fin 2) (Fin 2) ℤ :=
  !![1, 0; 0, -1]

private def op : G → Matrix (Fin 2) (Fin 2) ℤ
  | .r i => R ^ i.val
  | .sr i => S * R ^ i.val

private def act : G → ZMod 4 → ZMod 4
  | .r i, x => x + i
  | .sr i, x => -(x + i)

private def fixed (g : G) :=
  (univ.filter fun x ↦ act g x = x).card

private def square (p a : ℕ) :=
  (List.range p).any fun r ↦ r * r % p = a % p

private def roots (p : ℕ) :=
  (range p).filter fun x ↦ (x ^ 4 + x + 1) % p = (x ^ 3 + 3 * x ^ 2) % p

private def traceAt (p : ℕ) : ℤ :=
  if p = 5 ∨ p = 29 then -1
  else
    if p = 2 then 0
    else if square p 5 && square p 29 then (if (roots p).card = 4 then 2 else -2) else 0

private theorem traceRule (g : G) :
    (op g).trace = if g = .r 0 ∨ g = .r 2 then (if fixed g = 4 then 2 else -2) else 0 := by
  revert g; decide +kernel

private theorem ram (i : ZMod 4) (g : G) (h : g * (.sr i) = (.sr i) * g) (h1 : g ≠ 1)
    (hi : g ≠ .sr i) : ∀ v : Fin 2 → ℤ, (op (.sr i)).mulVec v = v → (op g).mulVec v = -v := by
  have H : op g = -1 ∨ op g = -op (.sr i) :=
    (by decide +kernel :
        ∀ i : ZMod 4,
          ∀ g : G,
            g * (.sr i) = (.sr i) * g → g ≠ 1 → g ≠ .sr i → op g = -1 ∨ op g = -op (.sr i))
      i g h h1 hi
  intro v hv; rcases H with e | e
  · rw [e, Matrix.neg_mulVec, Matrix.one_mulVec]
  · rw [e, Matrix.neg_mulVec, hv]

private def dir (i : ZMod 4) : Fin 2 → ℤ :=
  ![![1, 0], ![1, -1], ![0, 1], ![1, 1]] (⟨i.val, ZMod.val_lt i⟩ : Fin 4)

private theorem fixedLine (i : ZMod 4) (v : Fin 2 → ℤ) :
    (op (.sr i)).mulVec v = v ↔ ∃ k : ℤ, v = k • dir i := by
  constructor
  · intro h
    have a := congrFun h 0; have b := congrFun h 1
    rcases (by decide +kernel : ∀ j : ZMod 4, j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3) i with rfl |
      rfl | rfl | rfl
    · have m : op (.sr 0) = !![1, 0; 0, -1] := by decide +kernel
      have d : dir 0 = ![1, 0] := by decide +kernel
      rw [m] at a b; use v 0; rw [d]; funext j
      fin_cases j <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two] at *; omega
    · have m : op (.sr 1) = !![0, -1; -1, 0] := by decide +kernel
      have d : dir 1 = ![1, -1] := by decide +kernel
      rw [m] at a b; use v 0; rw [d]; funext j
      fin_cases j <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two] at *; omega
    · have m : op (.sr 2) = !![-1, 0; 0, 1] := by decide +kernel
      have d : dir 2 = ![0, 1] := by decide +kernel
      rw [m] at a b; use v 1; rw [d]; funext j
      fin_cases j <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two] at *; omega
    · have m : op (.sr 3) = !![0, 1; 1, 0] := by decide +kernel
      have d : dir 3 = ![1, 1] := by decide +kernel
      rw [m] at a b; use v 0; rw [d]; funext j
      fin_cases j <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two] at *; omega
  · rintro ⟨k, rfl⟩
    have e := (by decide +kernel : ∀ i : ZMod 4, (op (.sr i)).mulVec (dir i) = dir i) i
    rw [Matrix.mulVec_smul, e]

private theorem irr2 :
    Irreducible (X ^ 4 - X ^ 3 - 3 * X ^ 2 + X + 1 : Polynomial (ZMod 2)) := by
  let prime5 : Fact (Nat.Prime 5) := ⟨by decide⟩
  have e :
    (X ^ 4 - X ^ 3 - 3 * X ^ 2 + X + 1 : Polynomial (ZMod 2)) = cyclotomic 5 (ZMod 2) := by
    rw [cyclotomic_prime]; norm_num [Finset.sum_range_succ];
    have h : (2 : Polynomial (ZMod 2)) = 0 := by
      simpa only [map_ofNat, map_zero] using
        congrArg (Polynomial.C : ZMod 2 →+* Polynomial (ZMod 2))
          (by decide : (2 : ZMod 2) = 0)
    linear_combination -(X ^ 3 + 2 * X ^ 2) * h
  rw [e];
  apply ZMod.irreducible_of_dvd_cyclotomic_of_natDegree (p := 2) (n := 5) (by decide) dvd_rfl
  rw [natDegree_cyclotomic]; change 4 = orderOf _; symm; rw [orderOf_eq_iff (by decide)]
  exact ⟨by decide +kernel, fun m hm nz ↦ by interval_cases m <;> decide +kernel⟩

private theorem square_iff (p a : ℕ) [NeZero p] : square p a = true ↔ IsSquare (a : ZMod p) := by
  simp only [square, List.any_eq_true, List.mem_range, decide_eq_true_eq]; constructor
  · rintro ⟨r, hr, eq⟩; use (r : ZMod p); apply ZMod.val_injective;
    rw [ZMod.val_natCast, ZMod.val_mul]; simp [ZMod.val_natCast, Nat.mod_eq_of_lt hr] at *;
    omega
  · rintro ⟨r, h⟩; refine ⟨r.val, ZMod.val_lt r, ?_⟩
    have H := congrArg ZMod.val h; rw [ZMod.val_natCast, ZMod.val_mul] at H; exact H.symm

private theorem rootCard (p : ℕ) [NeZero p] :
    (roots p).card =
      (univ.filter fun x : ZMod p ↦ x ^ 4 - x ^ 3 - 3 * x ^ 2 + x + 1 = 0).card := by
  have eq (x : ℕ) :
    (x ^ 4 + x + 1) % p = (x ^ 3 + 3 * x ^ 2) % p ↔
      (x : ZMod p) ^ 4 - x ^ 3 - 3 * x ^ 2 + x + 1 = 0 := by
    rw [← ZMod.natCast_eq_natCast_iff']; push_cast
    constructor <;> intro h <;> linear_combination h
  apply card_bij (s := roots p) (fun (x : ℕ) _ ↦ (x : ZMod p))
  · intro x hx; exact mem_filter.mpr ⟨mem_univ _, (eq x).mp (mem_filter.mp hx).2⟩
  · intro x hx y hy h; have X := mem_range.mp (mem_filter.mp hx).1;
    have Y := mem_range.mp (mem_filter.mp hy).1
    simpa only [ZMod.val_natCast, Nat.mod_eq_of_lt X, Nat.mod_eq_of_lt Y] using
      congrArg ZMod.val h
  · intro y hy;
    refine
      ⟨y.val, mem_filter.mpr ⟨mem_range.mpr (ZMod.val_lt _), (eq _).mpr ?_⟩,
        ZMod.natCast_zmod_val _⟩
    simpa using (mem_filter.mp hy).2

/-- **The dihedral Frobenius traces of conductor 145**

Use the standard square representation for the splitting field of
$f=X^4-X^3-3X^2+X+1$. The class-field inputs are the dihedral group of order eight,
its action on the four roots, and the central fixed field $\mathbb Q(\sqrt5,\sqrt{29})$.
At an odd unramified prime $p$ the trace vanishes unless both 5 and 29 are squares.
In that case the trace is 2 if $f$ has four roots modulo $p$, and $-2$ otherwise.
At $p=2$ the reduction is irreducible. At each of 5 and 29 the local degrees are $e=f=g=2$,
with reflection inertia, so every nontrivial residue Frobenius acts by $-1$ on the fixed line.
The nonzero prime traces through 139 are $a_5=a_{29}=-1$, $a_{59}=a_{71}=-2$ and
$a_{109}=a_{139}=2$. These are Artin traces; at a good prime the analytic Hecke eigenvalue is
$a_p/\sqrt p$.

Source: Kevin Buzzard, [Explicit Maass forms](https://www.ma.imperial.ac.uk/~buzzard/maths/research/notes/explicit_maass_forms.pdf#page=6),
§3.1, p. 6. The finite trace computation uses reduction of the quartic and the square action;
no numerical test of automorphy is required. -/
public theorem conductor_one_forty_five_dihedral_traces_from_a_quartic :
    let R : Matrix (Fin 2) (Fin 2) ℤ := !![0, -1; 1, 0]
    let S : Matrix (Fin 2) (Fin 2) ℤ := !![1, 0; 0, -1]
    let M : DihedralGroup 4 → Matrix (Fin 2) (Fin 2) ℤ := fun g ↦
      match g with
      | .r i => R ^ i.val
      | .sr i => S * R ^ i.val
    let fc (g : DihedralGroup 4) :=
      (univ.filter fun x : ZMod 4 ↦
          (match g with
            | .r i => x + i
            | .sr i => -(x + i)) =
            x).card
    let tr (p : ℕ) : ℤ :=
      if p = 5 ∨ p = 29 then -1
      else
        if p = 2 then 0
        else
          if
              ((List.range p).any fun r ↦ r * r % p = 5 % p) &&
                ((List.range p).any fun r ↦ r * r % p = 29 % p) then
            (if
                ((range p).filter fun x ↦
                      (x ^ 4 + x + 1) % p = (x ^ 3 + 3 * x ^ 2) % p).card =
                  4 then
              2
            else -2)
          else 0
    (∀ g h, M (g * h) = M g * M h) ∧
      (∀ g,
          (M g).det =
            match g with
            | .r _ => 1
            | .sr _ => -1) ∧
        Irreducible (X ^ 4 - X ^ 3 - 3 * X ^ 2 + X + 1 : Polynomial (ZMod 2)) ∧
          (∀ (p : ℕ) [Fact p.Prime],
              p ≠ 2 →
                p ≠ 5 →
                  p ≠ 29 →
                    ∀ g : DihedralGroup 4,
                      ((g = .r 0 ∨ g = .r 2) ↔
                          IsSquare (5 : ZMod p) ∧ IsSquare (29 : ZMod p)) →
                        (univ.filter fun x : ZMod p ↦
                                x ^ 4 - x ^ 3 - 3 * x ^ 2 + x + 1 = 0).card =
                            fc g →
                          (M g).trace = tr p) ∧
            (∀ g : DihedralGroup 4, g ^ 2 ≠ 1 → (M g).trace = 0) ∧
              (∀ i : ZMod 4,
                  ∃ w : Fin 2 → ℤ,
                    w ≠ 0 ∧ ∀ v, (M (.sr i)).mulVec v = v ↔ ∃ k : ℤ, v = k • w) ∧
                (∀ (i : ZMod 4) (g : DihedralGroup 4),
                    g * (.sr i) = (.sr i) * g →
                      g ≠ 1 →
                        g ≠ .sr i →
                          ∀ v : Fin 2 → ℤ, (M (.sr i)).mulVec v = v → (M g).mulVec v = -v) ∧
                  ∀ p : Fin 140,
                    p.val.Prime →
                      tr p.val =
                        (if p.val = 5 ∨ p.val = 29 then -1
                        else
                          if p.val = 59 ∨ p.val = 71 then -2
                          else if p.val = 109 ∨ p.val = 139 then 2 else 0) := by
  intro R S M fc tr
  refine
    ⟨by decide +kernel, by decide +kernel, irr2, ?_, by decide +kernel, ?_, ram, by
      decide +kernel⟩
  swap
  · intro i; exact ⟨dir i, (by decide +kernel : ∀ j, dir j ≠ 0) i, fixedLine i⟩
  intro p inst h2 h5 h29 g center rootsEq
  change (op g).trace = traceAt p
  rw [traceRule, traceAt, ite_eq_right (not_or.mpr ⟨h5, h29⟩), ite_eq_right h2]
  have e : (square p 5 && square p 29) = true ↔ g = .r 0 ∨ g = .r 2 := by
    rw [Bool.and_eq_true, square_iff, square_iff]; exact center.symm
  have same : fc g = fixed g := by cases g <;> rfl
  have c : (roots p).card = fixed g := (rootCard p).trans (rootsEq.trans same)
  rw [c]; simp only [e]

end MetaMathlibExt
