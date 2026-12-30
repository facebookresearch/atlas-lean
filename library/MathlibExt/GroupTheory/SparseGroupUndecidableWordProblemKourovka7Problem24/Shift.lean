/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.WordProblemSolvableShared
public import Mathlib.GroupTheory.Commutator.Basic
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.Computability.Halting
import Mathlib.Computability.Primrec.List
import Mathlib.Computability.Reduce
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.Abelianization.Defs
import Mathlib.Tactic.Group
import Mathlib.Tactic.LinearCombination

/-!
# A shift group with undecidable word problem

Use the triangular coordinates and signed probes of
`MathlibExt.GroupTheory.SolubleRightOrderableWordProblemKourovka17Problem28`, here over the
field of three elements. This gives a base of exponent three and central second derived group.
-/

namespace SparseShift

open MathlibExt.GroupTheory.WordProblemSolvableShared LaurentPolynomial
open scoped commutatorElement

noncomputable section

private abbrev R := LaurentPolynomial (ZMod 3)

private structure Triangular (P : R →+ R) where
  t : ℤ
  x : R
  y : R
  z : R

variable {P : R →+ R}

private theorem tri_ext {a b : Triangular P} (ht : a.t = b.t) (hx : a.x = b.x)
    (hy : a.y = b.y) (hz : a.z = b.z) : a = b := by
  cases a
  cases b
  congr

private def twist (i : ℤ) (f : R) := T i * f

@[local simp] private lemma twist_zero (f : R) : twist 0 f = f := by simp [twist]
@[local simp] private lemma twist_zero_right (i : ℤ) : twist i 0 = 0 := by simp [twist]
@[local simp] private lemma twist_neg (i : ℤ) (f : R) : twist i (-f) = -twist i f := by
  simp [twist]
@[local simp] private lemma twist_add (i : ℤ) (f g : R) :
    twist i (f + g) = twist i f + twist i g := by simp [twist, mul_add]
@[local simp] private lemma twist_twist (i j : ℤ) (f : R) :
    twist i (twist j f) = twist (i + j) f := by simp only [twist, T_add, mul_assoc]

private lemma twist_pair (i j : ℤ) (f g : R) :
    twist (-i) f * twist (i + j) g = f * twist j g := by
  have h : (T (-i) : R) * T (i + j) = T j := by rw [← T_add]; congr 1; abel
  simp only [twist]
  linear_combination f * g * h

private instance triMul : Mul (Triangular P) where
  mul a b := ⟨a.t + b.t, a.x + twist (-a.t) b.x, a.y + twist a.t b.y,
    a.z + b.z + P (a.x * twist a.t b.y)⟩

private instance triOne : One (Triangular P) := ⟨⟨0, 0, 0, 0⟩⟩

private instance triInv : Inv (Triangular P) where
  inv a := ⟨-a.t, -twist a.t a.x, -twist (-a.t) a.y, -a.z + P (a.x * a.y)⟩

@[local simp] private lemma mul_t (a b : Triangular P) : (a * b).t = a.t + b.t := rfl
@[local simp] private lemma mul_x (a b : Triangular P) :
    (a * b).x = a.x + twist (-a.t) b.x := rfl
@[local simp] private lemma mul_y (a b : Triangular P) :
    (a * b).y = a.y + twist a.t b.y := rfl
@[local simp] private lemma mul_z (a b : Triangular P) :
    (a * b).z = a.z + b.z + P (a.x * twist a.t b.y) := rfl
@[local simp] private lemma one_t : (1 : Triangular P).t = 0 := rfl
@[local simp] private lemma one_x : (1 : Triangular P).x = 0 := rfl
@[local simp] private lemma one_y : (1 : Triangular P).y = 0 := rfl
@[local simp] private lemma one_z : (1 : Triangular P).z = 0 := rfl

private instance triGroup : Group (Triangular P) where
  mul_assoc a b c := by
    apply tri_ext
    · exact add_assoc ..
    · simp [add_assoc, add_comm (-b.t) (-a.t)]
    · simp [add_assoc]
    · simp only [mul_z, mul_x, mul_t, mul_y, twist_add, twist_twist, add_mul, mul_add, map_add,
        twist_pair]
      abel
  one_mul a := by apply tri_ext <;> simp
  mul_one a := by apply tri_ext <;> simp
  inv_mul_cancel a := by
    apply tri_ext
    · exact neg_add_cancel _
    · change -_ + twist (- -a.t) _ = 0
      simp
    · exact neg_add_cancel _
    · change (-a.z + P (a.x * a.y)) + a.z + P (-twist a.t a.x * twist (-a.t) a.y) = 0
      have h := twist_pair (-a.t) 0 a.x a.y
      simp only [neg_neg, add_zero, twist_zero] at h
      simp [h, add_comm]

private def shiftHom : Triangular P →* Multiplicative ℤ where
  toFun a := Multiplicative.ofAdd a.t
  map_one' := rfl
  map_mul' _ _ := rfl

private lemma cube (x : Triangular P) (hx : x.t = 0) : x ^ 3 = 1 := by
  have triple (a : R) : a + a + a = 0 := by
    have hz : (3 : R) = 0 := by
      simpa only [map_ofNat, map_zero] using
        congrArg (algebraMap (ZMod 3) R) (show (3 : ZMod 3) = 0 by decide)
    linear_combination a * hz
  rw [pow_succ, sq]
  apply tri_ext
  · simp [hx]
  · simp [hx, triple]
  · simp [hx, triple]
  simp only [mul_z, mul_x, mul_t, hx, zero_add, neg_zero, twist_zero, add_mul, map_add, one_z]
  calc
    _ = x.z + x.z + x.z + (P (x.x * x.y) + P (x.x * x.y) + P (x.x * x.y)) := by abel
    _ = _ := by rw [triple, triple, add_zero]

private lemma central (x y z : Triangular P) (hx : x.t = 0) (hy : y.t = 0) :
    Commute ⁅x, y⁆ z := by
  let u : Triangular P := ⟨0, 0, 0, P (x.x * y.y) - P (y.x * x.y)⟩
  have h : x * y = u * (y * x) := by
    apply tri_ext <;> simp [hx, hy, u, add_comm]
  have he : ⁅x, y⁆ = u := by
    rw [commutatorElement_def, h]
    group
  rw [he]
  change u * z = z * u
  apply tri_ext <;> simp [u, add_comm]

-- The mask removes precisely the coefficients whose indices, converted to naturals, lie in K.
-- The probe has just one central monomial before masking, at the requested natural index.
private def mask (K : ℕ → Prop) : R →+ R := by
  classical
  let f := Finsupp.filterAddHom (M := ZMod 3) (fun i : ℤ => ¬K i.toNat)
  exact AddMonoidAlgebra.coeffAddEquiv.symm.toAddMonoidHom.comp
    (f.comp AddMonoidAlgebra.coeffAddEquiv.toAddMonoidHom)

private def basis (i : Fin 3) : Triangular P :=
  if i = 0 then ⟨1, 0, 0, 0⟩ else if i = 1 then ⟨0, 1, 0, 0⟩ else ⟨0, 0, 1, 0⟩

private def shifted (n : ℕ) : Word 3 :=
  List.replicate n (0, true) ++ [(2, true)] ++ List.replicate n (0, false)

private def probe (n : ℕ) : Word 3 :=
  [(1, true)] ++ shifted n ++ [(1, false)] ++ FreeGroup.invRev (shifted n)

private def diag (i : ℤ) : Triangular P := ⟨i, 0, 0, 0⟩

private lemma diag_pow (i : ℤ) (n : ℕ) : (diag (P := P) i) ^ n = diag (n * i) := by
  induction n with
  | zero => apply tri_ext <;> simp [diag]
  | succ n ih => rw [pow_succ, ih]; apply tri_ext <;> simp [diag, add_mul]

private lemma eval_shifted (n : ℕ) : FreeGroup.lift (basis (P := P)) (FreeGroup.mk (shifted n)) =
    ⟨0, 0, T n, 0⟩ := by
  simp only [FreeGroup.lift_mk, shifted, List.map_append, List.prod_append, List.map_replicate,
    List.prod_replicate, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
    Bool.cond_true, Bool.cond_false, mul_one]
  have hpos : basis (P := P) 0 = diag 1 := rfl
  have hneg : (basis (P := P) 0)⁻¹ = diag (-1) := by
    apply tri_ext <;> simp [basis, diag, Inv.inv]
  rw [hneg, hpos, diag_pow, diag_pow]
  apply tri_ext <;> simp [basis, diag, twist]

private lemma probe_iff (K : ℕ → Prop) (n : ℕ) :
    FreeGroup.lift (basis (P := mask K)) (FreeGroup.mk (probe n)) = 1 ↔ K n := by
  classical
  have he : FreeGroup.lift (basis (P := mask K)) (FreeGroup.mk (probe n)) =
      ⟨0, 0, 0, mask K (T n)⟩ := by
    simp only [probe, ← FreeGroup.mul_mk, ← FreeGroup.inv_mk, map_mul, map_inv, eval_shifted]
    apply tri_ext <;> simp [FreeGroup.lift_mk, basis, Inv.inv]
  rw [he]
  constructor
  · intro h
    have hz := congrArg (fun a : Triangular (mask K) => a.z.coeff n) h
    change (if ¬K (n : ℤ).toNat then (T (R := ZMod 3) n).coeff n else 0) = 0 at hz
    simpa using hz
  · intro h
    refine tri_ext rfl rfl rfl ?_
    apply LaurentPolynomial.ext
    intro i
    change (if ¬K i.toNat then (T (R := ZMod 3) n).coeff i else 0) = 0
    by_cases hi : (n : ℤ) = i
    · simp [← hi, h]
    · simp [hi]

open Primrec in
private lemma pr_probe : Primrec probe := by
  have rep (a : Fin 3 × Bool) : Primrec fun n : ℕ => List.replicate n a := by
    simpa using Primrec.list_map Primrec.list_range (Primrec₂.const a)
  have hs : Primrec shifted := list_append.comp (list_append.comp (rep (0, true))
    (const [(2, true)])) (rep (0, false))
  have hinv : Primrec (FreeGroup.invRev (α := Fin 3)) :=
    list_reverse.comp (list_map .id ((fst.pair (Primrec.not.comp snd)).comp₂ Primrec₂.right))
  exact list_append.comp (list_append.comp (list_append.comp (const [(1, true)]) hs)
    (const [(1, false)])) (hinv.comp hs)

/-- A three-generator group with insoluble word problem in which cubes of derived words
vanish and commutators of derived words are central. -/
public theorem exists_group : ∃ (G : Type) (_ : Group G) (φ : FreeGroup (Fin 3) →* G),
    Function.Surjective φ ∧ ¬ WordProblemSolvable φ ∧
    ∀ f : FreeGroup ℕ →* G, ∀ x ∈ commutator (FreeGroup ℕ),
      f x ^ 3 = 1 ∧ ∀ y ∈ commutator (FreeGroup ℕ), ∀ z, Commute ⁅f x, f y⁆ (f z) := by
  let K (n : ℕ) := ((Denumerable.ofNat Nat.Partrec.Code n).eval 0).Dom
  let φ := FreeGroup.lift (basis (P := mask K))
  refine ⟨φ.range, inferInstance, φ.rangeRestrict, φ.rangeRestrict_surjective, ?_, ?_⟩
  · intro hc
    apply ComputablePred.halting_problem 0
    apply ComputablePred.computable_of_manyOneReducible _ hc
    refine ⟨fun c => probe (Encodable.encode c), (pr_probe.comp Primrec.encode).to_comp,
      fun c => ?_⟩
    have h : K (Encodable.encode c) ↔ (c.eval 0).Dom := by simp [K]
    refine h.symm.trans ((probe_iff K (Encodable.encode c)).symm.trans ?_)
    exact ⟨fun hw => Subtype.ext hw, congrArg Subtype.val⟩
  · intro f x hx
    let g := φ.range.subtype.comp f
    have zero (y) (hy : y ∈ commutator (FreeGroup ℕ)) : (g y).t = 0 :=
      Group.Abelianization.commutator_le_ker (shiftHom.comp g) hy
    refine ⟨Subtype.ext (cube (g x) (zero x hx)), fun y hy z => ?_⟩
    exact Subtype.ext (central (g x) (g y) (g z) (zero x hx) (zero y hy)).eq

end

end SparseShift
