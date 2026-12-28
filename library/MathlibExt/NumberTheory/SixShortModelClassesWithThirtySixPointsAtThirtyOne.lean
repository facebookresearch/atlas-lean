/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic

namespace MetaMathlibExt
namespace SchoofThirtySix
open Function WeierstrassCurve WeierstrassCurve.Affine
noncomputable section
public instance primeField : Fact (Nat.Prime 31) := ⟨by decide +kernel⟩
/-- The field $\mathbb F_{31}$, as `ZMod 31`. -/
public abbrev K := ZMod 31
/-- The Weierstrass curve over $\mathbb F_{31}$ with coefficients
$(a_1,a_2,a_3,a_4,a_6)=(0,0,0,a,b)$, that is, $y^2=x^3+ax+b$. -/
@[expose] public def W (a b : K) : WeierstrassCurve K := ⟨0,0,0,a,b⟩
/-- The affine model of `W a b`. -/
public abbrev E (a b : K) := (W a b).toAffine
private def pt (a b x y : K) [h : (E a b).IsElliptic] (q : y ^ 2 = x ^ 3 + a * x + b) :
    (E a b).Point :=
  Point.some x y (equation_iff_nonsingular.mp ((equation_iff ..).mpr (by simpa [W] using q)))
private def rt (x : K) : K :=
  ((#[0,30,23,0,29,25,0,21,16,28,17,0,0,0,18,0,27,0,24,22,19,0,0,0,0,26,0,0,20,0,0]
    : Array ℕ).getD x.val 0 : ℕ)
private def ys (v : K) : Finset K := if (rt v)^2=v then {rt v,-rt v} else ∅
private lemma ym (v y : K) : y∈ys v ↔ y^2=v := by
  by_cases h : (rt v)^2=v
  · rw [ys,ite_eq_left h]; simp only [Finset.mem_insert,Finset.mem_singleton];
    exact (sq_eq_sq_iff_eq_or_eq_neg (a:=y) (b:=rt v)).symm.trans (by rw [h])
  · rw [ys,ite_eq_right h]; simp only [Finset.notMem_empty,false_iff]; intro eq
    have all : ∀ t : K,(rt (t^2))^2=t^2 := by decide +kernel
    exact h (eq ▸ all y)
/-- $1+\sum_{x\in\mathbb F_{31}}\#\{y : y^2=x^3+ax+b\}$, the number of affine solutions of
$y^2=x^3+ax+b$ plus one for the point at infinity (computed from a table of square roots). -/
public def size (a b : K) := 1+∑ x : K,(ys (x^3+a*x+b)).card
attribute [local irreducible] rt
private lemma num (a b : K) [(E a b).IsElliptic] : Nat.card (E a b).Point=size a b := by
  classical
  have e : {v : K×K // (E a b).Equation v.1 v.2} ≃ (x : K) × ↥(ys (x^3+a*x+b)) :=
    { toFun := fun ⟨⟨x,y⟩,h⟩ => ⟨x,y,(ym ..).mpr (by simpa [equation_iff,W] using h)⟩
      invFun := fun ⟨x,y⟩ => ⟨(x,y.1),(equation_iff ..).mpr (by simpa [W] using (ym ..).mp y.2)⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [Nat.card_congr (E a b).pointEquiv]; change Nat.card (Option _) = _
  rw [Finite.card_option,Nat.card_congr e,Nat.card_sigma]
  simp [size,Nat.card_eq_fintype_card,add_comm]
private def cyc {G : Type*} [AddCommGroup G] {n : ℕ} (P : G) (h : n • P = 0) : ZMod n →+ G :=
  ZMod.lift n ⟨zmultiplesHom G P,by simpa using h⟩
private lemma cycv {G : Type*} [AddCommGroup G] {n : ℕ} [NeZero n] (P : G) (h : n • P = 0)
    (x : ZMod n) : cyc P h x=x.val • P := by
  have e : ((x.val:ℤ):ZMod n)=x := by simp
  calc
    _ = cyc P h ((x.val:ℤ):ZMod n) := congrArg _ e.symm
    _ = (x.val:ℤ) • P := ZMod.lift_coe ..
    _ = _ := natCast_zsmul ..
/-- The indices $0,\dots,5$ of the six classes. -/
public abbrev I := Fin 6
/-- The $A$-coefficients $0,1,1,1,1,3$ of the six least pairs. -/
public def A : I → K := ![0, 1, 1, 1, 1, 3]
/-- The $B$-coefficients $1,7,9,11,26,16$ of the six least pairs. -/
public def B : I → K := ![1, 7, 9, 11, 26, 16]
/-- The larger invariant factors $6,36,18,12,36,36$ of the six point groups. -/
public def large : I → ℕ := ![6, 36, 18, 12, 36, 36]
/-- The smaller invariant factors $6,1,2,3,1,1$ of the six point groups. -/
public def small : I → ℕ := ![6, 1, 2, 3, 1, 1]
/-- The class sizes $5,15,15,15,15,15$. -/
public def orbitSize : I → ℕ := ![5, 15, 15, 15, 15, 15]
/-- The $j$-invariants $0,26,28,29,21,18$ in $\mathbb F_{31}$ of the six least pairs. -/
public def invariant : I → K := ![0, 26, 28, 29, 21, 18]
/-- The numbers $4,2,4,2,2,2$ of points $P$ with $2P=0$ in the six point groups. -/
public def n2 : I → ℕ := ![4, 2, 4, 2, 2, 2]
/-- The numbers $9,3,3,9,3,3$ of points $P$ with $3P=0$ in the six point groups. -/
public def n3 : I → ℕ := ![9, 3, 3, 9, 3, 3]
/-- The set of pairs $(u^4A_i,u^6B_i)$ for nonzero $u\in\mathbb F_{31}$. -/
public def orbit (i : I) := ((Finset.univ.erase (0 : K)).image
  (fun u => (u ^ 4 * A i, u ^ 6 * B i)))
/-- The discriminant condition $4a^3+27b^2\ne0$. -/
public def good (a b : K) := 4 * a ^ 3 + 27 * b ^ 2 ≠ 0
/-- The group of points of `E (A i) (B i)`: the point at infinity and the affine
solutions. -/
public abbrev G (i : I) := (E (A i) (B i)).Point
private local instance isEll (i : I) : (E (A i) (B i)).IsElliptic := (isElliptic_iff _).mpr
  (isUnit_iff_ne_zero.mpr ((by decide +kernel : ∀ i : I, (W (A i) (B i)).Δ ≠ 0) i))
private def px : I → K := ![1, 1, 0, 6, 4, 1]
private def py : I → K := ![8, 3, 3, 4, 1, 12]
/-- The affine point $(x,y)$ of `G i` equal to $(1,8),(1,3),(0,3),(6,4),(4,1),(1,12)$ for
$i=0,\dots,5$. -/
public def bigPoint (i : I) : G i := pt _ _ (px i) (py i) ((by decide +kernel :
  ∀ i : I, py i ^ 2 = px i ^ 3 + A i * px i + B i) i)
private def sx : I → K := ![2, 0, 20, 13, 0, 0]
private def sy : I → K := ![3, 0, 0, 12, 0, 0]
/-- The point at infinity when `small i` $=1$; otherwise the affine point $(2,3)$, $(20,0)$ or
$(13,12)$ of `G i`, for $i=0,2,3$. -/
public def smallPoint (i : I) : G i :=
  if h : small i = 1 then 0 else pt _ _ (sx i) (sy i) ((by decide +kernel :
    ∀ i : I, small i ≠ 1 → sy i ^ 2 = sx i ^ 3 + A i * sx i + B i) i h)
/-- The group $\mathbb Z/\mathrm{large}_i\times\mathbb Z/\mathrm{small}_i$. -/
public abbrev H (i : I) := ZMod (large i) × ZMod (small i)
private instance neLarge (i : I) : NeZero (large i) := ⟨(by decide : ∀ i : I, large i ≠ 0) i⟩
private instance neSmall (i : I) : NeZero (small i) := ⟨(by decide : ∀ i : I, small i ≠ 0) i⟩
private def hom (i : I) : H i →+ G i :=
  (cyc (bigPoint i) ((by decide +kernel : ∀ i : I, large i • bigPoint i = 0) i)).coprod
    (cyc (smallPoint i) ((by decide +kernel : ∀ i : I, small i • smallPoint i = 0) i))
private lemma image (i : I) (z : H i) :
    hom i z = z.1.val • bigPoint i + z.2.val • smallPoint i := by
  rw [hom, AddMonoidHom.coprod_apply, cycv, cycv]
private lemma cardG (i : I) : Nat.card (G i) = 36 :=
  (num _ _).trans ((by decide +kernel : ∀ j : I, size (A j) (B j) = 36) i)
/-- The isomorphism `ZMod (large i) × ZMod (small i) ≃+ G i` sending $(m,n)$ to
$m\cdot$`bigPoint i`$+n\cdot$`smallPoint i`, with $m,n$ read as their least nonnegative
representatives. -/
public def basis (i : I) : H i ≃+ G i := by
  let opt : Finite (WithZero {v : K × K // (E (A i) (B i)).Equation v.1 v.2}) := inferInstanceAs
    (Finite (Option {v : K × K // (E (A i) (B i)).Equation v.1 v.2}))
  let finite : Finite (G i) := Finite.of_injective _ (E (A i) (B i)).pointEquiv.injective
  apply AddEquiv.ofBijective (hom i); apply (Nat.bijective_iff_injective_and_card _).mpr
  constructor
  · intro x y eq; apply sub_eq_zero.mp
    have e : hom i (x-y) = 0 := by rw [map_sub, eq, sub_self]
    rw [image] at e
    exact (by decide +kernel : ∀ (i : I) (z : H i),
      z.1.val • bigPoint i + z.2.val • smallPoint i = 0 → z = 0) i _ e
  · rw [Nat.card_prod, Nat.card_zmod, Nat.card_zmod, cardG]
    exact (by decide : ∀ i : I, large i * small i = 36) i
private lemma tors (i : I) (n : ℕ) : Nat.card {v : G i // n • v = 0} =
    (Finset.univ.filter (fun z : H i => n • z = 0)).card := by
  let e := (basis i).toEquiv.subtypeEquiv (p := fun z => n • z = 0) (q := fun v => n • v = 0)
    (fun z => by change n • z = 0 ↔ n • basis i z = 0
                 rw [← map_nsmul, map_eq_zero_iff _ (basis i).injective])
  rw [← Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_subtype]
private def S := Finset.univ.biUnion orbit
private lemma charac (a b : K) : (a, b) ∈ S ↔ good a b ∧ size a b = 36 :=
  (by decide +kernel : ∀ a b : K, (a, b) ∈ S ↔ 4*a^3+27*b^2 ≠ 0 ∧ size a b = 36) a b
end
end SchoofThirtySix
open SchoofThirtySix

/-- **Six classes of short models with thirty-six points over the field of order 31.**
The nonsingular short equations $y^2=x^3+Ax+B$ over $\mathbb F_{31}$ with 36 rational points
have 80 coefficient pairs. Scaling $(A,B)$ by $(u^4,u^6)$ gives six classes with least pairs
$(0,1),(1,7),(1,9),(1,11),(1,26),(3,16)$; their sizes are $5,15,15,15,15,15$ and their
invariants are $0,26,28,29,21,18$. Their group invariant factors are $(6,6),(1,36),(2,18),
(3,12),(1,36),(1,36)$. The rational two-torsion sizes are $4,2,4,2,2,2$ and the three-torsion
sizes are $9,3,3,9,3,3$. Schoof discusses the inverse point-count question and the chord law;
this finite classification and the generating points for its six groups are derived here.

Source: René Schoof, *Counting points on elliptic curves over finite fields*,
[introduction, pp. 219–221; §2, p. 222](https://reneschoof.github.io/ctg.pdf#page=4). -/
public theorem six_classes_of_short_models_with_thirty_six_points_over_the_field_of_order_31 :
    (∀ (a b : K) [(E a b).IsElliptic], Nat.card (E a b).Point = size a b) ∧
    (∀ a b : K, (good a b ∧ size a b = 36) ↔ ∃ i : I, (a, b) ∈ orbit i) ∧
    (Finset.univ.biUnion orbit).card = 80 ∧
    (∀ (i j : I), i ≠ j → Disjoint (orbit i) (orbit j)) ∧
    (∀ i : I, (orbit i).card = orbitSize i ∧ (A i, B i) ∈ orbit i ∧
      (∀ q ∈ orbit i, (A i).val < q.1.val ∨ (A i = q.1 ∧ (B i).val ≤ q.2.val)) ∧
      1728 * 4 * A i ^ 3 / (4 * A i ^ 3 + 27 * B i ^ 2) = invariant i) ∧
    (∀ (i : I) (z : H i), basis i z = z.1.val • bigPoint i + z.2.val • smallPoint i) ∧
    (∀ i : I, Nat.card {v : G i // 2 • v = 0} = n2 i ∧
      Nat.card {v : G i // 3 • v = 0} = n3 i) := by
  refine ⟨num, ?_, by decide +kernel, ?_, ?_, image, ?_⟩
  · intro a b; rw [← charac]; simp [S]
  · intro i j ne; apply Finset.disjoint_left.mpr; intro q hi hj
    exact (by decide +kernel : ∀ (i j : I) (q : K × K), i ≠ j →
      q ∈ orbit i → q ∉ orbit j) i j q ne hi hj
  · intro i; revert i; decide +kernel
  · intro i; rw [tors, tors]; revert i; decide +kernel
end MetaMathlibExt
