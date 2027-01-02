/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.SpecialLinearGrowth.ClassMap
import Mathlib.Tactic.Group

/-!
# Counting matrices in a common conjugacy class

Work in positive dimension over an algebraically closed field. Given a finite
family detecting nonvanishing in paired entries through twice the number of
matrix entries on the special linear group, choose connectors from that family
for each tuple with eigenframes and a common ordered spectrum. The class test
is injective at the tuple for these connectors. At fixed connectors and fixed
outputs the coefficients of the linear displacement equations are affine in
the inverse frames. Their diagonal equations express the vanishing diagonal of
a commutator with a diagonal matrix. Separation then bounds the fibers
uniformly over the field.
-/

@[expose] public noncomputable section

namespace MetaMathlibExt.SpecialLinearGrowth

open Matrix Finset
open scoped MatrixGroups Pointwise

variable {E I X Y : Type*} [Field E] [Fintype I] [DecidableEq I]

/-- Count a finite type using an upper bound on every constant subset
of a map into a finite type, by `Finset.card_eq_sum_card_fiberwise`. -/
theorem count_map [Fintype X] [Fintype Y] (f : X → Y) {b : ℕ}
    (h : ∀ s : Finset X, (∀ x ∈ s, ∀ y ∈ s, f x = f y) → s.card ≤ b) :
    Fintype.card X ≤ Fintype.card Y * b := by
  classical
  rw [← card_univ, ← card_univ, card_eq_sum_card_fiberwise
    (show Set.MapsTo f (↑(univ : Finset X)) ↑(univ : Finset Y) from fun _ _ => mem_univ _)]
  refine sum_le_card_nsmul _ _ _ fun y _ => h _ ?_
  intro i hi j hj
  exact (mem_filter.mp hi).2.trans (mem_filter.mp hj).2.symm

private def distance (x y : Option I → GL I E) (p : I × I) :=
  (((x none)⁻¹ * y none).val - 1) p.1 p.2

private theorem relative (x y : Option I → GL I E) (g : I → GL I E)
    (eq : ∀ i, x none * g i * (x (some i))⁻¹ = y none * g i * (y (some i))⁻¹)
    (i : Option I) :
    y i = x i * (link g i)⁻¹ * ((x none)⁻¹ * y none) * link g i := by
  cases i with
  | none => simp [link]
  | some i =>
    calc
      _ = (y none * g i * (y (some i))⁻¹)⁻¹ * y none * g i := by group
      _ = _ := by rw [← eq]; simp only [link]; group

private theorem class_diff (x y S T : Option I → GL I E) (g : I → GL I E)
    {v : I → E} (hx : ∀ i, Framed (S i) (x i) v) (hy : ∀ i, Framed (T i) (y i) v)
    (eq : ∀ i, x none * g i * (x (some i))⁻¹ = y none * g i * (y (some i))⁻¹) :
    classTest x S T g (distance x y) = 0 := by
  ext ⟨i,j⟩
  let L := (T i)⁻¹ * x i * (link g i)⁻¹
  let R := link g i * S i
  let D := (x none)⁻¹ * y none
  let B := (T i)⁻¹ * S i
  have fst : L * D * R = ((T i)⁻¹ * y i * T i) * B := by
    unfold L R D B
    rw [relative x y g eq i]
    group
  have snd : L * R = B * ((S i)⁻¹ * x i * S i) := by unfold L R B; group
  change (L.val * (D.val - 1) * R.val) j j = 0
  rw [mul_sub, mul_one, sub_mul, ← Units.val_mul, ← Units.val_mul,
    ← Units.val_mul, fst, snd, Units.val_mul, Units.val_mul B, framed_iff.mp (hy i),
    framed_iff.mp (hx i), Matrix.sub_apply, diagonal_mul, mul_diagonal, mul_comm, sub_self]

/-- Maximum size bound used for a fixed connector and output fiber in
dimension `n`, with `n²` variations and `(n+1)n²` inverse frame entries. -/
def classLimit (n : ℕ) := ((n + 1) * (n * n) + 1) ^ (n * n)

/-- For a finite family of tuples of invertible matrices with a common ordered
eigenvalue vector and chosen eigenframes, fix the connectors and the
base-to-slot outputs. If the tuples are distinct and every corresponding class
test is injective, their number is bounded in terms of the dimension alone. -/
theorem class_fiber [Fintype X] (x S : X → Option I → GL I E) (g : I → GL I E)
    {v : I → E} (frames : ∀ a i, Framed (S a i) (x a i) v) (inj : Function.Injective x)
    (good : ∀ a, Function.Injective (classTest (x a) (S a) (S a) g))
    (eq : ∀ a b i, x a none * g i * (x a (some i))⁻¹ =
      x b none * g i * (x b (some i))⁻¹) :
    Fintype.card X ≤ classLimit (Fintype.card I) := by
  let z (b : X) (p : Option I × I × I) := ((S b p.1)⁻¹).val p.2.1 p.2.2
  let M a b := classTest (x a) (S a) (S b) g
  have low (a : X) (w : I × I → E) (p : Option I × I) :
      Low z 1 (fun b => M a b w p) := by
    have h : MatLow z 1 (fun b => ((S b p.1)⁻¹).val) :=
      fun i j => Low.coord (p.1, i, j)
    let W := Matrix.of fun i j => w (i,j)
    exact ((((h.right (x a p.1).val).right ((link g p.1)⁻¹).val).right W).right
      (link g p.1 * S a p.1).val) p.2 p.2
  have unique (a : X) (s : Finset X) (h : ∀ b ∈ s, distance (x a) (x b) = 0) :
      s.card ≤ 1 := by
    have each (b : X) (hb : b ∈ s) : b = a := by
      have d : (x a none)⁻¹ * x b none = 1 := by
        apply Units.ext
        apply sub_eq_zero.mp
        exact Matrix.ext fun i j => congrFun (h b hb) (i,j)
      apply inj
      exact funext fun i => by rw [relative _ _ g (eq a b) i, d, mul_one, inv_mul_cancel_right]
    exact card_le_one.mpr fun b hb c hc => (each b hb).trans (each c hc).symm
  simpa [classLimit] using
    separation z (fun a b => distance (x a) (x b)) M low good
      (fun a b => class_diff _ _ _ _ g (frames a) (frames b) (eq a b)) unique

/-- Let `φ` be a faithful representation of positive dimension `n` over an
algebraically closed field. For a finite set `B` and a fixed vector `v`, assume
each `φ b` for `b ∈ B` has an eigenbasis with ordered eigenvalues `v`, that is,
`∀ b ∈ B, ∃ S, Framed S (φ b) v`. Suppose the images of a finite connector
family detect nonvanishing in paired entries on determinant-one matrices
through degree `2n²`, and all products of a member of `B`, a connector and an
inverse member of `B` lie in a finite set `C`. Then `|B|^(n+1)` is bounded by
the product of the numbers of connector and output tuples and the class fiber
bound. -/
theorem class_count [IsAlgClosed E] [Nonempty I] {G U : Type*} [Group G] [Fintype U]
    (φ : G →* GL I E) (faithful : Function.Injective φ) (u : U → G)
    {d : ℕ} (hit : Detects paired d (fun g : GL I E => g.val.det = 1) (φ ∘ u))
    (deg : (Fintype.card I * Fintype.card I) * 2 ≤ d)
    (B C : Finset G) {v : I → E} (spec : ∀ b ∈ B, ∃ S, Framed S (φ b) v)
    (outputs : ∀ a ∈ B, ∀ i, ∀ b ∈ B, a * u i * b⁻¹ ∈ C) :
    B.card ^ (Fintype.card I + 1) ≤
      (Fintype.card U ^ Fintype.card I * C.card ^ Fintype.card I) *
        classLimit (Fintype.card I) := by
  classical
  choose frame hf using fun a : B => spec a.val a.property
  let x (a : Option I → B) (i : Option I) := φ (a i).val
  let S (a : Option I → B) (i : Option I) := frame (a i)
  have hx (a : Option I → B) (i : Option I) : Framed (S a i) (x a i) v := hf _
  choose b good using fun a => class_connectors hit deg (hx a)
  let f (a : Option I → B) : (I → U) × (I → C) :=
    (b a, fun i => ⟨_, outputs _ (a none).property (b a i) _ (a (some i)).property⟩)
  suffices bound : ∀ s : Finset (Option I → B),
      (∀ a ∈ s, ∀ c ∈ s, f a = f c) → s.card ≤ classLimit (Fintype.card I) by
    simpa using count_map f bound
  intro s same
  rcases s.eq_empty_or_nonempty with emp | ⟨t, ht⟩
  · simp [emp]
  let g := (φ ∘ u) ∘ b t
  have hgood (a : s) : Function.Injective (classTest (x a.val) (S a.val) (S a.val) g) := by
    have e : b t = b a.val := congrArg Prod.fst (same _ ht _ a.property)
    unfold g
    rw [e]
    exact good _
  have eq (a : s) (i : I) :
      x a.val none * g i * (x a.val (some i))⁻¹ = φ ((f t).2 i).val := by
    have e : b t = b a.val := congrArg Prod.fst (same _ ht _ a.property)
    unfold g
    rw [e, same _ ht _ a.property]
    simp only [f, x, Function.comp_apply, map_mul, map_inv]
  have inj : Function.Injective (fun a : s => x a.val) := by
    intro a c e
    exact Subtype.ext (funext fun i => Subtype.ext (faithful (congrFun e i)))
  rw [← Fintype.card_coe]
  exact class_fiber _ (fun a : s => S a.val) g (fun a => hx a.val) inj hgood
    (fun a c i => (eq a i).trans (eq c i).symm)

end MetaMathlibExt.SpecialLinearGrowth
