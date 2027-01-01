/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Homology.ShortComplex.Ab
public import MathlibExt.AlgebraicTopology.SurfacePolygon.Model
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Abel

/-!
# Integral cochains of the oriented surface polygon

Cone the sides of the oriented polygon with boundary word a₁ b₁ a₁⁻¹ b₁⁻¹ ⋯ a_g b_g a_g⁻¹ b_g⁻¹.
The cochain groups below use its two vertices, identified outer edges, radial edges, and
ordered triangles as coordinates. In a negatively oriented triangle the order of the two rim
vertices is reversed. There are no simplices of dimension greater than two in this model.

## References

* A. Hatcher, *Algebraic Topology*, the author's online edition
  (https://pi.math.cornell.edu/~hatcher/AT/AT.pdf, PDF dated 26 October 2022), §2.2,
  Example 2.36, p. 141; §3.2, Example 3.7, pp. 207–208. Page numbers here are those of that edition.
-/

public noncomputable section

open CategoryTheory Limits

namespace AlgebraicTopology.SurfacePolygon

variable (g : ℕ)

@[expose] def vertexCoboundary : (Bool → ℤ) →+ (Edge g → ℤ) where
  toFun u e := u true - u (initial e)
  map_zero' := by ext; simp
  map_add' _ _ := by ext; simp; abel

@[expose] def edgeCoboundary : (Edge g → ℤ) →+ (Triangle g → ℤ) where
  toFun u t := u (faces t 0) - u (faces t 1) + u (faces t 2)
  map_zero' := by ext; simp
  map_add' _ _ := by ext; simp; abel

lemma vertexCoboundary_on_simplex (u : Bool → ℤ) (s : Simplex g 1) :
    vertexCoboundary g u (edges s) = u (vertices ((model g).δ 0 s)) -
      u (vertices ((model g).δ 1 s)) := by
  obtain ⟨e, rfl⟩ := edges.symm.surjective s
  rw [Equiv.apply_symm_apply, (edge_faces e).1, (edge_faces e).2]
  rfl

lemma edgeCoboundary_on_simplex (u : Edge g → ℤ) (s : Simplex g 2) :
    edgeCoboundary g u (triangles s) = u (edges ((model g).δ 0 s)) -
      u (edges ((model g).δ 1 s)) + u (edges ((model g).δ 2 s)) := by
  obtain ⟨t, rfl⟩ := triangles.symm.surjective s
  rw [Equiv.apply_symm_apply, triangle_face, triangle_face, triangle_face]
  rfl

@[expose] def cochains : ShortComplex AddCommGrpCat.{0} :=
  ShortComplex.mk (AddCommGrpCat.ofHom (vertexCoboundary g))
    (AddCommGrpCat.ofHom (edgeCoboundary g))
    (by
      apply ConcreteCategory.ext_apply
      intro u
      funext ⟨j, k⟩
      fin_cases k <;> change u true - u true - (u true - u false) + (u true - u false) = 0 <;> abel)

abbrev Cocycles := (edgeCoboundary g).ker
abbrev HOne := Cocycles g ⧸ (cochains g).abToCycles.range
abbrev HTwo := (Triangle g → ℤ) ⧸ (edgeCoboundary g).range
abbrev classOne (u : Cocycles g) : HOne g := QuotientAddGroup.mk u
abbrev classTwo (w : Triangle g → ℤ) : HTwo g := QuotientAddGroup.mk w

def firstModelIso : (cochains g).homology ≅ AddCommGrpCat.of (HOne g) := (cochains g).abHomologyIso
def secondModelIso : cokernel (cochains g).g ≅ AddCommGrpCat.of (HTwo g) :=
  AddCommGrpCat.cokernelIsoQuotient _

abbrev Periods := (Fin g → ℤ) × (Fin g → ℤ)

private def periods : Cocycles g →+ Periods g where
  toFun u := (fun j => u.val (.a j), fun j => u.val (.b j))
  map_zero' := rfl
  map_add' _ _ := rfl

lemma cocycle_on_handle (u : Cocycles g) (j : Fin g) :
    let r := fun i k => u.val (.ray i k)
    r j 1 = r j 0 + u.val (.a j) ∧ r j 2 = r j 1 + u.val (.b j) ∧
    r j 3 = r j 0 + u.val (.b j) ∧ r (finRotate g j) 0 = r j 0 := by
  intro r
  have h (k : Fin 4) := congrFun u.property (j, k)
  have e₀ : u.val (.a j) - r j 1 + r j 0 = 0 := h 0
  have e₁ : u.val (.b j) - r j 2 + r j 1 = 0 := h 1
  have e₂ : u.val (.a j) - r j 2 + r j 3 = 0 := h 2
  have e₃ : u.val (.b j) - r j 3 + r (finRotate g j) 0 = 0 := h 3
  exact ⟨by omega, by omega, by omega, by omega⟩

@[expose] def normalized (p : Periods g) : Cocycles g :=
  ⟨fun e => match e with
   | .a j => p.1 j
   | .b j => p.2 j
   | .ray j k => ![0, p.1 j, p.1 j + p.2 j, p.2 j] k, by
    funext ⟨j, k⟩
    fin_cases k <;> simp [edgeCoboundary, faces]⟩

private lemma rayBase_constant [NeZero g] (u : Cocycles g) (j : Fin g) :
    u.val (.ray j 0) = u.val (.ray 0 0) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne g)
  induction j using Fin.induction with
  | zero => rfl
  | succ i ih =>
    have h := (cocycle_on_handle _ u i.castSucc).2.2.2
    rw [show finRotate (n + 1) i.castSucc = i.succ from finRotate_of_lt i.isLt] at h
    exact h.trans ih

private lemma periods_kernel : (cochains g).abToCycles.range = (periods g).ker := by
  rcases Nat.eq_zero_or_pos g with rfl | hg
  · -- Genus `0`: there are no edges, so every cocycle is a coboundary and has no periods.
    ext u
    constructor
    · rintro ⟨v, rfl⟩
      apply Prod.ext <;> funext j <;> exact j.elim0
    · intro _
      refine ⟨0, Subtype.ext (funext fun e => ?_)⟩
      cases e with
      | a j => exact j.elim0
      | b j => exact j.elim0
      | ray j _ => exact j.elim0
  have : NeZero g := ⟨hg.ne'⟩
  ext u
  constructor
  · rintro ⟨v, rfl⟩
    apply Prod.ext <;> funext j <;> exact sub_self _
  · intro h
    change periods g u = 0 at h
    have ha (j : Fin g) : u.val (.a j) = 0 := congrArg (fun p : Periods g => p.1 j) h
    have hb (j : Fin g) : u.val (.b j) = 0 := congrArg (fun p : Periods g => p.2 j) h
    refine ⟨fun v => if v then u.val (.ray 0 0) else 0, Subtype.ext (funext fun e => ?_)⟩
    cases e with
    | a j => exact (sub_self _).trans (ha j).symm
    | b j => exact (sub_self _).trans (hb j).symm
    | ray j k =>
      have h₀ := rayBase_constant _ u j
      obtain ⟨h₁, h₂, h₃, _⟩ := cocycle_on_handle g u j
      dsimp only at h₁ h₂ h₃
      change u.val (.ray 0 0) - 0 = u.val (.ray j k)
      fin_cases k <;> simp_all

/-- **Integral first cohomology of the orientable surface polygon.**
For the coned commutator polygon of genus $g$, the values of a one-cocycle on the
oriented outer loops $a_j,b_j$ give an additive isomorphism from its first cohomology group
to $\mathbb Z^g\oplus\mathbb Z^g$. No positivity assumption on $g$ is needed: for $g=0$ the
model has no edges and both groups are trivial. The cited closed-surface computation is the
special case $g\geq1$.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, §2.2, Example 2.36, p. 141, and §3.2, Example 3.7, pp. 207–208 (the case
$g\geq1$). -/
def firstCoordinate : HOne g ≃+ Periods g := by
  let B : AddSubgroup (Cocycles g) := (cochains g).abToCycles.range
  have he : B = (periods g).ker := periods_kernel g
  exact (QuotientAddGroup.quotientAddEquivOfEq he).trans
    (QuotientAddGroup.quotientKerEquivOfSurjective (periods g) fun p => ⟨normalized g p, rfl⟩)

lemma firstCoordinate_class (u : Cocycles g) :
    firstCoordinate g (classOne g u) = (fun j => u.val (.a j), fun j => u.val (.b j)) := by rfl

@[expose] def blockValue (w : Triangle g → ℤ) (j : Fin g) : ℤ :=
  w (j, 0) + w (j, 1) - w (j, 2) - w (j, 3)

private def orientedTotal : (Triangle g → ℤ) →+ ℤ where
  toFun w := ∑ j, blockValue g w j
  map_zero' := by simp [blockValue]
  map_add' u v := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    simp only [blockValue, Pi.add_apply]
    abel

private lemma primitive {n : ℕ} (d : Fin (n + 1) → ℤ) (hd : ∑ j, d j = 0) :
    ∃ c : Fin (n + 1) → ℤ, ∀ j, c j - c (finRotate _ j) = d j := by
  refine ⟨fun i => -Fin.partialSum d i.castSucc, fun j => ?_⟩
  have step := Fin.partialSum_succ d j
  rcases Fin.eq_castSucc_or_eq_last j with ⟨i, rfl⟩ | rfl
  · rw [show finRotate (n + 1) i.castSucc = i.succ from finRotate_of_lt i.isLt]
    change -Fin.partialSum d i.castSucc.castSucc - -Fin.partialSum d i.castSucc.succ = d i.castSucc
    omega
  · rw [finRotate_last]
    have hlast : Fin.partialSum d (Fin.last (n + 1)) = 0 := by
      change ((List.ofFn d).take (n + 1)).sum = 0
      rw [List.take_of_length_le (by simp only [List.length_ofFn, le_refl])]
      simpa only [Fin.sum_ofFn] using hd
    change Fin.partialSum d (Fin.last (n + 1)) = _ at step
    rw [hlast] at step
    change -Fin.partialSum d (Fin.last n).castSucc - -Fin.partialSum d 0 = d (Fin.last n)
    rw [Fin.partialSum_zero]
    omega

private lemma total_kernel : (edgeCoboundary g).range = (orientedTotal g).ker := by
  ext w
  constructor
  · rintro ⟨u, rfl⟩
    have h (j : Fin g) : blockValue g (edgeCoboundary g u) j =
        u (.ray j 0) - u (.ray (finRotate g j) 0) := by
      simp [blockValue, edgeCoboundary, faces]
      abel
    change (∑ j, blockValue g (edgeCoboundary g u) j) = 0
    simp_rw [h]
    rw [Finset.sum_sub_distrib, Equiv.sum_comp (finRotate g) (fun j => u (.ray j 0)), sub_self]
  · intro hw
    change (∑ j, blockValue g w j) = 0 at hw
    rcases Nat.eq_zero_or_pos g with rfl | hg
    · -- Genus `0`: there are no triangles.
      exact ⟨0, funext fun t => t.1.elim0⟩
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hg.ne'
    obtain ⟨c, hc⟩ := primitive (blockValue _ w) hw
    let u : Edge (n + 1) → ℤ := fun e => match e with
      | .a _ | .b _ => 0
      | .ray j k => ![c j, c j - w (j, 0), c j - w (j, 0) - w (j, 1),
          c j - w (j, 0) - w (j, 1) + w (j, 2)] k
    refine ⟨u, funext (fun ⟨j, k⟩ => ?_)⟩
    have h := hc j
    simp only [blockValue] at h
    fin_cases k
    · change 0 - (c j - w (j, 0)) + c j = w (j, 0)
      abel
    · change 0 - (c j - w (j, 0) - w (j, 1)) + (c j - w (j, 0)) = w (j, 1)
      abel
    · change 0 - (c j - w (j, 0) - w (j, 1)) +
        (c j - w (j, 0) - w (j, 1) + w (j, 2)) = w (j, 2)
      abel
    · change 0 - (c j - w (j, 0) - w (j, 1) + w (j, 2)) + c (finRotate _ j) = w (j, 3)
      omega

/-- **Orientation coordinate for the surface polygon.** In the coned commutator polygon
of positive genus $g$, the signed sum over the triangles identifies integral second cohomology
with $\mathbb Z$. In each handle block the signs are $+,+,-,-$ in boundary-word order.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, §3.2, Example 3.7, pp. 207–208. -/
def orientationCoordinate [NeZero g] : HTwo g ≃+ ℤ :=
  (QuotientAddGroup.quotientAddEquivOfEq (total_kernel g)).trans
    (QuotientAddGroup.quotientKerEquivOfSurjective (orientedTotal g) (fun t => by
      refine ⟨fun (j, k) => if k = 0 then (Pi.single (0 : Fin g) t : Fin g → ℤ) j else 0, ?_⟩
      change (∑ j, blockValue _ _ j) = _
      simp [blockValue]))

lemma orientationCoordinate_class [NeZero g] (w : Triangle g → ℤ) :
    orientationCoordinate g (classTwo g w) = ∑ j, blockValue g w j := by rfl

end AlgebraicTopology.SurfacePolygon
