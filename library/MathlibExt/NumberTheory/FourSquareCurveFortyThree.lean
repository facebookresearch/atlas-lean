/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Fintype.Card
import Mathlib.Tactic

/-!
# Four-square progressions and their cubic over the field with forty-three elements

## References

* Keith Conrad, *Arithmetic progressions of four squares*, Theorem 2.3 and Example 3.7.
-/

namespace ZMod
private instance fscftInst1 : Fact (Nat.Prime 43) := ⟨by decide⟩

private abbrev F := ZMod 43
private abbrev Q := F × F × F
private def sqs (q : Q) : Prop := 1+q.2.1^2=2*q.1^2 ∧ q.1^2+q.2.2^2=2*q.2.1^2
private instance fscftInst2 (q : Q) : Decidable (sqs q) := by unfold sqs; infer_instance
private def cubic (w : Option (F × F)) : Prop := match w with
  | none => True
  | some (x,y) => y^2=x^3-x^2-4*x+4
private def proj (q : Q) : Option (F × F) :=
  let (b,c,d) := q
  if b=1 ∧ c=1 ∧ d=1 then some (2,0) else
  let z := 1+3*b-3*c-d
  if z=0 then none else some (4*(1-d)/z,-6*(1-b-c+d)/z)

private def marked : List Q := [
  (1,1,1),(1,1,42),(1,42,1),(1,42,42),(3,19,5),(3,19,38),
  (3,24,5),(3,24,38),(7,21,4),(7,21,39),(7,22,4),(7,22,39),
  (16,9,11),(16,9,32),(16,34,11),(16,34,32),(21,8,17),(21,8,26),
  (21,35,17),(21,35,26),(22,8,17),(22,8,26),(22,35,17),(22,35,26),
  (27,9,11),(27,9,32),(27,34,11),(27,34,32),(36,21,4),(36,21,39),
  (36,22,4),(36,22,39),(40,19,5),(40,19,38),(40,24,5),(40,24,38),
  (42,1,1),(42,1,42),(42,42,1),(42,42,42)]
private def points := marked.map proj

private theorem normalizeQuadruple (a b c d : ZMod 43)
    (h₁ : a ^ 2 + c ^ 2 = 2 * b ^ 2) (h₂ : b ^ 2 + d ^ 2 = 2 * c ^ 2)
    (nz : (a, b, c, d) ≠ (0, 0, 0, 0)) :
    ∃! s : ZMod 43, s * a = 1 ∧ sqs (s * b, s * c, s * d) := by
  have an : a ≠ 0 := by
    rintro rfl
    apply nz
    have hnonsq : ∀ t : ZMod 43, t ^ 2 ≠ 2 := by decide +kernel
    have hb : b = 0 := by
      by_contra h
      apply hnonsq (c / b)
      rw [div_pow, div_eq_iff (pow_ne_zero 2 h)]
      simpa using h₁
    subst b
    have hc : c = 0 := sq_eq_zero_iff.mp (by simpa using h₁)
    have hd : d = 0 := sq_eq_zero_iff.mp (by simpa [hc] using h₂)
    simp [hc, hd]
  refine ⟨a⁻¹, ⟨inv_mul_cancel₀ an, ?_⟩, ?_⟩
  · change 1 + (a⁻¹ * c) ^ 2 = 2 * (a⁻¹ * b) ^ 2 ∧
      (a⁻¹ * b) ^ 2 + (a⁻¹ * d) ^ 2 = 2 * (a⁻¹ * c) ^ 2
    have ha₂ : a⁻¹ ^ 2 * a ^ 2 = 1 := by rw [← mul_pow, inv_mul_cancel₀ an, one_pow]
    constructor
    · calc
        1 + (a⁻¹ * c) ^ 2 = a⁻¹ ^ 2 * (a ^ 2 + c ^ 2) := by rw [mul_pow, mul_add, ha₂]
        _ = 2 * (a⁻¹ * b) ^ 2 := by rw [h₁, mul_pow]; ring
    · calc
        (a⁻¹ * b) ^ 2 + (a⁻¹ * d) ^ 2 = a⁻¹ ^ 2 * (b ^ 2 + d ^ 2) := by
          rw [mul_pow, mul_pow, mul_add]
        _ = 2 * (a⁻¹ * c) ^ 2 := by rw [h₂, mul_pow]; ring
  · intro s hs
    exact eq_inv_of_mul_eq_one_left hs.1

/-- **Four-square progressions over the field with forty-three elements.**
Every nonzero projective quadruple whose squares are in progression has a unique representative
with first coordinate one. On this chart Conrad's projection is a bijection to the projective
cubic $y^2=x^3-x^2-4x+4$. Among the forty
classes, eight have constant squares. The marked example maps to $(3,15)$.

Source: Keith Conrad, [*Arithmetic progressions of four squares*](https://kconrad.math.uconn.edu/blurbs/ugradnumthy/4squarearithprog.pdf), Theorem 2.3 (2.10), p. 6 and Example 3.7, p. 9. The first-coordinate chart and the counts are derived here. -/
public theorem four_square_progression_curve_mod_forty_three :
    letI : Fact (Nat.Prime 43) := ⟨by decide⟩
    let good := fun q : ZMod 43 × ZMod 43 × ZMod 43 => 1+q.2.1^2=2*q.1^2 ∧ q.1^2+q.2.2^2=2*q.2.1^2
    let curve := fun w : Option (ZMod 43 × ZMod 43) => match w with
      | none => True
      | some (x,y) => y^2=x^3-x^2-4*x+4
    let image := fun q : ZMod 43 × ZMod 43 × ZMod 43 =>
      let (b,c,d) := q
      if b=1 ∧ c=1 ∧ d=1 then some (2,0) else
      let z := 1+3*b-3*c-d
      if z=0 then none else some (4*(1-d)/z,-6*(1-b-c+d)/z)
    (∀ a b c d : ZMod 43, a^2+c^2=2*b^2 → b^2+d^2=2*c^2 → (a,b,c,d)≠(0,0,0,0) →
      ∃! s : ZMod 43, s*a=1 ∧ good (s*b,s*c,s*d)) ∧
      Set.BijOn image {q | good q} {w | curve w} ∧
      Nat.card {q // good q}=40 ∧ Nat.card {q // good q ∧ q.1^2=1}=8 ∧
      Nat.card {q // good q ∧ q.1^2≠1}=32 ∧
      image (1,1,1)=some (2,0) ∧ image (-1,-1,1)=none ∧ image (27,9,11)=some (3,15) ∧
      ((27:ZMod 43)^2,(9:ZMod 43)^2,(11:ZMod 43)^2)=(41,38,35) := by
  dsimp only
  have members : ∀ q : Q, sqs q ↔ q∈marked := by
    have C : ∀ b c : ZMod 43, ∀ d : ZMod 43, 1+c^2=2*b^2 →
        b^2+d^2=2*c^2 → (b,c,d)∈marked := by decide +kernel
    rintro ⟨b,c,d⟩; refine ⟨fun h => C _ _ _ h.1 h.2,?_⟩
    intro h; apply of_decide_eq_true
    exact List.all_eq_true.mp (by decide +kernel : marked.all (fun x => decide (sqs x))=true) _ h
  have covers : ∀ w : Option (ZMod 43 × ZMod 43), cubic w ↔ w∈points := by
    intro w; cases w with
    | none => change True ↔ none∈points; decide +kernel
    | some xy => obtain ⟨x,y⟩ := xy; exact (by decide +kernel : ∀ x y : ZMod 43,
        y^2=x^3-x^2-4*x+4 ↔ some (x,y)∈points) x y
  have nd : points.Nodup := by decide +kernel
  have inj : Set.InjOn proj {q | sqs q} := by
    intro a ha b hb eq
    exact ((List.nodup_map_iff_inj_on (by decide +kernel : marked.Nodup)).mp nd)
      a ((members a).mp ha) b ((members b).mp hb) eq
  have bij : Set.BijOn proj {q | sqs q} {w | cubic w} := by
    refine ⟨fun q h => (covers _).mpr (List.mem_map.mpr ⟨q,(members q).mp h,rfl⟩),inj,?_⟩
    intro w h; obtain ⟨q,hq,eq⟩ := List.mem_map.mp ((covers w).mp h)
    exact ⟨q,(members q).mpr hq,eq⟩
  have count (f : Q → Prop) [DecidablePred f] :
      Nat.card {q // sqs q ∧ f q}=(marked.filter fun q => decide (f q)).toFinset.card := by
    rw [Nat.card_eq_fintype_card]; apply Fintype.card_of_subtype; intro q; simp [members]
  have all : Nat.card {q // sqs q}=40 := by
    calc
      _ = marked.toFinset.card := by
        rw [Nat.card_eq_fintype_card]; apply Fintype.card_of_subtype; simp [members]
      _ = 40 := by decide +kernel
  refine ⟨?_,bij,all,(count (fun q => q.1^2=1)).trans (by decide +kernel),
    (count (fun q => q.1^2≠1)).trans (by decide +kernel),?_⟩
  · exact normalizeQuadruple
  · decide +kernel

end ZMod
