/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.FreeSolubleGroup
import Mathlib.GroupTheory.RegularWreathProduct
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Group

/-!
# Elements with equal normal closures in free soluble groups (Kourovka Notebook Problem 1.89)

Source: E. I. Khukhro and V. D. Mazurov (eds.), Unsolved Problems in Group Theory: The Kourovka
Notebook, 21st issue, arXiv:1401.0300v49 (2026), Archive of Solved Problems, Problem 1.89 (A. L.
Shmel'kin). UnsolvedMath record UM-00700078 (`KOU-1.89`), dataset ulamai/UnsolvedMath v1.8.0,
CC BY 4.0.

In the rank-two free metabelian group, let `c` be the commutator of the inverse generators and
`s` conjugation by the first generator (on the right). The words `x⁵ c` and `x⁵ p(s)c`, where
`p(s) = s⁴ + s³ - s`, impose the same relation. Killing the second word makes `p(s)c` fixed by
`s` and makes `s⁵c = c`. The inverse of `p(s)` modulo `s⁵ - 1` is `1 + s³ - s⁴`.
In the binary wreath product over a five-cycle the two words have, respectively, two and four
nonzero coordinates, whereas conjugation can only rotate the coordinates.
-/

@[expose] public section

namespace MathlibExt.GroupTheory.FreeSolubleNormalClosureConjugacyKourovka1Problem89Wanted

/-- Kourovka 1.89 (A. L. Shmel'kin): in every free soluble group, two elements `a` and `b` with the
same normal closure satisfy `b ^ (± 1) = x⁻¹ a x` for some `x`. -/
def freeSolubleSameNormalClosureConjugate : Prop :=
  ∀ (r l : ℕ) (a b : FreeSolubleGroup r l),
    Subgroup.normalClosure {a} = Subgroup.normalClosure {b} →
      ∃ x : FreeSolubleGroup r l, b = x⁻¹ * a * x ∨ b⁻¹ = x⁻¹ * a * x

open scoped commutatorElement
open Subgroup

variable {G : Type*} [Group G]

private def twist (x z : G) : G := x⁻¹ * z * x

private def orbitWord (s : G → G) (c : G) : G :=
  s (s (s (s c))) * s (s (s c)) * (s c)⁻¹

private def firstWord (x y : G) : G := x ^ 5 * ⁅x⁻¹, y⁻¹⁆

private def secondWord (x y : G) : G := x ^ 5 * orbitWord (twist x) ⁅x⁻¹, y⁻¹⁆

private lemma map_firstWord {H : Type*} [Group H] (f : G →* H) (x y : G) :
    f (firstWord x y) = firstWord (f x) (f y) := by
  simp only [firstWord, map_mul, map_pow, map_commutatorElement, map_inv]

private lemma map_secondWord {H : Type*} [Group H] (f : G →* H) (x y : G) :
    f (secondWord x y) = secondWord (f x) (f y) := by
  simp only [secondWord, orbitWord, twist, map_mul, map_pow, map_commutatorElement, map_inv]

-- The coefficient of each of the five cyclic translates cancels except the first.
private lemma cyclicIdentity {A : Type*} [CommGroup A] (a b c d e : A) :
    (e * d * b⁻¹) * (c * b * e⁻¹) * (d * c * a⁻¹)⁻¹ = a := by
  let f : A → Additive A := Additive.ofMul
  have h : (f e + f d + -f b) + (f c + f b + -f e) + -(f d + f c + -f a) = f a := by abel
  exact congrArg Additive.toMul h

private lemma recoverOrbit {A : Type*} [CommGroup A] (s : A →* A) (c : A)
    (h₅ : s (s (s (s (s c)))) = c) (hw : s (orbitWord s c) = orbitWord s c) :
    orbitWord s c = c := by
  let w := orbitWord s c
  have hf : s w = w := hw
  calc
    w = w * s (s (s w)) * (s (s (s (s w))))⁻¹ := by simp [hf]
    _ = c := by
      simpa only [w, orbitWord, map_mul, map_inv, h₅] using
        cyclicIdentity c (s c) (s (s c)) (s (s (s c))) (s (s (s (s c))))

private lemma relator_iff (hG : Subgroup.derivedSeries G 2 = ⊥) (x y : G) :
    firstWord x y = 1 ↔ secondWord x y = 1 := by
  let D := _root_.commutator G
  have hd : ⁅D, D⁆ = ⊥ := hG
  let _ : CommGroup D := { (inferInstance : Group D) with
    mul_comm := fun a b => Subtype.ext (commutatorElement_eq_one_iff_mul_comm.mp
      (mem_bot.mp (hd ▸ commutator_mem_commutator a.property b.property))) }
  let c : D := ⟨⁅x⁻¹, y⁻¹⁆, commutator_mem_commutator (mem_top _) (mem_top _)⟩
  let s : D →* D := (MulAut.conjNormal (H := D) x⁻¹).toMonoidHom
  have hs (z : D) : (s z : G) = x⁻¹ * (z : G) * x := by
    change x⁻¹ * (z : G) * (x⁻¹)⁻¹ = _
    rw [inv_inv]
  let w := orbitWord s c
  have hwval : (w : G) = orbitWord (twist x) ⁅x⁻¹, y⁻¹⁆ := by
    simp only [w, orbitWord, coe_mul, coe_inv, hs, twist, c]
  change x ^ 5 * (c : G) = 1 ↔ x ^ 5 * orbitWord (twist x) ⁅x⁻¹, y⁻¹⁆ = 1
  rw [← hwval]
  have fixed (z : D) (hz : x ^ 5 * (z : G) = 1) : s z = z := by
    apply Subtype.ext
    rw [hs, show (z : G) = (x ^ 5)⁻¹ from eq_inv_of_mul_eq_one_right hz]
    group
  constructor
  · intro hc
    have he : w = c := by simp [w, orbitWord, fixed c hc]
    rwa [he]
  · intro hw
    have hx : (w : G) = (x ^ 5)⁻¹ := eq_inv_of_mul_eq_one_right hw
    have hcw := congrArg (fun v : D => (v : G)) (mul_comm w c)
    change (w : G) * (c : G) = (c : G) * (w : G) at hcw
    have h₅ : s (s (s (s (s c)))) = c := by
      apply Subtype.ext
      simp only [hs]
      calc
        _ = (x ^ 5)⁻¹ * (c : G) * x ^ 5 := by simp [pow_succ, mul_inv_rev, mul_assoc]
        _ = (w : G) * (c : G) * (w : G)⁻¹ := by rw [hx, inv_inv]
        _ = (c : G) := by rw [hcw, mul_inv_cancel_right]
    rwa [← recoverOrbit s c h₅ (fixed w hw)]

private abbrev M := FreeSolubleGroup 2 2
private abbrev rels := Subgroup.derivedSeries (FreeGroup (Fin 2)) 2
private def gen (i : Fin 2) : M := QuotientGroup.mk' rels (FreeGroup.of i)

private lemma meta_two : Subgroup.derivedSeries M 2 = ⊥ := by
  rw [← Subgroup.map_derivedSeries_eq (QuotientGroup.mk'_surjective rels)
    (f := QuotientGroup.mk' rels) 2]
  exact rels.map_eq_bot_iff.mpr (QuotientGroup.ker_mk' rels).symm.le

private lemma sameClosure (x y : M) :
    normalClosure {firstWord x y} = normalClosure {secondWord x y} := by
  let N (t : M) := normalClosure ({t} : Set M)
  let q (t : M) := QuotientGroup.mk' (N t)
  have kills (t : M) : q t t = 1 :=
    (QuotientGroup.eq_one_iff _).mpr (subset_normalClosure (Set.mem_singleton t))
  have equiv (t : M) : q t (firstWord x y) = 1 ↔ q t (secondWord x y) = 1 := by
    have hd : Subgroup.derivedSeries (M ⧸ N t) 2 = ⊥ := by
      rw [← Subgroup.map_derivedSeries_eq (QuotientGroup.mk'_surjective (N t)) (f := q t) 2,
        meta_two, Subgroup.map_bot]
    simpa only [map_firstWord, map_secondWord] using relator_iff hd (q t x) (q t y)
  apply le_antisymm <;> apply normalClosure_le_normal <;> apply Set.singleton_subset_iff.mpr
  · exact (QuotientGroup.eq_one_iff _).mp ((equiv _).mpr (kills _))
  · exact (QuotientGroup.eq_one_iff _).mp ((equiv _).mp (kills _))

private abbrev Bit := Multiplicative (ZMod 2)
private abbrev Cycle := Multiplicative (ZMod 5)
private abbrev W := RegularWreathProduct Bit Cycle

private def shift : W := ⟨1, Multiplicative.ofAdd 1⟩
private def lamp : W := ⟨fun i => if i = 1 then Multiplicative.ofAdd 1 else 1, 1⟩

private lemma wreath_two : Subgroup.derivedSeries W 2 = ⊥ := by
  let base : (Cycle → Bit) →* W :=
    { toFun := fun a => ⟨a, 1⟩
      map_one' := rfl
      map_mul' := fun a b => by ext <;> simp }
  have hb : Subgroup.derivedSeries W 1 ≤ (⊤ : Subgroup _).map base := by
    intro g hg
    have hr : g.right = 1 := Group.Abelianization.commutator_le_ker RegularWreathProduct.rightHom hg
    exact ⟨g.left, trivial, RegularWreathProduct.ext rfl hr.symm⟩
  apply le_bot_iff.mp
  refine (commutator_le_map_commutator hb hb).trans ?_
  change (_root_.commutator (Cycle → Bit)).map base ≤ ⊥
  exact le_of_eq (by rw [(commutator_eq_bot_iff _).mpr inferInstance, Subgroup.map_bot])

private def representation : M →* W :=
  let f := FreeGroup.lift fun i : Fin 2 => if i = 0 then shift else lamp
  QuotientGroup.lift rels f (rels.map_eq_bot_iff.mp (le_bot_iff.mp
    ((Subgroup.map_derivedSeries_le_derivedSeries f 2).trans wreath_two.le)))

private lemma image_gen (i : Fin 2) : representation (gen i) = if i = 0 then shift else lamp := by
  let f := FreeGroup.lift fun j : Fin 2 => if j = 0 then shift else lamp
  calc
    representation (gen i) = f (FreeGroup.of i) := rfl
    _ = _ := by simp [f]

-- Conjugacy of functions in the base of a wreath product with abelian lamps is translation.
private lemma conjugate_coords (a b g : W) (ha : a.right = 1) (h : b = g⁻¹ * a * g) (i : Cycle) :
    b.left (g.right⁻¹ * i) = a.left i := by
  have he : g * b = a * g := by rw [h]; group
  have hc := congrArg (fun u : W => u.left i) he
  simpa [ha, mul_comm (a.left i) (g.left i)] using hc

private lemma separated (g : W) :
    ¬ (secondWord shift lamp = g⁻¹ * firstWord shift lamp * g ∨
      (secondWord shift lamp)⁻¹ = g⁻¹ * firstWord shift lamp * g) := by
  have ha : (firstWord shift lamp).right = 1 := by decide
  have h₁ : ∀ k : Cycle, ¬ ∀ i : Cycle,
      (secondWord shift lamp).left (k * i) = (firstWord shift lamp).left i := by decide
  have h₂ : ∀ k : Cycle, ¬ ∀ i : Cycle,
      ((secondWord shift lamp)⁻¹).left (k * i) = (firstWord shift lamp).left i := by decide
  rintro (h | h)
  · exact h₁ _ (conjugate_coords _ _ g ha h)
  · exact h₂ _ (conjugate_coords _ _ g ha h)

/--
Resolved false: the Kourovka Archive answers 1.89 "No", citing Shmel'kin (1967): some free soluble
group contains elements `a`, `b` with the same normal closure such that neither `b` nor `b⁻¹` is
conjugate to `a`. Source: E. I. Khukhro and V. D. Mazurov (eds.), Unsolved Problems in Group Theory:
The Kourovka Notebook, 21st issue, arXiv:1401.0300v49 (2026), Archive of Solved Problems, Problem
1.89 (A. L. Shmel'kin); resolution: A. L. Shmel'kin, Algebra i Logika 6, no. 2 (1967), 95-109
(Russian), Kourovka Archive, Problem 1.89 ("No").
-/
public theorem freeSolubleSameNormalClosureConjugate_refuted :
    ¬ freeSolubleSameNormalClosureConjugate := by
  intro h
  obtain ⟨g, hg⟩ := h 2 2 _ _ (sameClosure (gen 0) (gen 1))
  apply separated (representation g)
  have hx : representation (gen 0) = shift := image_gen 0
  have hy : representation (gen 1) = lamp := image_gen 1
  rcases hg with he | he
  · left
    simpa only [map_firstWord, map_secondWord, map_inv, map_mul, hx, hy] using
      congrArg representation he
  · right
    simpa only [map_firstWord, map_secondWord, map_inv, map_mul, hx, hy] using
      congrArg representation he

end MathlibExt.GroupTheory.FreeSolubleNormalClosureConjugacyKourovka1Problem89Wanted
