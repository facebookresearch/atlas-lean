/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.PeriodicStabilizer.Embedding
public import MathlibExt.GroupTheory.PeriodicStabilizer.Rules
import Mathlib.Tactic.Group

/-!
# Adjoining one square

Start with two countable factors, the second finite without involutions. Identify
a malnormal subgroup of the first with a subgroup of the second. Given first-type
letters satisfying `Sides` and four distinct signed second-type letters with the
relative girth bound, impose a square relation. The second factor embeds as a
malnormal subgroup. The first factor embeds with the chosen sides in one double
coset of that subgroup.
-/

@[expose] public noncomputable section

namespace MathlibExt.GroupTheory.PeriodicStabilizer

open Monoid DoubleCoset

variable {G : Type} [Group G] {t u w v : G}

/-- The element lies in the subgroup or in the double coset of the
distinguished element. -/
def Covered (M : Subgroup G) (t w : G) : Prop :=
  w ∈ M ∨ mk M M t = mk M M w

/-- An embedding in a countable group with a finite malnormal subgroup
without involutions, containing the old subgroup image and covering the
chosen element relative to the distinguished one. -/
def CanCover (M : Subgroup G) (t w : G) : Prop :=
  ∃ (Q : Type) (_ : Group Q) (_ : Countable Q) (φ : G →* Q) (P : Subgroup Q) (_ : Finite P),
    Function.Injective φ ∧ M.map φ ≤ P ∧ MalnormalIn ⊤ P ∧
    (∀ x ∈ P, x * x = 1 → x = 1) ∧ Covered P (φ t) (φ w)

private theorem select_last (w : G) (hu : u⁻¹ ≠ u) (hv : v⁻¹ ≠ v)
    (ne : v ≠ u) (ni : v ≠ u⁻¹) :
    ∃ b, Choices w u b ∧ (b = u⁻¹ ∨ b = v) := by
  by_cases h : w⁻¹ = w
  · exact ⟨_, ⟨hu, .inr ⟨h, rfl⟩⟩, .inl rfl⟩
  exact ⟨_, ⟨hu, .inl ⟨h, hv, ne, ni⟩⟩, .inr rfl⟩

private theorem absorbed {Q H : Type} [Group Q] [Group H] {π : G →* Q}
    {j : Bool → H →* G} {P : Subgroup Q} (ker : π.ker = relations j (Reading t u w v))
    (ht : t⁻¹ = t) (hu : π u ∈ P) (hv : π v ∈ P) :
    mk P P (π t) = mk P P (π w) := by
  have e := (Relator.four (j := j) (Reading.startT (t := t) (u := u) (w := w) (v := v))).mem
  rw [← ker, MonoidHom.mem_ker, map_mul, map_mul, map_mul] at e
  refine DoubleCoset.eq.mpr ⟨_, P.inv_mem hu, _, P.inv_mem hv, ?_⟩
  calc
    π w = (π u)⁻¹ * (π t)⁻¹ * (π t * π u * π w * π v) * (π v)⁻¹ := by group
    _ = _ := by rw [e, mul_one, ← map_inv π t, ht]

variable {K : Bool → Type} [∀ i, Group (K i)] [Countable (K false)] [Finite (K true)]

private theorem countable_product : Countable (CoprodI K) := by
  classical
  let : ∀ i, Countable (K i) := fun i => by cases i <;> infer_instance
  have h : Function.Injective (CoprodI.Word.toList (M := K)) :=
    fun _ _ => CoprodI.Word.ext
  exact CoprodI.Word.equiv.countable_iff.mpr h.countable

/-- One square suffices to cover `w` relative to `t` when the first factor is
countable, its twist subgroup is malnormal and the sides satisfy the double coset
conditions. The second factor must be finite without involutions and contain an
embedded copy of the twists and four distinct signed letters with the relative
girth bound. -/
theorem adjoin_square {M : Subgroup (K false)} {t w : K false}
    (mal : MalnormalIn ⊤ M) (s : Sides M t w)
    {k : M →* K true} {u v : K true} (inj : Function.Injective k)
    (odd : ∀ x : K true, x * x = 1 → x = 1)
    (hu : u⁻¹ ≠ u) (hv : v⁻¹ ≠ v) (ne : v ≠ u) (ni : v ≠ u⁻¹)
    (short : Short k (fun x => x = u ∨ x = u⁻¹ ∨ x = v ∨ x = v⁻¹)) :
    CanCover M t w := by
  let f : K false →* CoprodI K := CoprodI.of
  let g : K true →* CoprodI K := CoprodI.of
  have fi : Function.Injective f := CoprodI.of_injective _
  have gi : Function.Injective g := CoprodI.of_injective _
  let j : Bool → M →* CoprodI K := fun i => if i then g.comp k else f.comp M.subtype
  have ji : ∀ i, Function.Injective (j i) := by
    rintro (_ | _)
    · exact fi.comp M.subtype_injective
    · exact gi.comp inj
  have jr : (j false).range = M.map f := by
    change (f.comp M.subtype).range = _
    rw [MonoidHom.range_comp, Subgroup.range_subtype]
  have side : Sides (j false).range (f t) (f w) := jr.symm ▸ s.map fi
  have rel : MalnormalIn (factor K false) (j false).range := by
    rw [jr]
    change MalnormalIn f.range (M.map f)
    rw [← Subgroup.map_top]
    exact mal.map f fi
  obtain ⟨b, choice, last⟩ := select_last (f w) (u := g u) (v := g v)
    (by rw [← map_inv]; exact gi.ne hu) (by rw [← map_inv]; exact gi.ne hv)
    (gi.ne ne) (by rw [← map_inv]; exact gi.ne ni)
  let S := Reading (f t) (g u) (f w) b
  have hb : b ∈ factor K true := by
    rcases last with rfl | rfl
    · exact (factor K true).inv_mem ⟨u, rfl⟩
    · exact ⟨v, rfl⟩
  have ty : Typed (factor K) j S := by
    refine typed_readings ?_ ⟨t, rfl⟩ ⟨w, rfl⟩ ⟨u, rfl⟩ hb side.inv
    intro i a
    cases i
    · exact ⟨a.val, rfl⟩
    · exact ⟨k a, rfl⟩
  have girth : Short (j true) (fun x => ∃ y z r, S true x y z r) := by
    apply short.map gi
    rintro x ⟨y, z, r, h⟩
    rcases h.second with e | e | e | e
    · exact ⟨u, .inl rfl, e.symm⟩
    · exact ⟨u⁻¹, .inr (.inl rfl), by rw [e, map_inv]⟩
    · rcases last with rfl | rfl
      · exact ⟨u⁻¹, .inr (.inl rfl), by rw [e, map_inv]⟩
      · exact ⟨v, .inr (.inr (.inl rfl)), e.symm⟩
    rcases last with rfl | rfl
    · exact ⟨u, .inl rfl, by rw [e, inv_inv]⟩
    · exact ⟨v⁻¹, .inr (.inr (.inr rfl)), by rw [e, map_inv]⟩
  obtain ⟨A, rules⟩ := square_rules ty ji rel side choice girth
  let : Countable (CoprodI K) := countable_product
  let : (relations j S).Normal := Subgroup.normalClosure_normal
  let π := QuotientGroup.mk' (relations j S)
  have ker : π.ker = relations j S := QuotientGroup.ker_mk' _
  have emb (i) : Set.InjOn π (factor K i) := factor_injective ker ty rules i
  let P := (factor K true).map π
  have fin : Finite P := by
    change Finite (g.range.map π)
    rw [← MonoidHom.range_comp]
    exact Finite.of_surjective _ (π.comp g).rangeRestrict_surjective
  have oi : Function.Injective (π.comp g) :=
    fun a d e => gi (emb true ⟨a, rfl⟩ ⟨d, rfl⟩ e)
  have od : ∀ x ∈ P, x * x = 1 → x = 1 := by
    rintro _ ⟨_, ⟨x, rfl⟩, rfl⟩ e
    have ex := odd x (oi (by rw [map_mul, map_one]; exact e))
    rw [ex, map_one, map_one]
  refine ⟨_, _, inferInstance, π.comp f, P, fin,
    fun a d e => fi (emb false ⟨a, rfl⟩ ⟨d, rfl⟩ e), ?_,
    factor_malnormal (QuotientGroup.mk'_surjective _) ker ty rules rel od
      (fun _ _ _ _ => choice.tip side.inv), od, .inr ?_⟩
  · rintro _ ⟨x, hx, rfl⟩
    exact ⟨_, ⟨k ⟨x, hx⟩, rfl⟩, (map_twist ker false ⟨x, hx⟩).symm⟩
  exact absorbed (π := π) (u := g u) (v := b) ker side.inv ⟨_, ⟨u, rfl⟩, rfl⟩ ⟨_, hb, rfl⟩

end MathlibExt.GroupTheory.PeriodicStabilizer
