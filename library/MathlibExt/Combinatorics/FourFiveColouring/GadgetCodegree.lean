/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.FourFiveColouring.MarkedTriangleIncidence
public import MathlibExt.Combinatorics.FourFiveColouring.GadgetPins
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Ring

/-!
# Codegrees of the marked-triangle packing hypergraph

Two distinct support coordinates pin at least three vertex or colour parameters of a label.
This gives a degree bound uniform over the copy-retention pattern and all later subfamilies.
-/

@[expose] public section

namespace FourFiveColouring

namespace MarkedTriangleIncidence

open Finset TriangleIncidence MarkedTriangleDegrees

/-- **Carrier encoding of a triangle label.** Encode $(T,a,i,j)$ by the pair of carriers
$(T,\{i,j\})$ and the pair of marks $(a,i)$.

Source: [F. Joos and D. Mubayi, *Ramsey theory constructions from hypergraph matchings*
(§4, proof of Theorem 4.2)][joosMubayi2024] for the application; the formulation here is derived. -/
def encode {V C : Type*} [DecidableEq C] (e : Label V C) : GadgetPins.Label V C :=
  ((e.triangle,{e.primary,e.secondary}),(e.mark,e.primary))

/-- **The carrier encoding distinguishes labels.** If the vertex and colour carriers and the
designated vertex and primary colour agree for $e$ and $f$, then $e=f$.

Source: [F. Joos and D. Mubayi, *Ramsey theory constructions from hypergraph matchings*
(§4, proof of Theorem 4.2)][joosMubayi2024] for the application; the formulation here is derived. -/
theorem encode_injective {V C : Type*} [DecidableEq C] : Function.Injective (encode (V := V)
    (C := C)) := by
  rintro ⟨T,a,i,j,_,_,hij⟩ ⟨U,b,g,h,_,_,hgh⟩ he
  obtain ⟨hTU,hijgh,hab,hig⟩ : T = U ∧ ({i,j} : Finset C) = {g,h} ∧ a = b ∧ i = g :=
    ⟨congrArg (fun x => x.1.1) he,congrArg (fun x => x.1.2) he,congrArg (fun x => x.2.1) he,
      congrArg (fun x => x.2.2) he⟩
  subst U; subst b; subst g
  have hj : j ∈ ({i,h} : Finset C) := hijgh ▸ (by simp : j ∈ ({i,j} : Finset C))
  have hjh := (mem_insert.mp hj).resolve_left (Ne.symm hij)
  obtain rfl := mem_singleton.mp hjh
  rfl

private def vset {V C : Type*} (p : Finset V ⊕ (V × C)) : Finset V :=
  p.elim id (fun t => {t.1})

private def cset {V C : Type*} (p : Finset V ⊕ (V × C)) : Finset C :=
  p.elim (fun _ => ∅) (fun t => {t.2})

private theorem pin_subset {V C : Type*} [DecidableEq V] [DecidableEq C] (e : Label V C)
    (p : Finset V ⊕ (V × C)) (hp : p ∈ (chart V C).support e) :
    vset p ⊆ e.triangle ∧ cset p ⊆ ({e.primary,e.secondary} : Finset C) := by
  cases p with
  | inl t => exact ⟨(mem_powersetCard.mp (inl_mem_disjSum.mp hp)).1,empty_subset _⟩
  | inr t =>
    have hh := inr_mem_disjSum.mp hp
    rcases mem_union.mp hh with hl | hr
    · obtain ⟨hv,hc⟩ := mem_product.mp hl
      exact ⟨singleton_subset_iff.mpr hv, singleton_subset_iff.mpr (mem_insert.mpr
        (Or.inl (mem_singleton.mp hc)))⟩
    · obtain ⟨hv,hc⟩ := mem_product.mp hr
      exact ⟨singleton_subset_iff.mpr (mem_erase.mp hv).2,singleton_subset_iff.mpr
        (mem_insert_of_mem hc)⟩

private theorem three_pins {V C : Type*} [DecidableEq V] [DecidableEq C] (e : Label V C)
    {p q : Finset V ⊕ (V × C)} (hp : p ∈ (chart V C).support e) (hq : q ∈ (chart V C).support e)
    (hne : p ≠ q) : 3 ≤ (vset p ∪ vset q).card + (cset p ∪ cset q).card := by
  cases p with
  | inl B =>
    have hB := (mem_powersetCard.mp (inl_mem_disjSum.mp hp)).2
    cases q with
    | inl D =>
      have hD := (mem_powersetCard.mp (inl_mem_disjSum.mp hq)).2
      have hs : B ⊂ B ∪ D := Finset.ssubset_iff_subset_ne.mpr ⟨subset_union_left, fun hh =>
        hne (congrArg Sum.inl (eq_of_subset_of_card_le (hh ▸ subset_union_right) (by omega)).symm)⟩
      have h := card_lt_card hs
      simpa [vset,cset,hB] using (show 3 ≤ (B ∪ D).card by omega)
    | inr t =>
      have h := card_le_card (subset_union_left : B ⊆ B ∪ {t.1})
      simp [vset,cset] at h ⊢
      omega
  | inr t =>
    cases q with
    | inl B =>
      have hB := (mem_powersetCard.mp (inl_mem_disjSum.mp hq)).2
      have h := card_le_card (subset_union_right : B ⊆ {t.1} ∪ B)
      simp [vset,cset] at h ⊢
      omega
    | inr s =>
      by_cases hv : t.1 = s.1
      · have hc : t.2 ≠ s.2 := fun eq => hne (congrArg Sum.inr (Prod.ext hv eq))
        simp [vset,cset,hv,card_pair hc]
      · by_cases hc : t.2 = s.2
        · simp [vset,cset,hc,card_pair hv]
        · simp [vset,cset,card_pair hc,card_pair hv]

/-- **Codegree of two support coordinates.** For any catalogue on $n$ vertices with at most $n$
colours, at most $6n^2$ labels contain two prescribed distinct support coordinates.

Source: [F. Joos and D. Mubayi, *Ramsey theory constructions from hypergraph matchings*
(§4, proof of Theorem 4.2)][joosMubayi2024] for the application; the formulation here is derived. -/
theorem support_codegree {V C : Type*} [Fintype V] [Fintype C] [DecidableEq V] [DecidableEq C]
    (H : Finset (Label V C)) (hk : Fintype.card C ≤ Fintype.card V) {p q : Finset V ⊕ (V × C)}
    (hne : p ≠ q) : (H.filter fun e => p ∈ (chart V C).support e ∧ q ∈ (chart V C).support e).card ≤
      6 * Fintype.card V ^ 2 := by
  classical
  let A := vset p ∪ vset q
  let L := cset p ∪ cset q
  let S := H.filter fun e => p ∈ (chart V C).support e ∧ q ∈ (chart V C).support e
  by_cases hem : S.Nonempty
  · obtain ⟨e,he⟩ := hem
    have chosen {g : Label V C} (hg : g ∈ S) :
        A ⊆ g.triangle ∧ L ⊆ ({g.primary,g.secondary} : Finset C) := by
      obtain ⟨_,hp,hq⟩ := mem_filter.mp hg
      obtain ⟨a,b⟩ := pin_subset g p hp
      obtain ⟨c,d⟩ := pin_subset g q hq
      exact ⟨union_subset a c,union_subset b d⟩
    have hv := (card_le_card (chosen he).1).trans_eq e.three
    have hc := (card_le_card (chosen he).2).trans card_le_two
    have hs : 3 ≤ A.card + L.card := three_pins e (mem_filter.mp he).2.1 (mem_filter.mp he).2.2 hne
    have hn := Fintype.card_pos_iff.mpr ⟨e.mark⟩
    have hcount : S.card ≤ (GadgetPins.pinned A L).card := by
      apply card_le_card_of_injOn encode _ encode_injective.injOn
      intro t ht
      obtain ⟨hA,hL⟩ := chosen ht
      let cols : Finset C := {t.primary,t.secondary}
      refine mem_biUnion.mpr ⟨(t.triangle,cols),mem_product.mpr ⟨mem_filter.mpr
        ⟨mem_powersetCard.mpr ⟨subset_univ _,t.three⟩,hA⟩,mem_filter.mpr
        ⟨mem_powersetCard.mpr ⟨subset_univ _,card_pair t.different⟩,hL⟩⟩,?_⟩
      exact mem_image.mpr ⟨(t.mark,t.primary),mem_product.mpr ⟨t.inside,mem_insert_self ..⟩,rfl⟩
    refine hcount.trans ((GadgetPins.card_pinned A L).trans ?_)
    calc
      _ ≤ 6 * Fintype.card V ^ (3 - A.card) * Fintype.card V ^ (2 - L.card) :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hk _)
      _ ≤ _ := by
        rw [Nat.mul_assoc, ← pow_add]
        exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hn (by omega))
  · change S.card ≤ _
    rw [not_nonempty_iff_eq_empty.mp hem,card_empty]
    exact Nat.zero_le _

/-- **Meeting a root and an outside coordinate.** For any catalogue on $n$ vertices with at most
$n$ colours, fix a root $f$ and a coordinate $p$ outside its support. At most $48n^2$ labels
containing $p$ meet the support of $f$.

Source: [F. Joos and D. Mubayi, *Ramsey theory constructions from hypergraph matchings*
(§4, proof of Theorem 4.2)][joosMubayi2024] for the application; the formulation here is derived. -/
theorem rooted_overlap {V C : Type*} [Fintype V] [Fintype C] [DecidableEq V] [DecidableEq C]
    (H : Finset (Label V C)) (hk : Fintype.card C ≤ Fintype.card V) (f : Label V C)
    (p : Finset V ⊕ (V × C)) (hf : p ∉ (chart V C).support f) :
    (H.filter fun e => p ∈ (chart V C).support e ∧
      ¬ Disjoint ((chart V C).support f) ((chart V C).support e)).card ≤ 48 * Fintype.card V ^ 2
        := by
  classical
  let A (q : Finset V ⊕ (V × C)) := H.filter fun e =>
    p ∈ (chart V C).support e ∧ q ∈ (chart V C).support e
  refine (card_le_card (t := ((chart V C).support f).biUnion A) ?_).trans
    ((card_biUnion_le_card_mul _ _ (6 * Fintype.card V ^ 2) ?_).trans_eq ?_)
  · intro e he
    obtain ⟨he,hp,ho⟩ := mem_filter.mp he
    obtain ⟨q,hq,hq'⟩ := not_disjoint_iff.mp ho
    exact mem_biUnion.mpr ⟨q,hq,mem_filter.mpr ⟨he,hp,hq'⟩⟩
  · intro q hq
    exact support_codegree H hk (fun h => hf (h.symm ▸ hq))
  · rw [support_eq,card_gadgetSupport f.three f.inside f.different]
    ring

end MarkedTriangleIncidence

attribute [inherit_doc MarkedTriangleIncidence.encode] MarkedTriangleIncidence.encode.eq_1

end FourFiveColouring
