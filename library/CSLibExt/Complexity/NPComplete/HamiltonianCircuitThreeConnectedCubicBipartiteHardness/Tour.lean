/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.List.Chain
import Mathlib.Data.List.Nodup

/-!
# Crossing a block with at most three boundary edges

A simple path with endpoints outside a block enters and leaves it in pairs.
When at most three edges leave, the path visits the block in at most one interval.
-/

namespace MetaMathlibExt.Complexity.NPComplete.HamiltonianCircuitThreeConnectedCubicBipartite

variable {V : Type*} {R : V → V → Prop} {S : V → Prop}

/-- For a chain starting at `s` where `P` holds and containing a vertex where it fails,
split at the first exit, retaining the edge at the split. -/
public theorem first_cross (P : V → Prop) {l : List V} {s : V} (hs : l.head? = some s)
    (ha : P s) (hc : l.IsChain R) (hb : ∃ v ∈ l, ¬ P v) :
    ∃ p q a b, l = p ++ q ∧ p.getLast? = some a ∧ q.head? = some b ∧
      (∀ x ∈ p, P x) ∧ ¬ P b ∧ R a b := by
  classical
  obtain ⟨l, rfl⟩ := List.head?_eq_some_iff.mp hs
  induction l generalizing s with
  | nil => simp [ha] at hb
  | cons t l ih =>
    obtain ⟨hst, hc⟩ := List.isChain_cons_cons.mp hc
    by_cases h : P t
    · obtain ⟨v, hv, hn⟩ := hb
      obtain ⟨p, q, a, b, he, hp, hq, hP, hnb, hab⟩ :=
        ih h rfl hc ⟨v, (List.mem_cons.mp hv).resolve_left (fun e => hn (e ▸ ha)), hn⟩
      refine ⟨s :: p, q, a, b, by rw [List.cons_append, he], ?_, hq, ?_, hnb, hab⟩
      · cases p with
        | nil => simp at hp
        | cons => exact (List.getLast?_cons_cons).trans hp
      · simpa using And.intro ha hP
    · exact ⟨[s], t :: l, s, t, rfl, rfl, rfl, by simpa, h, hst⟩

/-- A crossing is recorded from the outside vertex to the inside vertex. -/
@[expose] public def Crossing (R : V → V → Prop) (S : V → Prop) (x a : V) : Prop :=
  ¬S x ∧ S a ∧ R x a

private theorem excursion {l : List V} {s t : V} (sym : ∀ ⦃a b⦄, R a b → R b a)
    (hd : l.Nodup) (hc : l.IsChain R) (hs : l.head? = some s) (ht : l.getLast? = some t)
    (h₁ : ¬ S s) (h₂ : ¬ S t) (hv : ∃ v ∈ l, S v) :
    ∃ p q r x a b y, l = p ++ (q ++ r) ∧ (∀ z ∈ p, ¬ S z) ∧ (∀ z ∈ q, S z) ∧
      p.getLast? = some x ∧ q.head? = some a ∧ q.getLast? = some b ∧ r.head? = some y ∧
      Crossing R S x a ∧ Crossing R S y b ∧ x ≠ y := by
  obtain ⟨v, hv, hv'⟩ := hv
  obtain ⟨p, w, x, a, rfl, hx, ha, hp, hna, hxa⟩ :=
    first_cross (fun z => ¬ S z) hs h₁ hc ⟨v, hv, not_not.mpr hv'⟩
  rw [List.getLast?_append_of_ne_nil p (by rintro rfl; simp at ha)] at ht
  obtain ⟨q, r, b, y, rfl, hb, hy, hq, hny, hby⟩ :=
    first_cross S ha (not_not.mp hna) hc.right_of_append ⟨t, List.mem_of_mem_getLast? ht, h₂⟩
  rw [List.head?_append_of_ne_nil q (by rintro rfl; simp at hb)] at ha
  have mx : x ∈ p := List.mem_of_mem_getLast? hx
  exact ⟨p, q, r, x, a, b, y, rfl, hp, hq, hx, ha, hb, hy,
    ⟨hp x mx, not_not.mp hna, hxa⟩, ⟨hny, hq _ (List.mem_of_mem_getLast? hb), sym hby⟩,
    (List.nodup_append.mp hd).2.2 _ mx _ (List.mem_append_right _ (List.mem_of_mem_head? hy))⟩

/-- If a simple chain in a symmetric relation has both ends outside a set that it meets,
and each boundary edge is uniquely identified by one of three labels on its inside
endpoint, then the chain's vertices in the set form one interval with distinct end labels. -/
public theorem single_visit {l : List V} {s t : V} (sym : ∀ ⦃a b⦄, R a b → R b a)
    (hd : l.Nodup) (hc : l.IsChain R) (hs : l.head? = some s) (ht : l.getLast? = some t)
    (h₁ : ¬ S s) (h₂ : ¬ S t) (hv : ∃ v ∈ l, S v) (f : V → ℕ) {i j k : ℕ}
    (ports : ∀ ⦃x a⦄, Crossing R S x a → f a = i ∨ f a = j ∨ f a = k)
    (unique : ∀ ⦃x a y b⦄, Crossing R S x a → Crossing R S y b → f a = f b → x = y ∧ a = b) :
    ∃ p q r x a b y, l = p ++ (q ++ r) ∧ (∀ z ∈ p, ¬ S z) ∧ (∀ z ∈ q, S z) ∧
      (∀ z ∈ r, ¬ S z) ∧ p.getLast? = some x ∧ q.head? = some a ∧ q.getLast? = some b ∧
      r.head? = some y ∧ Crossing R S x a ∧ Crossing R S y b ∧ f a ≠ f b := by
  obtain ⟨p, q, r, x, a, b, y, rfl, hp, hq, hx, ha, hb, hy, hxa, hyb, hxy⟩ :=
    excursion sym hd hc hs ht h₁ h₂ hv
  have hab : f a ≠ f b := fun e => hxy (unique hxa hyb e).1
  refine ⟨p, q, r, x, a, b, y, rfl, hp, hq, ?_, hx, ha, hb, hy, hxa, hyb, hab⟩
  intro v hv hSv
  rw [List.getLast?_append_of_ne_nil p (by simp [show r ≠ [] by rintro rfl; simp at hy]),
    List.getLast?_append_of_ne_nil q (by rintro rfl; simp at hy)] at ht
  obtain ⟨-, hnr, hdis⟩ := List.nodup_append.mp (List.nodup_append.mp hd).2.1
  obtain ⟨p', q', r', x', a', b', y', rfl, -, -, -, ha', hb', -, hxa', hyb', hxy'⟩ :=
    excursion sym hnr hc.right_of_append.right_of_append hy ht hyb.1 h₂ ⟨v, hv, hSv⟩
  have hab' : f a' ≠ f b' := fun e => hxy' (unique hxa' hyb' e).1
  have dis {z u z' u'} (h : Crossing R S z u) (h' : Crossing R S z' u')
      (hu : u ∈ q) (hu' : u' ∈ q') : f u ≠ f u' := fun e =>
    hdis _ hu _ (List.mem_append_right _ (List.mem_append_left _ hu')) (unique h h' e).2
  have ma : a ∈ q := List.mem_of_mem_head? ha
  have mb : b ∈ q := List.mem_of_mem_getLast? hb
  have ma' : a' ∈ q' := List.mem_of_mem_head? ha'
  have mb' : b' ∈ q' := List.mem_of_mem_getLast? hb'
  have haa := dis hxa hxa' ma ma'
  have hba := dis hyb hxa' mb ma'
  have hbb := dis hyb hyb' mb mb'
  have hab₁ := dis hxa hyb' ma mb'
  have h₃ := ports hxa
  have h₄ := ports hyb
  have h₅ := ports hxa'
  have h₆ := ports hyb'
  omega

end MetaMathlibExt.Complexity.NPComplete.HamiltonianCircuitThreeConnectedCubicBipartite
