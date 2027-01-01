/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.GroupTheory.Perm.Cycle.Basic
public import Mathlib.Algebra.Group.Pi.Basic

/-!
# Recognizing transpositions in a product of symmetric groups

For an infinite set `X`, a nonidentity involution in `ℕ → Perm X` is a transposition in one
coordinate and the identity elsewhere if and only if its product with each conjugate has
square or cube equal to one. Two moved pairs and a fixed point allow a product with a
five-cycle. Without a fixed point we use four moved pairs to produce a four-cycle instead.
-/

open Equiv Equiv.Perm

namespace HallGroup

variable {X : Type} [DecidableEq X]

private def Short {G : Type} [Group G] (t : G) : Prop :=
  ∀ g : G, (t * (g * t * g⁻¹)) ^ 2 = 1 ∨ (t * (g * t * g⁻¹)) ^ 3 = 1

private theorem shared {a b c : X} (hab : a ≠ b) (hac : a ≠ c) :
    (swap a b * swap a c) ^ 3 = 1 := by
  by_cases h : b = c
  · subst c; simp
  have braid : swap a b * swap a c * swap a b = swap a c * swap a b * swap a c := by
    have h₁ := swap_apply_apply (swap a b) a c
    have h₂ := swap_apply_apply (swap a c) a b
    rw [swap_inv, swap_apply_left, swap_apply_of_ne_of_ne hac.symm (Ne.symm h)] at h₁
    rw [swap_inv, swap_apply_left, swap_apply_of_ne_of_ne hab.symm h] at h₂
    rw [← h₁, ← h₂, swap_comm b c]
  rw [pow_succ, sq, ← mul_assoc, ← mul_assoc, braid, mul_swap_mul_self, mul_swap_mul_self,
    swap_mul_self]

private theorem swap_short {a b c d : X} (hab : a ≠ b) (hcd : c ≠ d) :
    (swap a b * swap c d) ^ 2 = 1 ∨ (swap a b * swap c d) ^ 3 = 1 := by
  by_cases hac : a = c
  · subst c; exact .inr (shared hab hcd)
  by_cases had : a = d
  · subst d; rw [swap_comm c a]; exact .inr (shared hab hcd.symm)
  by_cases hbc : b = c
  · subst c; rw [swap_comm a b]; exact .inr (shared hab.symm hcd)
  by_cases hbd : b = d
  · subst d; rw [swap_comm a b, swap_comm c b]; exact .inr (shared hab.symm hcd.symm)
  left
  rw [sq, ← mul_assoc, mul_swap_eq_swap_mul (swap a b) c d,
    swap_apply_of_ne_of_ne (Ne.symm hac) (Ne.symm hbc),
    swap_apply_of_ne_of_ne (Ne.symm had) (Ne.symm hbd),
    mul_swap_mul_self, swap_mul_self]

omit [DecidableEq X] in
private theorem long_cycle (p : Perm X) {a b c d : X} (h₁ : p a = b) (h₂ : p b = c)
    (h₃ : p c = d) (hc : c ≠ a) (hd : d ≠ a) (hs : p ^ 2 = 1 ∨ p ^ 3 = 1) : False := by
  rcases hs with h | h
  · apply hc
    simpa only [sq, Perm.mul_apply, h₁, h₂, Perm.one_apply] using congrArg (· a) h
  · apply hd
    simpa only [pow_succ, pow_zero, Perm.mul_apply, h₁, h₂, h₃, Perm.one_apply] using
      congrArg (· a) h

omit [DecidableEq X] in
private theorem fixed_point {t : Perm X} (hs : Short t) {a b c d e : X}
    (hab : a ≠ b) (hcd : c ≠ d) (hac : a ≠ c) (hbc : b ≠ c)
    (ha : t a = b) (hb : t b = a) (hc : t c = d) (hd : t d = c) (he : t e = e) : False := by
  classical
  let g := swap a c * swap b e
  let p := t * (g * t * g⁻¹)
  -- The product runs through a, c, e, d, b in this order.
  have h₁ : p a = c := by
    simp only [p, g, mul_inv_rev, swap_inv, Perm.mul_apply, swap_apply_def]
    grind
  have h₂ : p c = e := by
    simp only [p, g, mul_inv_rev, swap_inv, Perm.mul_apply, swap_apply_def]
    grind
  have h₃ : p e = d := by
    simp only [p, g, mul_inv_rev, swap_inv, Perm.mul_apply, swap_apply_def]
    grind
  exact long_cycle p h₁ h₂ h₃ (by grind) (by grind) (hs g)

variable [Infinite X]

omit [DecidableEq X] in
private theorem no_fixed_point {t : Perm X} (hs : Short t) (hi : ∀ x, t (t x) = x)
    (hn : ∀ x, t x ≠ x) : False := by
  classical
  obtain ⟨a⟩ := (inferInstance : Nonempty X)
  obtain ⟨b, hb⟩ := (show Set.Finite {a, t a} by simp).exists_notMem
  obtain ⟨c, hc⟩ := (show Set.Finite {a, t a, b, t b} by simp).exists_notMem
  obtain ⟨d, hd⟩ := (show Set.Finite {a, t a, b, t b, c, t c} by simp).exists_notMem
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hb hc hd
  let g := swap a b * swap b c * swap c d
  let p := t * (g * t * g⁻¹)
  -- The cycle of g on a, b, c, d is disjoint from its translate by t.
  have h₁ : p a = d := by
    simp only [p, g, mul_inv_rev, swap_inv, Perm.mul_apply, swap_apply_def]
    grind
  have h₂ : p d = c := by
    simp only [p, g, mul_inv_rev, swap_inv, Perm.mul_apply, swap_apply_def]
    grind
  have h₃ : p c = b := by
    simp only [p, g, mul_inv_rev, swap_inv, Perm.mul_apply, swap_apply_def]
    grind
  exact long_cycle p h₁ h₂ h₃ hc.1 hb.1 (hs g)

private theorem isSwap_of_short {t : Perm X} (hne : t ≠ 1) (ht : t ^ 2 = 1) (hs : Short t) :
    t.IsSwap := by
  have hi (x) : t (t x) = x := by rw [← Perm.mul_apply, ← sq, ht, Perm.one_apply]
  obtain ⟨e, he⟩ : ∃ e, t e = e := by
    by_contra! hn
    exact no_fixed_point hs hi hn
  obtain ⟨a, ha⟩ : ∃ a, t a ≠ a := by
    by_contra! h
    exact hne (Perm.ext h)
  refine ⟨a, t a, ha.symm, Perm.ext fun c => ?_⟩
  by_cases hac : c = a
  · subst c; simp
  by_cases hbc : c = t a
  · subst c; simp [hi]
  rw [swap_apply_of_ne_of_ne hac hbc]
  by_contra hc
  exact fixed_point hs ha.symm (Ne.symm hc) (Ne.symm hac) (Ne.symm hbc) rfl (hi a) rfl (hi c) he

/-- **A single transposition.** Exchange `a` and `b` at coordinate `i` and act as the
identity elsewhere. The case `a = b` gives the identity tuple. -/
public abbrev edge (i : ℕ) (a b : X) : ℕ → Perm X := Pi.mulSingle i (swap a b)

omit [Infinite X] in
private theorem edge_short (i : ℕ) {a b : X} (hab : a ≠ b) : Short (edge i a b) := by
  intro g
  have main := swap_short hab ((g i).injective.ne hab)
  rw [swap_apply_apply] at main
  rcases main with h | h
  · left
    funext k
    by_cases hk : k = i
    · subst k; simpa [edge] using h
    · simp [edge, hk]
  · right
    funext k
    by_cases hk : k = i
    · subst k; simpa [edge] using h
    · simp [edge, hk]

private theorem witnesses {f : Perm X} (hf : f.IsSwap) :
    (∃ g, (f * (g * f * g⁻¹)) ^ 2 ≠ 1) ∧ (∃ g, (f * (g * f * g⁻¹)) ^ 3 ≠ 1) := by
  obtain ⟨a, b, hab, rfl⟩ := hf
  obtain ⟨c, hc⟩ := (show Set.Finite {a, b} by simp).exists_notMem
  obtain ⟨d, hd⟩ := (show Set.Finite {a, b, c} by simp).exists_notMem
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hc hd
  constructor
  · refine ⟨swap b c, fun h => ?_⟩
    rw [← swap_apply_apply, swap_apply_of_ne_of_ne hab (Ne.symm hc.1), swap_apply_left] at h
    have he := congrArg (fun p : Perm X => p a) h
    simp only [sq, Perm.mul_apply, Perm.one_apply, swap_apply_def] at he
    grind
  · refine ⟨swap a c * swap b d, fun h => ?_⟩
    rw [← swap_apply_apply, Perm.mul_apply, Perm.mul_apply,
      swap_apply_of_ne_of_ne hab (Ne.symm hd.1), swap_apply_left, swap_apply_left,
      swap_apply_of_ne_of_ne hd.1 hd.2.2] at h
    have he := congrArg (fun p : Perm X => p a) h
    simp only [pow_succ, pow_zero, Perm.mul_apply, Perm.one_apply, swap_apply_def] at he
    grind

private theorem single_of_short {t : ℕ → Perm X} (hne : t ≠ 1) (ht : t ^ 2 = 1) (hs : Short t) :
    ∃ i a b, a ≠ b ∧ t = edge i a b := by
  have at_coord (i) (hi : t i ≠ 1) : (t i).IsSwap := by
    refine isSwap_of_short hi (congrFun ht i) fun g => ?_
    rcases hs (fun _ => g) with h | h
    · exact .inl (congrFun h i)
    · exact .inr (congrFun h i)
  obtain ⟨i, hi⟩ : ∃ i, t i ≠ 1 := by
    by_contra! hc
    exact hne (funext hc)
  obtain ⟨a, b, hab, he⟩ := at_coord i hi
  refine ⟨i, a, b, hab, ?_⟩
  funext j
  by_cases hij : j = i
  · subst j; simpa [edge] using he
  rw [edge, Pi.mulSingle_eq_of_ne hij]
  by_contra hj
  obtain ⟨u, hu⟩ := (witnesses (at_coord i hi)).1
  obtain ⟨v, hv⟩ := (witnesses (at_coord j hj)).2
  rcases hs (fun k => if k = i then u else v) with h | h
  · exact hu (by simpa using congrFun h i)
  · exact hv (by simpa [hij] using congrFun h j)

/-- **Automorphisms preserve single transpositions.** In the countable product of full
symmetric groups on an infinite set, every automorphism sends a nontrivial swap in one
coordinate to a nontrivial swap in one coordinate. -/
public theorem map_edge (α : MulAut (ℕ → Perm X)) (i : ℕ) {a b : X} (hab : a ≠ b) :
    ∃ j c d, c ≠ d ∧ α (edge i a b) = edge j c d := by
  apply single_of_short
  · intro h
    have he := congrFun (α.injective (h.trans (map_one α).symm)) i
    exact hab (swap_eq_one_iff.mp (by simpa [edge] using he))
  · rw [← map_pow, show edge i a b ^ 2 = 1 by
      funext k
      by_cases hk : k = i <;> simp [edge, hk, sq], map_one]
  · intro g
    obtain ⟨f, rfl⟩ := α.surjective g
    rcases edge_short i hab f with h | h
    · left; simpa only [map_pow, map_mul, map_inv, map_one] using congrArg α h
    · right; simpa only [map_pow, map_mul, map_inv, map_one] using congrArg α h

end HallGroup
