/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.BinaryBranchShift.NormalIndex
public import MathlibExt.GroupTheory.BinaryBranchShift.Contraction
public import MathlibExt.GroupTheory.HigmanInfiniteSimple.Generators

/-!
# Support on binary subtrees

A group element supported on a subtree fixes its complement pointwise.
Every finite-index subgroup contains a nonidentity element supported
on each subtree. This gives a test for fixing a subtree pointwise by
commuting with all the elements supported there.
-/

@[expose] public section

namespace MathlibExt.GroupTheory.BinaryBranchShift

open Subgroup

variable {g h : Γ} {u v w : List Bool}

/-- The action of the inverse undoes the right action. -/
@[simp] theorem undo (g : Γ) (v : List Bool) : act g⁻¹ (act g v) = v := by
  rw [← act_mul, mul_inv_cancel, act_one]

/-- The right action preserves the prefix order. -/
theorem act_prefix (g : Γ) (h : u <+: v) : act g u <+: act g v := by
  obtain ⟨s, rfl⟩ := h
  rw [act_append]
  exact List.prefix_append _ _

/-- Moving a vertex moves all its descendants. -/
theorem move_below (hu : act g u ≠ u) (h : u <+: v) : act g v ≠ v := by
  intro he
  have hp := act_prefix g h
  rw [he] at hp
  rcases List.prefix_or_prefix_of_prefix hp h with ha | ha
  · exact hu (ha.eq_of_length (act_length _ _))
  · exact hu (ha.eq_of_length (act_length _ _).symm).symm

/-- An element fixes every vertex outside the subtree at the indicated prefix. -/
def Supported (g : Γ) (v : List Bool) : Prop := ∀ w, act g w ≠ w → v <+: w

/-- An element fixes the subtree at the indicated prefix pointwise. -/
def Silent (g : Γ) (v : List Bool) : Prop := ∀ w, v <+: w → act g w = w

/-- The elements of a subgroup supported on one subtree. -/
def rigid (H : Subgroup Γ) (v : List Bool) : Subgroup H where
  carrier := {x | Supported x.val v}
  one_mem' := fun w h => (h (act_one w)).elim
  mul_mem' := by
    intro x y hx hy w h
    by_cases he : act x.val w = w
    · exact hy w (fun ht => h ((congrArg (act y.val) he).trans ht))
    exact hx w he
  inv_mem' := by
    intro x hx w h
    exact hx w fun he => h (by change act x.val⁻¹ w = w; exact
      (congrArg (act x.val⁻¹) he.symm).trans (undo _ _))

/-- Support passes to ancestors. -/
theorem Supported.up (h : Supported g v) (p : u <+: v) : Supported g u :=
  fun w hw => p.trans (h w hw)

/-- Elements supported on a subtree fix its root. -/
theorem Supported.fixes (h : Supported g v) : act g v = v := by
  by_contra hn
  have hm : act g (act g v) ≠ act g v := fun he => hn (g.val.symm.injective he)
  exact hn ((h _ hm).eq_of_length (act_length _ _).symm).symm

/-- Conjugation transports support by the right action. -/
theorem Supported.conj (p : Supported g v) (h : Γ) :
    Supported (h⁻¹ * g * h) (act h v) := by
  intro w hw
  have he : act h (act h⁻¹ w) = w := by rw [← act_mul, inv_mul_cancel, act_one]
  have hm : act g (act h⁻¹ w) ≠ act h⁻¹ w := fun h' => hw ((congrArg (act h) h').trans he)
  exact he ▸ act_prefix h (p _ hm)

/-- Prefix incomparability of binary vertices, as in `ThompsonV.Incomp`. -/
abbrev Apart (v w : List Bool) : Prop := ThompsonV.Incomp v w

/-- Distinct vertices of equal depth are incomparable. -/
theorem apart_of_ne (hl : u.length = v.length) (hne : u ≠ v) : Apart u v :=
  ⟨fun h => hne (h.eq_of_length hl), fun h => hne (h.eq_of_length hl.symm).symm⟩

/-- Support disjoint from a subtree implies pointwise fixation there. -/
theorem Supported.silent (h : Supported g u) (ha : Apart u v) : Silent g v := by
  intro w hw
  by_contra he
  exact (List.prefix_or_prefix_of_prefix (h w he) hw).elim ha.1 ha.2

/-- A common element of two disjoint supports is the identity. -/
theorem Supported.trivial (h : Supported g u) (k : Supported g v) (ha : Apart u v) :
    g = 1 := by
  apply act_ext
  intro w
  rw [act_one]
  by_contra he
  exact he (h.silent ha _ (k _ he))

/-- Pointwise fixation of a subtree implies commutation with every element
supported there. -/
theorem Silent.commutes {h' : Γ} (h : Silent g v) (k : Supported h' v) : Commute g h' := by
  apply act_ext
  intro w
  by_cases hp : v <+: w
  · have hm := act_prefix h' hp
    rw [k.fixes] at hm
    rw [act_mul, act_mul, h w hp, h _ hm]
  have he : ¬ v <+: act g w := by
    intro hx
    have ht := h _ hx
    exact hp (g.val.symm.injective ht ▸ hx)
  rw [act_mul, act_mul, not_not.mp (mt (k w) hp), not_not.mp (mt (k _) he)]

/-- Independent sections of a finite-index subgroup have finite index. -/
theorem side_index (H : Subgroup Γ) [H.FiniteIndex] (i : Bool) : (onSide H i).FiniteIndex := by
  let K := (projection (!i)).ker
  let f := (projection i).comp K.subtype
  let L := H.comap (fixers.subtype.comp K.subtype)
  have hr : f.range.FiniteIndex := by
    apply finiteIndex_of_le (H := branch)
    intro x hx
    obtain ⟨g, _, hg, rfl, he⟩ := branch_copy hx i
    exact ⟨⟨⟨g, hg⟩, he⟩, rfl⟩
  have hm : (L.map f).FiniteIndex := by
    have : (L ⊔ f.ker).FiniteIndex := finiteIndex_of_le (H := L) le_sup_left
    rw [finiteIndex_iff, index_map]
    exact mul_ne_zero index_ne_zero index_ne_zero
  apply finiteIndex_of_le (H := L.map f)
  rintro _ ⟨x, hx, rfl⟩
  exact ⟨x.val.val, hx, x.val.property, rfl, x.property⟩

/-- If a root fixer has trivial section opposite `i` and its section at `i` is supported at `v`,
it is supported at `i :: v`. -/
theorem lift_supported {i : Bool} (hf : root g false = false) (ho : sec g (!i) = 1)
    (hs : Supported (sec g i) v) : Supported g (i :: v) := by
  rintro (_ | ⟨j, w⟩) hm
  · exact (hm (act_nil _)).elim
  rw [act_cons, root_fix hf] at hm
  by_cases h : j = i
  · subst j
    exact List.cons_prefix_cons.mpr ⟨rfl, hs w fun he => hm (by rw [he])⟩
  have hj : j = !i := by cases i <;> cases j <;> simp_all
  exact (hm (by rw [hj, ho, act_one])).elim

/-- Any subtree supports a nonidentity element of any finite-index subgroup. -/
theorem exists_rigid (H : Subgroup Γ) [H.FiniteIndex] (v : List Bool) :
    ∃ g ∈ H, Supported g v ∧ g ≠ 1 := by
  induction v generalizing H with
  | nil =>
    by_contra! he
    have ht : H = ⊥ := bot_unique fun x hx => mem_bot.mpr (he x hx fun _ _ => List.nil_prefix)
    have : Finite H := by rw [ht]; infer_instance
    have := (finite_iff_finite_and_finiteIndex H).mpr ⟨this, inferInstance⟩
    exact not_finite Γ
  | cons i v ih =>
    have := side_index H i
    obtain ⟨x, ⟨g, hg, hf, rfl, ho⟩, hs, hn⟩ := ih (onSide H i)
    exact ⟨g, hg, lift_supported hf ho hs, fun h => hn (by rw [h, sec_one])⟩

/-- An element commuting with a nonidentity element supported at a
vertex fixes that vertex. -/
theorem fixes_of_commute (hs : Supported g v) (hn : g ≠ 1) (hc : Commute h g) :
    act h v = v := by
  by_contra he
  have hh := hs.conj h
  rw [mul_assoc, ← hc.eq, inv_mul_cancel_left] at hh
  exact hn (hh.trivial hs (apart_of_ne (act_length _ _) he))

/-- Commuting with the rigid subgroup inside any finite-index subgroup
forces pointwise fixation of the subtree. -/
theorem silent_of_commutes (H : Subgroup Γ) [H.FiniteIndex]
    (h : ∀ x ∈ H, Supported x v → Commute g x) : Silent g v := by
  intro w hw
  obtain ⟨x, hx, hs, hn⟩ := exists_rigid H w
  exact fixes_of_commute hs hn (h _ hx (hs.up hw))

/-- If for each vertex of level `n` a subgroup contains every element of a given finite-index
subgroup supported at that vertex, then it has finite index. -/
theorem index_of_rigids (H : Subgroup Γ) [H.FiniteIndex] (K : Subgroup Γ) (n : ℕ)
    (h : ∀ v : List Bool, v.length = n → ∀ g ∈ H, Supported g v → g ∈ K) : K.FiniteIndex := by
  induction n generalizing H K with
  | zero =>
    exact finiteIndex_of_le (H := H) fun g hg => h [] rfl g hg (fun _ _ => List.nil_prefix)
  | succ n ih =>
    apply index_of_sides
    intro i
    have := side_index H i
    refine ih (onSide H i) (onSide K i) ?_
    rintro v hv _ ⟨g, hg, hf, rfl, ho⟩ hs
    exact ⟨g, h (i :: v) (by simp [hv]) g hg (lift_supported hf ho hs), hf, rfl, ho⟩

end MathlibExt.GroupTheory.BinaryBranchShift
