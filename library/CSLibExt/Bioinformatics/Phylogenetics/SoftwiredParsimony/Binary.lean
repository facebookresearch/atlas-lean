/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Bioinformatics.Phylogenetics.SoftwiredParsimony.Switching
public import CSLibExt.Bioinformatics.Phylogenetics.Parsimony
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Data.Finset.Max

/-!
# Compiling a parent table into a binary pruning tree

Each vertex starts with a pair of marker leaves. A maximal nonroot is attached to its
parent's tree on the left. The right edge carries the parent's state unchanged. Repeating
this operation produces a chain at each vertex, with one charged edge per actual child.
-/

@[expose] public section

namespace Cslib.Bioinformatics.Phylogenetics.Parsimony.Binary

open FelsensteinPruning MinTropical Finset

variable {A V : Type}

/-- Binary pruning trees with states and marker labels in `A`. -/
abbrev Code (A : Type) := Tree A A Cost

/-- No charge and no restriction on the incident states. -/
def free (_ _ : A) : Cost := trop 0

/-- Zero for equal states, and forbidden otherwise. -/
def same [DecidableEq A] (a b : A) : Cost := trop (if a = b then 0 else ⊤)

variable [DecidableEq A]

/-- Two markers, the first imposing the observation if present. -/
def marker (d : A) (o : Option A) : Code A :=
  .node (if o.isSome then same else free) (.leaf (o.getD d)) free (.leaf d)

/-- Charge `D` on the left, and require the right child to keep the current state. -/
def attachChild (D : A → A → ℕ) (l t : Code A) : Code A :=
  .node (fun a b => trop (D a b : WithTop ℕ)) l same t

/-- A finite cost realized by a labeling agreeing with all markers at a given root state. -/
def Realizes (t : Code A) (a : A) (c : ℕ) : Prop :=
  ∃ z, Agrees id t a z ∧ edgeCost t a z = c

/-- A marker costs zero and pins the root precisely when an observation is present. -/
theorem marker_iff (d : A) (o : Option A) (a : A) (c : ℕ) :
    Realizes (marker d o) a c ↔ (∀ b, o = some b → a = b) ∧ c = 0 := by
  constructor
  · rintro ⟨z, hz, he⟩
    cases o with
    | none =>
      have he' : (0 : WithTop ℕ) = ↑c := by simpa [marker, edgeCost, free] using he
      exact ⟨by simp, WithTop.coe_eq_coe.mp he'.symm⟩
    | some b =>
      have h : z.1.1 = b := hz.1
      have ha : a = b := by
        by_contra hne
        simp [marker, edgeCost, h, same, free, hne] at he
      have he' : (0 : WithTop ℕ) = ↑c := by simpa [marker, edgeCost, h, same, free, ha] using he
      exact ⟨by simp [ha], WithTop.coe_eq_coe.mp he'.symm⟩
  · rintro ⟨h, rfl⟩
    refine ⟨((o.getD d, PUnit.unit), (d, PUnit.unit)), ⟨rfl, rfl⟩, ?_⟩
    cases o with
    | none => simp [marker, edgeCost, free]
    | some b => simp [marker, edgeCost, free, same, h b rfl]

/-- The finite costs of attaching one branch are exactly the two finite subtree costs
plus the directed substitution cost to the left child. -/
theorem attach_iff (D : A → A → ℕ) (l t : Code A) (a : A) (c : ℕ) :
    Realizes (attachChild D l t) a c ↔ ∃ b i j,
      Realizes l b i ∧ Realizes t a j ∧ c = D a b + i + j := by
  constructor
  · rintro ⟨⟨⟨b, u⟩, ⟨a', v⟩⟩, hu, he⟩
    have ha : a = a' := by
      by_contra h
      simp [attachChild, edgeCost, same, h] at he
    subst a'
    simp only [attachChild, edgeCost, same, untrop_trop, ↓reduceIte, zero_add] at he
    have h₁ : edgeCost l b u ≠ ⊤ := by
      intro h
      simp [h] at he
    have h₂ : edgeCost t a v ≠ ⊤ := by
      intro h
      simp [h] at he
    obtain ⟨i, hi⟩ := WithTop.ne_top_iff_exists.mp h₁
    obtain ⟨j, hj⟩ := WithTop.ne_top_iff_exists.mp h₂
    refine ⟨b, i, j, ⟨u, hu.1, hi.symm⟩, ⟨v, hu.2, hj.symm⟩, ?_⟩
    apply WithTop.coe_eq_coe.mp
    rw [WithTop.coe_add, WithTop.coe_add, hi, hj]
    exact he.symm
  · rintro ⟨b, i, j, ⟨u, hu, hi⟩, ⟨v, hv, hj⟩, rfl⟩
    refine ⟨((b, u), (a, v)), ⟨hu, hv⟩, ?_⟩
    simp [attachChild, edgeCost, same, hi, hj]

variable [DecidableEq V] (r : V) (p : V → V) (h : V → ℕ) (D : A → A → ℕ)

/-- Merge the maximal vertices first, removing each from the active set after attaching it. -/
noncomputable def fold (B : Finset V) (t : V → Code A) : Code A :=
  if hb : B.Nonempty then
    let x := (B.exists_max_image h hb).choose
    fold (B.erase x) (Function.update t (p x) (attachChild D (t x) (t (p x))))
  else t r
termination_by B.card
decreasing_by exact card_erase_lt_of_mem (B.exists_max_image h hb).choose_spec.1

/-- A forest labeling pays each active tree cost and each remaining parent edge once. -/
def Budget (B : Finset V) (t : V → Code A) (a : A) (c : ℕ) : Prop :=
  ∃ (f : V → A) (w : V → ℕ), f r = a ∧
    (∀ v ∈ insert r B, Realizes (t v) (f v) (w v)) ∧
    c = (∑ v ∈ insert r B, w v) + ∑ v ∈ B, D (f (p v)) (f v)

/-- Updating one summand, by `Finset.sum_update_of_mem` and `Finset.sum_erase_add`. -/
private theorem reweight (S : Finset V) {y : V} (hy : y ∈ S) (w : V → ℕ) (a : ℕ) :
    (∑ v ∈ S, Function.update w y a v) + w y = (∑ v ∈ S, w v) + a := by
  rw [sum_update_of_mem hy, sdiff_singleton_eq_erase, add_assoc, sum_erase_add _ _ hy, add_comm]

private theorem budget_step (x : V) (B : Finset V) (hx : x ∉ B) (hxr : x ≠ r)
    (hpx : p x ∈ insert r B) (hrest : ∀ v ∈ B, p v ≠ x)
    (t : V → Code A) (a : A) (c : ℕ) :
    Budget r p D B (Function.update t (p x) (attachChild D (t x) (t (p x)))) a c ↔
      Budget r p D (insert x B) t a c := by
  have hx' : x ∉ insert r B := by simp [hx, hxr]
  have hne : p x ≠ x := by rintro h; exact hx' (h ▸ hpx)
  constructor
  · rintro ⟨f, w, hr, ht, hc⟩
    have hh := ht (p x) hpx
    rw [Function.update_self, attach_iff] at hh
    obtain ⟨b, i, j, h₁, h₂, he⟩ := hh
    let g := Function.update f x b
    let w' := Function.update (Function.update w (p x) j) x i
    have eq (v) (hv : v ∈ insert r B) : g v = f v :=
      Function.update_of_ne (by rintro rfl; contradiction) _ _
    refine ⟨g, w', (eq r (mem_insert_self ..)).trans hr, ?_, ?_⟩
    · rw [insert_comm]
      intro v hv
      rcases mem_insert.mp hv with rfl | hv
      · simpa [w', g] using h₁
      rw [eq _ hv, show w' v = Function.update w (p x) j v from
        Function.update_of_ne (by rintro rfl; contradiction) _ _]
      by_cases h : v = p x
      · subst v; simpa using h₂
      · simpa [h] using ht v hv
    · have es : (∑ v ∈ B, D (g (p v)) (g v)) = ∑ v ∈ B, D (f (p v)) (f v) := by
        apply sum_congr rfl
        intro v hv
        rw [eq _ (mem_insert_of_mem hv)]
        simp [g, hrest v hv]
      rw [insert_comm, sum_insert hx', sum_insert hx, eq _ hpx, es]
      unfold w' g
      rw [Function.update_self, Function.update_self, sum_update_of_notMem hx']
      have := reweight _ hpx w j
      omega
  · rintro ⟨f, w, hr, ht, hc⟩
    rw [insert_comm] at ht hc
    let d := D (f (p x)) (f x) + w x + w (p x)
    refine ⟨f, Function.update w (p x) d, hr, ?_, ?_⟩
    · intro v hv
      by_cases h : v = p x
      · subst v
        rw [Function.update_self, Function.update_self, attach_iff]
        exact ⟨_, _, _, ht x (mem_insert_self ..), ht _ (mem_insert_of_mem hpx), rfl⟩
      · simpa [h] using ht v (mem_insert_of_mem hv)
    · rw [sum_insert hx', sum_insert hx] at hc
      have := reweight _ hpx w d
      unfold d at *
      omega

/-- For a ranked parent table every finite cost at each root state is preserved and reflected
by the binary compilation. -/
theorem fold_iff (B : Finset V) (hr : Ranked r B p h) (t : V → Code A) (a : A) (c : ℕ) :
    Realizes (fold r p h D B t) a c ↔ Budget r p D B t a c := by
  induction B using Finset.strongInductionOn generalizing t with
  | _ B ih =>
    rw [fold]
    split
    next hb =>
      let x := (B.exists_max_image h hb).choose
      have hx : x ∈ B := (B.exists_max_image h hb).choose_spec.1
      have hm : ∀ v ∈ B, h v ≤ h x := (B.exists_max_image h hb).choose_spec.2
      have hxr : x ≠ r := fun e => hr.1 (e ▸ hx)
      have low (v) (hv : v ∈ B) : p v ≠ x := by
        have hlt := (hr.2 v hv).2.trans_le (hm v hv)
        exact fun e => hlt.ne (congrArg h e)
      have hp (v) (hv : v ∈ B) : p v ∈ insert r (B.erase x) := by
        rcases mem_insert.mp (hr.2 v hv).1 with hv' | hv'
        · exact mem_insert.mpr (.inl hv')
        · exact mem_insert_of_mem (mem_erase.mpr ⟨low v hv, hv'⟩)
      have ht : Ranked r (B.erase x) p h := ⟨fun h => hr.1 (mem_of_mem_erase h),
        fun v hv => ⟨hp _ (mem_of_mem_erase hv), (hr.2 _ (mem_of_mem_erase hv)).2⟩⟩
      have he := budget_step r p D x (B.erase x) (notMem_erase x B) hxr (hp x hx)
        (fun v hv => low _ (mem_of_mem_erase hv)) t a c
      rw [insert_erase hx] at he
      exact (ih _ (erase_ssubset hx) ht _).trans he
    next hb =>
      rw [not_nonempty_iff_eq_empty.mp hb]
      constructor
      · intro ht
        exact ⟨fun _ => a, fun _ => c, rfl, by simpa using ht, by simp⟩
      · rintro ⟨f, w, he, ht, hsum⟩
        have hw : c = w r := by simpa using hsum
        rw [hw, ← he]
        exact ht r (mem_insert_self ..)

end Cslib.Bioinformatics.Phylogenetics.Parsimony.Binary
