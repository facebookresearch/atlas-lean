/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.PeriodicStabilizer.Extension
public import Mathlib.Data.Nat.Pairing
import Mathlib.Algebra.Colimit.DirectLimit

/-!
# Scheduling the extensions and embedding the chain

At stage `n` record an enumeration of the current group in row `n`
and retain the images of all earlier rows. In passing to the next
stage, cover entry `j` of row `i` if `n = Nat.pair i j`. Since
`i ≤ Nat.pair i j`, the row is already available. Mathlib's direct
limit gives compatible embeddings in a common group.
-/

@[expose] public noncomputable section

namespace MathlibExt.GroupTheory.PeriodicStabilizer

/-- A countable group with a finite malnormal subgroup without
involutions, an involution outside the subgroup, and a table whose
current row enumerates the group. -/
structure Stage (n : ℕ) where
  /-- The current group carrier. -/
  G : Type
  /-- The group operations. -/
  [group : Group G]
  /-- The carrier is countable. -/
  [countable : Countable G]
  /-- The current subgroup. -/
  M : Subgroup G
  /-- The subgroup is finite. -/
  [finite : Finite M]
  /-- The subgroup is malnormal in the whole group. -/
  mal : MalnormalIn ⊤ M
  /-- No nonidentity subgroup member squares to one. -/
  odd : ∀ x ∈ M, x * x = 1 → x = 1
  /-- The distinguished double coset representative. -/
  t : G
  /-- The representative is self-inverse. -/
  inv : t⁻¹ = t
  /-- The representative is outside the subgroup. -/
  outside : t ∉ M
  /-- The rows of elements to cover. -/
  row : ℕ → ℕ → G
  /-- This stage supplies an enumeration in its own row. -/
  onto : Function.Surjective (row n)

attribute [instance] Stage.group Stage.countable Stage.finite

variable {n : ℕ}

/-- An embedding between successive stages preserving the distinguished
element and the old rows, mapping the old subgroup into the new one
and covering the scheduled entry in the new stage. -/
structure Link (a : Stage n) (b : Stage (n + 1)) (f : a.G →* b.G) : Prop where
  /-- The map is injective. -/
  inj : Function.Injective f
  /-- The subgroup image lies in the next subgroup. -/
  le : a.M.map f ≤ b.M
  /-- The representative is preserved. -/
  rep : f a.t = b.t
  /-- All rows up to and including the current one are preserved. -/
  rows : ∀ i ≤ n, ∀ j, f (a.row i j) = b.row i j
  /-- The scheduled entry is covered in the next group. -/
  covers : Covered b.M b.t (f (a.row n.unpair.1 n.unpair.2))

private theorem successor (a : Stage n) : ∃ (b : Stage (n + 1)) (f : a.G →* b.G), Link a b f := by
  obtain ⟨Q, _, _, f, P, fin, inj, le, mal, odd, h⟩ :=
    extend a.mal a.odd a.inv a.outside (a.row n.unpair.1 n.unpair.2)
  have out : f a.t ∉ P := by
    intro ht
    have inv : (f a.t)⁻¹ = f a.t := by rw [← map_inv, a.inv]
    have eq := odd _ ht (by simpa only [inv] using inv_mul_cancel (f a.t))
    exact a.outside ((inj (eq.trans (map_one f).symm)).symm ▸ a.M.one_mem)
  obtain ⟨r, hr⟩ := exists_surjective_nat Q
  let row (i : ℕ) := if i ≤ n then f ∘ a.row i else r
  have sur : Function.Surjective (row (n + 1)) := by simpa [row] using hr
  let b : Stage (n + 1) := ⟨Q, P, mal, odd, f a.t, by rw [← map_inv, a.inv], out, row, sur⟩
  refine ⟨b, f, inj, le, rfl, ?_, h⟩
  intro i hi j
  change f (a.row i j) = row i j
  simp [row, hi]

/-- Starting from any initial stage there is a sequence of stages with
successive embeddings satisfying the scheduling requirements. -/
theorem chain (a : Stage 0) :
    ∃ (s : ∀ n, Stage n) (f : ∀ n, (s n).G →* (s (n + 1)).G),
      s 0 = a ∧ ∀ n, Link (s n) (s (n + 1)) (f n) := by
  choose next f ok using fun n (a : Stage n) => successor a
  let s : ∀ n, Stage n := Nat.rec a next
  exact ⟨s, fun n => f n (s n), rfl, fun n => ok n (s n)⟩

/-- A chain of injective group homomorphisms indexed by the naturals
embeds compatibly in a group exhausted by the images. This uses
`DirectLimit.mk_injective`, `DirectLimit.mk_apply` and
`DirectLimit.exists_eq_mk` for the composites along the chain. -/
theorem chain_union (G : ℕ → Type) [∀ n, Group (G n)] (f : ∀ n, G n →* G (n + 1))
    (inj : ∀ n, Function.Injective (f n)) :
    ∃ (Q : Type) (_ : Group Q) (e : ∀ n, G n →* Q),
      (∀ n, Function.Injective (e n)) ∧ (∀ n x, e (n + 1) (f n x) = e n x) ∧
      ∀ q, ∃ n x, e n x = q := by
  let F (i j : ℕ) (h : i ≤ j) : G i →* G j :=
    Nat.leRecOn (motive := fun k => G i →* G k) h (@fun k g => (f k).comp g) (MonoidHom.id _)
  have succ (i j) (h : i ≤ j) (x) : F i (j + 1) (Nat.le_succ_of_le h) x = f j (F i j h x) := by
    unfold F
    rw [Nat.leRecOn_succ h]
    rfl
  have self (i x) : F i i le_rfl x = x := by unfold F; rw [Nat.leRecOn_self]; rfl
  let sys : DirectedSystem G (fun i j h => F i j h) := by
    refine ⟨self, ?_⟩
    intro k j i hij hjk x
    induction k, hjk using Nat.le_induction with
    | base => rw [self]
    | succ k h ih => rw [succ _ _ h, succ i k (hij.trans h), ih]
  have all (i j) (h : i ≤ j) : Function.Injective (F i j h) := by
    induction j, h using Nat.le_induction with
    | base => intro x y e; rwa [self, self] at e
    | succ j h ih =>
      intro x y e
      rw [succ _ _ h, succ _ _ h] at e
      exact ih (inj j e)
  let e (i : ℕ) : G i →* DirectLimit G F :=
    { toFun := fun x => ⟦⟨i, x⟩⟧
      map_one' := (DirectLimit.one_def i).symm
      map_mul' := fun x y => (DirectLimit.mul_def i x y).symm }
  refine ⟨_, _, e, DirectLimit.mk_injective F all, ?_, ?_⟩
  · intro i x
    have eq : e (i + 1) (F i (i + 1) (Nat.le_succ i) x) = e i x := DirectLimit.mk_apply ..
    rwa [succ i i le_rfl, self] at eq
  intro q
  obtain ⟨i, x, rfl⟩ := DirectLimit.exists_eq_mk F q
  exact ⟨i, x, rfl⟩

end MathlibExt.GroupTheory.PeriodicStabilizer
