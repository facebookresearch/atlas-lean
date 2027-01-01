/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.PeriodicStabilizer.Chain
import Mathlib.Data.ZMod.Basic

/-!
# A periodic subgroup with two double cosets

In the union of the scheduled extensions, every subgroup member
comes from the finite subgroup of some stage. Every element comes from
some row and is covered at the scheduled step. The union subgroup
meets its conjugate by the distinguished involution only at one,
since any two witnesses lie together in some stage subgroup.
-/

@[expose] public noncomputable section

namespace MathlibExt.GroupTheory.PeriodicStabilizer

variable {s : ∀ n, Stage n} {f : ∀ n, (s n).G →* (s (n + 1)).G}
  {G : Type} [Group G] {e : ∀ n, (s n).G →* G}

private theorem assigned (link : ∀ n, Link (s n) (s (n + 1)) (f n))
    (compat : ∀ n x, e (n + 1) (f n x) = e n x) (i : ℕ) (x : (s i).G) :
    ∃ n, Covered ((s n).M.map (e n)) (e n (s n).t) (e i x) := by
  obtain ⟨j, rfl⟩ := (s i).onto x
  have old (n) (h : i ≤ n) : e n ((s n).row i j) = e i ((s i).row i j) := by
    induction n, h using Nat.le_induction with
    | base => rfl
    | succ n h ih => rw [← (link n).rows i h, compat, ih]
  let n := Nat.pair i j
  have h := (link n).covers.map (φ := e (n + 1)) le_rfl
  rw [compat, show n.unpair = (i, j) from Nat.unpair_pair i j, old n (Nat.left_le_pair i j)] at h
  exact ⟨n + 1, h⟩

private theorem separate {M : Subgroup G} {t : G}
    (inj : ∀ n, Function.Injective (e n))
    (rep : ∀ n, e n (s n).t = t)
    (mono : Monotone fun n => (s n).M.map (e n))
    (mem : ∀ x, x ∈ M ↔ ∃ n, x ∈ (s n).M.map (e n))
    (x : G) (hx : x ∈ M) (hy : t * x * t⁻¹ ∈ M) : x = 1 := by
  obtain ⟨i, hi⟩ := (mem _).mp hx
  obtain ⟨j, hj⟩ := (mem _).mp hy
  let n := max i j
  have mal := (s n).mal.map (e n) (inj n)
  have ht : t ∈ (⊤ : Subgroup (s n).G).map (e n) := ⟨_, trivial, rep n⟩
  by_contra ne
  obtain ⟨a, ha, eq⟩ := mal ht (mono (le_max_left i j) hi) ne (mono (le_max_right i j) hj)
  exact (s n).outside (inj n (eq.trans (rep n).symm) ▸ ha)

/-- From any initial stage containing an element of infinite order,
obtain a nonperiodic group with a periodic subgroup and a representative
whose double coset covers the complement and whose conjugation returns
only the identity of the subgroup to the subgroup. -/
theorem periodic_union (a : Stage 0) (inf : ∃ x : a.G, ¬ IsOfFinOrder x) :
    ∃ (G : Type) (_ : Group G) (M : Subgroup G) (t : G),
      (∃ x : G, ¬ IsOfFinOrder x) ∧ (∀ x ∈ M, IsOfFinOrder x) ∧
      (∀ x, Covered M t x) ∧ (∀ x ∈ M, t * x * t⁻¹ ∈ M → x = 1) := by
  obtain ⟨s, f, rfl, link⟩ := chain a
  obtain ⟨G, _, e, inj, compat, exhaust⟩ :=
    chain_union (fun n => (s n).G) f (fun n => (link n).inj)
  let X (n : ℕ) := (s n).M.map (e n)
  have mono : Monotone X := by
    apply monotone_nat_of_le_succ
    rintro n _ ⟨x, hx, rfl⟩
    exact ⟨f n x, (link n).le ⟨x, hx, rfl⟩, compat n x⟩
  let M := ⨆ n, X n
  let t := e 0 (s 0).t
  have rep (n) : e n (s n).t = t := by
    induction n with
    | zero => rfl
    | succ n ih => rw [← (link n).rep, compat, ih]
  have mem (x) : x ∈ M ↔ ∃ n, x ∈ X n := Subgroup.mem_iSup_of_directed mono.directed_le
  refine ⟨G, _, M, t, ?_, ?_, ?_, separate inj rep mono mem⟩
  · obtain ⟨x, hx⟩ := inf
    exact ⟨e 0 x, fun h => hx ((inj 0).isOfFinOrder_iff.mp h)⟩
  · intro x hx
    obtain ⟨n, y, hy, rfl⟩ := (mem x).mp hx
    exact (isOfFinOrder_of_finite (⟨y, hy⟩ : (s n).M)).mono
      (orderOf_map_dvd ((e n).comp (s n).M.subtype) _)
  intro x
  obtain ⟨i, y, rfl⟩ := exhaust x
  obtain ⟨n, h⟩ := assigned link compat i y
  rw [rep] at h
  exact h.map (φ := MonoidHom.id G) ((X n).map_id.le.trans (le_iSup X n))

/-- There is an initial stage containing an element of infinite order.
Use the direct product of the integers and the cyclic group of order
two with trivial subgroup, applying `isOfFinAddOrder_iff_eq_zero` in
the first coordinate. -/
theorem initial : ∃ a : Stage 0, ∃ x : a.G, ¬ IsOfFinOrder x := by
  let G := Multiplicative ℤ × Multiplicative (ZMod 2)
  let : Countable (Multiplicative ℤ) := Multiplicative.toAdd.injective.countable
  let t : G := (1, Multiplicative.ofAdd 1)
  obtain ⟨r, hr⟩ := exists_surjective_nat G
  have inv : t⁻¹ = t := Prod.ext inv_one (congrArg Multiplicative.ofAdd
    (ZMod.neg_eq_self_mod_two 1))
  have out : t ∉ (⊥ : Subgroup G) := by
    intro h
    exact one_ne_zero (α := ZMod 2) (congrArg Prod.snd (Subgroup.mem_bot.mp h))
  have mal : MalnormalIn ⊤ (⊥ : Subgroup G) := by
    intro _ _ _ h ne
    exact (ne (Subgroup.mem_bot.mp h)).elim
  let a : Stage 0 := ⟨G, ⊥, mal, fun _ h _ => Subgroup.mem_bot.mp h,
    t, inv, out, fun _ => r, hr⟩
  refine ⟨a, (Multiplicative.ofAdd (1 : ℤ), 1), ?_⟩
  intro h
  exact one_ne_zero ((isOfFinAddOrder_iff_eq_zero (1 : ℤ)).mp h.fst)

end MathlibExt.GroupTheory.PeriodicStabilizer
