/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Algebra.Group.PUnit

/-!
# Choosing powers in finite groups of odd order

Given a relation and a sequence of elements, we choose odd exponents one at a time.
For each finite prefix we keep a map that kills the relation and the chosen powers.
Each step either realizes a large order or gives a power forced by the earlier relations
in every finite group of odd order. Taking products preserves earlier lower bounds.
-/

namespace MathlibExt.GroupTheory.OddInvolution

variable {F : Type} [Group F] (r : F) (w : ℕ → F)

/-- In every finite group of odd order, killing `r` and the first `i` prescribed powers
forces the prescribed power at `i` to be trivial. -/
@[expose] public def Forced (m : ℕ → ℕ) (i : ℕ) : Prop :=
  ∀ (Q : Type) [Group Q] [Finite Q], Odd (Nat.card Q) → ∀ φ : F →* Q,
    φ r = 1 → (∀ j < i, φ (w j ^ m j) = 1) → φ (w i ^ m i) = 1

private lemma forced_congr {m k : ℕ → ℕ} {i : ℕ} (h : ∀ j ≤ i, m j = k j)
    (hf : Forced r w m i) : Forced r w k i := by
  intro Q _ _ ho φ hr hp
  rw [← h i le_rfl]
  exact hf Q ho φ hr fun j hj => by rw [h j hj.le]; exact hp j hj

private structure Stage (n : ℕ) where
  m : ℕ → ℕ
  P : Type
  gp : Group P
  fin : Finite P
  odd : Odd (Nat.card P)
  π : F →* P
  rel : π r = 1
  assigned : ∀ i < n, Odd (m i) ∧ π (w i ^ m i) = 1
  cases : ∀ i < n, 2 ^ (i + 3) ≤ orderOf (π (w i)) ∨ Forced r w m i

attribute [local instance] Stage.gp Stage.fin

private lemma step (n : ℕ) (s : Stage r w n) :
    ∃ t : Stage r w (n + 1), ∀ i < n, t.m i = s.m i := by
  classical
  let valid (Q : Type) [Group Q] (φ : F →* Q) :=
    φ r = 1 ∧ ∀ j < n, φ (w j ^ s.m j) = 1
  by_cases h : ∃ (Q : Type) (_ : Group Q) (_ : Finite Q) (_ : Odd (Nat.card Q)) (φ : F →* Q),
      valid Q φ ∧ 2 ^ (n + 3) ≤ orderOf (φ (w n))
  · obtain ⟨Q, _, _, ho, φ, hv, hφ⟩ := h
    let ψ := φ.prod s.π
    let m := Function.update s.m n (orderOf (ψ (w n)))
    have he (i) (hi : i < n) : m i = s.m i := Function.update_of_ne hi.ne _ _
    have hodd : Odd (Nat.card (Q × s.P)) := by rw [Nat.card_prod]; exact ho.mul s.odd
    refine ⟨⟨m, Q × s.P, inferInstance, inferInstance, hodd, ψ,
      Prod.ext hv.1 s.rel, ?_, ?_⟩, he⟩
    · intro i hi
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hl | rfl
      · rw [he _ hl]
        exact ⟨(s.assigned i hl).1, Prod.ext (hv.2 i hl) (s.assigned i hl).2⟩
      · rw [show m i = orderOf (ψ (w i)) by simp [m], map_pow]
        exact ⟨hodd.of_dvd_nat (orderOf_dvd_natCard _), pow_orderOf_eq_one _⟩
    · intro i hi
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hl | rfl
      · rcases s.cases i hl with hc | hc
        · exact Or.inl (hc.trans (Nat.le_of_dvd (orderOf_pos _) orderOf_snd_dvd_orderOf))
        · exact Or.inr (forced_congr r w (fun j hj => (he j (hj.trans_lt hl)).symm) hc)
      · exact Or.inl (hφ.trans (Nat.le_of_dvd (orderOf_pos _) orderOf_fst_dvd_orderOf))
  · -- The new exponent must work even after passing to a different finite odd group.
    let U := (Finset.range (2 ^ (n + 3))).filter Odd
    let k := ∏ i ∈ U, i
    have hk : Odd k :=
      Finset.prod_induction _ Odd (fun _ _ => Odd.mul) odd_one
        (fun _ hi => (Finset.mem_filter.mp hi).2)
    have hall (Q : Type) [Group Q] [Finite Q] (ho : Odd (Nat.card Q)) (φ : F →* Q)
        (hv : valid Q φ) : φ (w n ^ k) = 1 := by
      have hl : orderOf (φ (w n)) < 2 ^ (n + 3) :=
        lt_of_not_ge fun e => h ⟨Q, inferInstance, inferInstance, ho, φ, hv, e⟩
      rw [map_pow, ← orderOf_dvd_iff_pow_eq_one]
      exact Finset.dvd_prod_of_mem (fun i => i) (Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr hl, ho.of_dvd_nat (orderOf_dvd_natCard _)⟩)
    let m := Function.update s.m n k
    have he (i) (hi : i < n) : m i = s.m i := Function.update_of_ne hi.ne _ _
    refine ⟨⟨m, s.P, s.gp, s.fin, s.odd, s.π, s.rel, ?_, ?_⟩, he⟩
    · intro i hi
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hl | rfl
      · rw [he _ hl]
        exact s.assigned i hl
      · rw [show m i = k by simp [m]]
        exact ⟨hk, hall s.P s.odd s.π ⟨s.rel, fun j hj => (s.assigned j hj).2⟩⟩
    · intro i hi
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hl | rfl
      · exact (s.cases i hl).imp_right
          (forced_congr r w (fun j hj => (he j (hj.trans_lt hl)).symm))
      · right
        intro R _ _ hR δ hδ hd
        rw [show m i = k by simp [m]]
        exact hall R hR δ ⟨hδ, fun j hj => by rw [← he j hj]; exact hd j hj⟩

private noncomputable def stages : ∀ n, Stage r w n
  | 0 => ⟨fun _ => 1, Unit, inferInstance, inferInstance, by simp, 1, by simp, by simp, by simp⟩
  | n + 1 => (step r w n (stages n)).choose

/-- Given an element `r` and a sequence `w` in a group, there are odd exponents `m i` such that
for every `n` some homomorphism to a finite group of odd order kills `r` and the first `n`
powers `w i ^ m i`. For each `i < n`, the image of `w i` has order at least `2 ^ (i + 3)`
or the power at `i` is forced in all finite odd-order targets by `r` and the earlier powers. -/
public theorem exists_odd_exponents :
    ∃ m : ℕ → ℕ, (∀ i, Odd (m i)) ∧ ∀ n : ℕ,
      ∃ (P : Type) (_ : Group P) (_ : Finite P) (_ : Odd (Nat.card P)) (π : F →* P),
        π r = 1 ∧ (∀ i < n, π (w i ^ m i) = 1) ∧
        ∀ i < n, 2 ^ (i + 3) ≤ orderOf (π (w i)) ∨ Forced r w m i := by
  let m := fun i => (stages r w (i + 1)).m i
  have stable (i n : ℕ) (h : i + 1 ≤ n) : (stages r w n).m i = m i := by
    induction n, h using Nat.le_induction with
    | base => rfl
    | succ n h ih => exact ((step r w n (stages r w n)).choose_spec i h).trans ih
  refine ⟨m, fun i => ((stages r w (i + 1)).assigned i (Nat.lt_succ_self i)).1, ?_⟩
  intro n
  let s := stages r w n
  refine ⟨s.P, s.gp, s.fin, s.odd, s.π, s.rel, ?_, ?_⟩
  · intro i hi
    rw [← stable i n hi]
    exact (s.assigned i hi).2
  · intro i hi
    exact (s.cases i hi).imp_right (forced_congr r w (fun j hj => stable j n (hj.trans_lt hi)))

end MathlibExt.GroupTheory.OddInvolution
