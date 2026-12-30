/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.RectilinearTravelingSalesmanHardness.Matching
public import Mathlib.Data.Fintype.Sigma

/-!
# Expanding a matching into paths of unequal lengths

The last point of each block is a mark. Between marks the order of the points
is fixed. At a mark there are two possible next blocks. The matching theorem
can thus be applied to an arbitrary numbering of the points. A second application
at the level of whole blocks will contract the paths through the constraints.
-/

namespace MetaMathlibExt.Complexity.NPComplete.RectilinearTravelingSalesman

open Equiv Equiv.Perm Cslib.Complexity.PermutationConsensus.ClosestSearch

namespace Block

variable {K V : Type*} {n : K → ℕ}

/-- A block and an offset in the block, for prescribed lengths `n`. -/
public abbrev Index (n : K → ℕ) := Σ i : K, Fin (n i)

/-- Advance inside a block, or go from the end of one block to the start of
another along an allowed edge. -/
@[expose] public def Next (edge : K → K → Prop) (x y : Index n) : Prop :=
  (x.1 = y.1 ∧ x.2.val + 1 = y.2.val) ∨
    (x.2.val + 1 = n x.1 ∧ y.2.val = 0 ∧ edge x.1 y.1)

private def last (h : ∀ i, 3 ≤ n i) : K ↪ Index n where
  toFun i := ⟨i, n i - 1, by have := h i; omega⟩
  inj' _ _ he := congrArg Sigma.fst he

private theorem not_last (h : ∀ i, 3 ≤ n i) (x : Index n)
    (hx : x.2.val + 1 < n x.1) : x ∉ Set.range (last h) := by
  rintro ⟨i, rfl⟩
  change n i - 1 + 1 < n i at hx
  omega

private def move (h : ∀ i, 3 ≤ n i) (q : Perm K) (x : Index n) : Index n :=
  if h' : x.2.val + 1 < n x.1 then ⟨x.1, x.2.val + 1, h'⟩
  else ⟨q x.1, 0, by have := h (q x.1); omega⟩

private theorem exit_block (h : ∀ i, 3 ≤ n i) (q : Perm K) (i : K) :
    move h q (last h i) = ⟨q i, 0, by have := h (q i); omega⟩ := by
  rw [move]
  split
  · next hn => change n i - 1 + 1 < n i at hn; omega
  rfl

private theorem move_surj (h : ∀ i, 3 ≤ n i) (q : Perm K) :
    Function.Surjective (move h q) := by
  rintro ⟨i, j, hj⟩
  cases j with
  | zero =>
    obtain ⟨k, rfl⟩ := q.surjective i
    exact ⟨last h k, exit_block h q k⟩
  | succ j =>
    refine ⟨⟨i, j, by omega⟩, ?_⟩
    simp [move, hj]

private theorem next_iff (h : ∀ i, 3 ≤ n i) (q w : Perm K) (x y : Index n) :
    Next (fun i j => j = q i ∨ j = q (w i)) x y ↔
      y = move h q x ∨ y = move h q (w.viaEmbedding (last h) x) := by
  by_cases hx : x.2.val + 1 < n x.1
  · rw [viaEmbedding_apply_of_notMem _ _ _ (not_last h x hx), or_self, move, dite_eq_left hx]
    obtain ⟨i, j⟩ := x
    obtain ⟨k, l⟩ := y
    simp only [Next, hx.ne, false_and, or_false, Sigma.mk.inj_iff]
    constructor
    · rintro ⟨rfl, he⟩
      exact ⟨rfl, heq_of_eq (Fin.ext he.symm)⟩
    · rintro ⟨rfl, he⟩
      exact ⟨rfl, (congrArg Fin.val (eq_of_heq he)).symm⟩
  · obtain ⟨i, j⟩ := x
    have he : (⟨i, j⟩ : Index n) = last h i :=
      congrArg (Sigma.mk i) (Fin.ext (show j.val = n i - 1 by dsimp at hx; omega))
    rw [he, viaEmbedding_apply, exit_block, exit_block]
    obtain ⟨k, l⟩ := y
    have hl := h i
    change ((i = k ∧ n i - 1 + 1 = l.val) ∨
      (n i - 1 + 1 = n i ∧ l.val = 0 ∧ (k = q i ∨ k = q (w i)))) ↔ _
    rw [Nat.sub_add_cancel (by omega : 1 ≤ n i)]
    have hf : ¬ (i = k ∧ n i = l.val) := by rintro ⟨rfl, e⟩; omega
    simp only [hf, false_or, true_and]
    constructor
    · rintro ⟨hv, rfl | rfl⟩
      · exact .inl (congrArg (Sigma.mk _) (Fin.ext hv))
      · exact .inr (congrArg (Sigma.mk _) (Fin.ext hv))
    · rintro (he' | he') <;> rw [Sigma.mk.inj_iff] at he' <;>
        obtain ⟨rfl, he'⟩ := he' <;> simp [eq_of_heq he']


private theorem traversal (h : ∀ i, 3 ≤ n i) (q : Perm K) (e : Index n ≃ V)
    (p : Perm V) (hp : ∀ x, p (e x) = e (move h q x)) :
    let m := (last h).trans e.toEmbedding
    HasFirstReturn p m q ∧ (∀ v, ∃ i, p.SameCycle v (m i)) ∧
    (∀ i, p (m i) ∉ Set.range m ∧ p (p (m i)) ∉ Set.range m) := by
  let m := (last h).trans e.toEmbedding
  have step (i : K) (j : ℕ) (hj : j < n (q i)) :
      (p ^ (j + 1)) (m i) = e ⟨q i, j, hj⟩ := by
    induction j with
    | zero => rw [pow_one]; exact (hp _).trans (congrArg e (exit_block h q i))
    | succ j ih =>
      rw [pow_succ', Perm.mul_apply, ih (by omega), hp]
      simp [move, hj]
  have skip (i : K) (t : ℕ) (ht : 0 < t) (ht' : t < n (q i)) :
      (p ^ t) (m i) ∉ Set.range m := by
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero ht.ne'
    rw [step _ _ (by omega)]
    rintro ⟨k, hk⟩
    exact not_last h _ ht' ⟨k, e.injective hk⟩
  refine ⟨fun i => ⟨n (q i), by have := h (q i); omega, ?_, skip i⟩, ?_, ?_⟩
  · have := h (q i)
    exact (congrArg (fun t => (p ^ t) (m i))
      (show n (q i) = n (q i) - 1 + 1 by omega)).trans (step i _ (by omega))
  · intro v
    obtain ⟨⟨i, j⟩, rfl⟩ := e.surjective v
    obtain ⟨k, rfl⟩ := q.surjective i
    refine ⟨k, SameCycle.symm ?_⟩
    exact ⟨↑(j.val + 1 : ℕ), by rw [zpow_natCast]; exact step k _ j.isLt⟩
  · intro i
    have := h (q i)
    exact ⟨by simpa [m] using skip i 1 (by decide) (by omega),
      by simpa [sq, m] using skip i 2 (by decide) (by omega)⟩

/-- Number the points of a nonempty finite family of blocks of length at least
three by an equivalence `e` with a finite type `V`. The directed steps `D` advance
within a block and leave block `i` for either `q i` or `q (w i)`.

A single cycle on `V` using the steps in either direction exists exactly when a
permutation `a` fixing or advancing each block by `w` makes `a * q` a single cycle
on blocks. This applies `cycle_iff_matching` to the last points of the blocks. -/
public theorem tour_iff [Finite K] [Finite V] [Nonempty K] (h : ∀ i, 3 ≤ n i)
    (q w : Perm K) (e : Index n ≃ V) (D : V → V → Prop)
    (hd : ∀ x y, D (e x) (e y) ↔ Next (fun i j => j = q i ∨ j = q (w i)) x y) :
    (∃ u : Perm V, u.IsCycleOn Set.univ ∧ ∀ x, D x (u x) ∨ D (u x) x) ↔
    ∃ a : Perm K, (∀ i, a i = i ∨ a i = w i) ∧ (a * q).IsCycleOn Set.univ := by
  let := Fintype.ofFinite K
  let := Fintype.ofFinite V
  let p := e.permCongr (Equiv.ofBijective (move h q) (move_surj h q).bijective_of_finite)
  have hp (x) : p (e x) = e (move h q x) := by
    dsimp only [p]
    rw [permCongr_apply, e.symm_apply_apply]
    rfl
  let m := (last h).trans e.toEmbedding
  have hw (x) : w.viaEmbedding m (e x) = e (w.viaEmbedding (last h) x) := by
    by_cases hx : x ∈ Set.range (last h)
    · obtain ⟨i, rfl⟩ := hx
      change w.viaEmbedding m (m i) = _
      rw [viaEmbedding_apply, viaEmbedding_apply]
      rfl
    · have he : e x ∉ Set.range m := by
        rintro ⟨i, hi⟩
        exact hx ⟨i, e.injective hi⟩
      rw [viaEmbedding_apply_of_notMem _ _ _ he, viaEmbedding_apply_of_notMem _ _ _ hx]
  have iff_step (x y : V) : D x y ↔ y = p x ∨ y = p (w.viaEmbedding m x) := by
    obtain ⟨x, rfl⟩ := e.surjective x
    obtain ⟨y, rfl⟩ := e.surjective y
    rw [hd, hw, hp, hp, e.injective.eq_iff, e.injective.eq_iff, next_iff h]
  obtain ⟨k⟩ := ‹Nonempty K›
  have hn : 3 ≤ Fintype.card V := by
    rw [← Fintype.card_congr e]
    exact (h k).trans ((Fintype.card_fin (n k)).symm.le.trans
      (Fintype.card_le_of_injective (fun i : Fin (n k) => (⟨k, i⟩ : Index n)) (by
        intro i j he
        exact eq_of_heq (Sigma.mk.inj he).2)))
  obtain ⟨hr, hit, gap⟩ := traversal h q e p hp
  simp only [iff_step]
  exact cycle_iff_matching w hn hr hit gap

end Block

end MetaMathlibExt.Complexity.NPComplete.RectilinearTravelingSalesman
