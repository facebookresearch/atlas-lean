/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Dynamics.ReactionReachability
public import Mathlib.ModelTheory.Arithmetic.Presburger.Semilinear.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# A finite reaction network with nonsemilinear closure

The four-reaction doubling network in the proof of Corollary 3.8 of Hoessly, Wiuf and Xia
has two phases. One transfers molecules one for one, the other two for one. The number of
completed cycles bounds the population exponentially, and exact doubling is attainable.
A semilinear set with bounded vertical fibers has at most linear growth.
-/

@[expose] public section

namespace ReactionNetworkAlgebra.Network

open MathlibExt.Biology.Dynamics.ComplexBalanced Set
open scoped Pointwise

private theorem linear_bound {T : Set (ℕ × ℕ)} (h : IsLinearSet T) (f : ℕ → ℕ)
    (hf : ∀ p ∈ T, p.2 ≤ f p.1) : ∃ C : ℕ, ∀ p ∈ T, p.2 ≤ C * (p.1 + 1) := by
  classical
  obtain ⟨a, t, rfl⟩ := isLinearSet_iff.mp h
  let K := t.sup Prod.snd
  have bound (p : ℕ × ℕ) (hp : p ∈ t) : p.2 ≤ K * p.1 := by
    by_cases hz : p.1 = 0
    · let m := f a.1 + 1
      have hm := (AddSubmonoid.closure (t : Set (ℕ × ℕ))).nsmul_mem
        (AddSubmonoid.subset_closure (show p ∈ (t : Set _) from hp)) m
      have hb := hf (a + m • p) ⟨m • p, hm, rfl⟩
      change a.2 + m • p.2 ≤ f (a.1 + m • p.1) at hb
      simp only [hz, smul_zero, add_zero, nsmul_eq_mul] at hb
      by_contra! hn
      have hpos : 0 < p.2 := by omega
      have hm' := Nat.le_mul_of_pos_right m hpos
      dsimp [m] at hb hm'
      omega
    · calc p.2 ≤ K := Finset.le_sup (f := Prod.snd) hp
           _ ≤ K * p.1 := Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero hz)
  refine ⟨a.2 + K, ?_⟩
  rintro _ ⟨p, hp, rfl⟩
  have hb : p.2 ≤ K * p.1 := by
    induction hp using AddSubmonoid.closure_induction with
    | mem x hx => exact bound x hx
    | zero => simp
    | add x y _ _ hx hy => simpa [Nat.mul_add] using Nat.add_le_add hx hy
  change a.2 + p.2 ≤ (a.2 + K) * (a.1 + p.1 + 1)
  nlinarith only [hb, Nat.zero_le (a.2 * p.1), Nat.zero_le ((a.2 + K) * a.1), Nat.zero_le K]

private theorem semilinear_bound {T : Set (ℕ × ℕ)} (h : IsSemilinearSet T) (f : ℕ → ℕ)
    (hf : ∀ p ∈ T, p.2 ≤ f p.1) : ∃ C : ℕ, ∀ p ∈ T, p.2 ≤ C * (p.1 + 1) := by
  classical
  obtain ⟨U, hu, rfl⟩ := isSemilinearSet_iff.mp h
  have hb (s : U) := linear_bound (hu s s.property) f (fun p hp => hf p ⟨s, s.property, hp⟩)
  choose C hC using hb
  refine ⟨Finset.univ.sup C, ?_⟩
  rintro p ⟨s, hs, hp⟩
  exact (hC ⟨s, hs⟩ p hp).trans (Nat.mul_le_mul_right _ (Finset.le_sup (Finset.mem_univ _)))

/-- Molecule counts of the five species in the doubling subsystem.

Sources: Hoessly, Wiuf and Xia, arXiv:2105.04353, proof of Corollary 3.8. -/
private abbrev Counts := Fin 5 → ℕ

/-- Counts in order: first phase, transfer pool, doubling pool, second phase, cycle counter.

Sources: Hoessly, Wiuf and Xia, arXiv:2105.04353, proof of Corollary 3.8. -/
private def mark (p a b q n : ℕ) : Counts := ![p, a, b, q, n]

/-- In phase zero transfer `S₂` to `S₁`, then switch to phase three. There convert `S₁` to
`2S₂`, then return to phase zero and increment `S₄`.

Sources: Hoessly, Wiuf and Xia, arXiv:2105.04353, four reactions in Corollary 3.8. -/
def doubling : ReactionNetwork (Fin 5) (Fin 4) where
  src := ![![1, 0, 1, 0, 0], ![1, 0, 0, 0, 0], ![0, 1, 0, 1, 0], ![0, 0, 0, 1, 0]]
  prod := ![![1, 1, 0, 0, 0], ![0, 0, 0, 1, 0], ![0, 0, 2, 1, 0], ![1, 0, 0, 0, 1]]

private theorem phase_bound {z : Counts} (hz : Reaches doubling (mark 1 0 1 0 0) z) :
    (z 0 = 1 ∧ z 3 = 0 ∧ z 1 + z 2 ≤ 2 ^ z 4) ∨
    (z 0 = 0 ∧ z 3 = 1 ∧ 2 * z 1 + z 2 ≤ 2 ^ (z 4 + 1)) := by
  induction hz with
  | refl => decide
  | tail _ hs ih =>
    obtain ⟨j, d, rfl, rfl⟩ := hs
    fin_cases j <;>
      simp [pair, doubling, Nat.add_comm 1 _, pow_succ] at ih ⊢ <;> omega

private theorem transfer (a b n : ℕ) :
    Reaches doubling (mark 1 a b 0 n) (mark 1 (a + b) 0 0 n) := by
  induction b generalizing a with
  | zero => exact .refl
  | succ b ih =>
    apply Relation.ReflTransGen.head (b := mark 1 (a + 1) b 0 n)
    · refine ⟨0, mark 0 a b 0 n, ?_, ?_⟩ <;> funext i <;> fin_cases i <;>
        simp [pair, doubling, mark] <;> omega
    · rw [show a + (b + 1) = (a + 1) + b by omega]
      exact ih (a + 1)

private theorem doublePool (a b n : ℕ) :
    Reaches doubling (mark 0 a b 1 n) (mark 0 0 (2 * a + b) 1 n) := by
  induction a generalizing b with
  | zero => simp only [Nat.mul_zero, Nat.zero_add]; exact .refl
  | succ a ih =>
    apply Relation.ReflTransGen.head (b := mark 0 a (b + 2) 1 n)
    · refine ⟨2, mark 0 a b 0 n, ?_, ?_⟩ <;> funext i <;> fin_cases i <;>
        simp [pair, doubling, mark] <;> omega
    · rw [show 2 * (a + 1) + b = 2 * a + (b + 2) by omega]
      exact ih (b + 2)

private theorem attain (n : ℕ) :
    Reaches doubling (mark 1 0 1 0 0) (mark 1 0 (2 ^ n) 0 n) := by
  induction n with
  | zero => exact .refl
  | succ n ih =>
    have h₁ := ih.trans (transfer 0 (2 ^ n) n)
    have h₂ : Reaches doubling (mark 1 0 1 0 0) (mark 0 (2 ^ n) 0 1 n) := by
      apply h₁.tail
      refine ⟨1, mark 0 (2 ^ n) 0 0 n, ?_, ?_⟩ <;> funext i <;> fin_cases i <;>
        simp [pair, doubling, mark]
    apply (h₂.trans (doublePool (2 ^ n) 0 n)).tail
    refine ⟨3, mark 0 0 (2 * 2 ^ n) 0 n, ?_, ?_⟩ <;> funext i <;> fin_cases i <;>
      simp [pair, doubling, mark, pow_succ, Nat.mul_comm, Nat.add_comm]

/-- The five-species, four-reaction doubling network has a closure that is not a
semilinear subset of the pair of count spaces (with ordinary componentwise addition).

Sources: Hoessly, Wiuf and Xia, arXiv:2105.04353, Corollary 3.8. Its proof uses a nonsemilinear
reachable set of the four-reaction subsystem and adds `S₅ → S₀ + S₂` to obtain a network with
nonsemilinear closure. The stronger conclusion that the subsystem's own closure is nonsemilinear,
without that fifth reaction, is derived here. -/
theorem not_isSemilinearSet_doubling_closure :
    ¬ IsSemilinearSet {p : (Fin 5 → ℕ) × (Fin 5 → ℕ) | ⟨p.1, p.2⟩ ∈ closure doubling} := by
  intro hs
  let diag := (AddMonoidHom.id Counts).prod (AddMonoidHom.id Counts)
  let offset := diag '' (univ : Set Counts)
  have ho : IsSemilinearSet offset := IsSemilinearSet.univ.image diag
  let D := {p : Counts × Counts | ReactionPair.mk p.1 p.2 ∈ closure doubling} + offset
  have hD : IsSemilinearSet D := hs.add ho
  let start := mark 1 0 1 0 0
  let fiber := D ∩ (AddMonoidHom.fst Counts Counts) ⁻¹' {start}
  have hF : IsSemilinearSet fiber := hD.inter ((IsSemilinearSet.singleton start).preimage _)
  let proj : Counts × Counts →+ ℕ × ℕ :=
    { toFun := fun p => (p.2 4, p.2 2), map_zero' := rfl, map_add' := fun _ _ => rfl }
  have memD (x z : Counts) : (x, z) ∈ D ↔ Reaches doubling x z := by
    rw [reaches_iff]
    constructor
    · rintro ⟨⟨a, b⟩, hab, _, ⟨d, _, rfl⟩, e⟩
      exact ⟨⟨a, b⟩, hab, d, (congrArg Prod.fst e).symm, (congrArg Prod.snd e).symm⟩
    · rintro ⟨⟨a, b⟩, hab, d, rfl, rfl⟩
      exact ⟨(a, b), hab, diag d, ⟨d, mem_univ _, rfl⟩, rfl⟩
  obtain ⟨C, hC⟩ := semilinear_bound (hF.image proj) (fun n => 2 ^ (n + 1)) (by
    rintro _ ⟨⟨x, z⟩, ⟨hd, hx⟩, rfl⟩
    change x = start at hx
    subst x
    have hb := phase_bound ((memD _ _).mp hd)
    change z 2 ≤ 2 ^ (z 4 + 1)
    rw [pow_succ] at *
    omega)
  have hl (n : ℕ) : 2 ^ n ≤ C * (n + 1) := by
    apply hC (n, 2 ^ n)
    exact ⟨(start, mark 1 0 (2 ^ n) 0 n), ⟨(memD ..).mpr (attain n), rfl⟩, rfl⟩
  have h₁ := hl (2 * (C + 1))
  have h₂ := Nat.two_mul_sq_add_one_le_two_pow_two_mul (C + 1)
  nlinarith only [h₁, h₂]

end ReactionNetworkAlgebra.Network
