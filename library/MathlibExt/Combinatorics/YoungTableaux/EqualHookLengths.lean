/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.YoungTableaux.HookLength
import MathlibExt.Combinatorics.YoungTableaux.BetaSet
import Mathlib.Algebra.Order.Group.Multiset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Nat.Choose.Cast
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Young diagrams with the same hook lengths

For every `k` and all sufficiently large `n` there are `k` different Young diagrams with `n` cells
whose hook lengths agree, counted with multiplicity. By the hook length formula these diagrams have
the same number of standard Young tableaux.
-/

open Finset
open MathlibExt.Combinatorics.YoungTableaux.HookLength

namespace YoungDiagram

section Core

variable {ι : Type*} [Fintype ι]

/-- The family `p` has exactly one member in each residue class modulo `N`. -/
private structure IsResidueSystem (N : ℕ) (p : ι → ℕ) : Prop where
  card_eq : Fintype.card ι = N
  eq_of_modEq : ∀ i j, p i ≡ p j [MOD N] → i = j

private theorem IsResidueSystem.exists_modEq {N : ℕ} {p : ι → ℕ} (hp : IsResidueSystem N p)
    (hN : 0 < N) (x : ℕ) : ∃ i, x ≡ p i [MOD N] := by
  have hinj : Function.Injective fun i ↦ (⟨p i % N, Nat.mod_lt _ hN⟩ : Fin N) :=
    fun i j h ↦ hp.eq_of_modEq i j (Fin.mk.inj h)
  obtain ⟨i, hi⟩ := ((Fintype.bijective_iff_injective_and_card _).mpr
    ⟨hinj, by rw [hp.card_eq, Fintype.card_fin]⟩).2 ⟨x % N, Nat.mod_lt _ hN⟩
  exact ⟨i, (Fin.mk.inj hi).symm⟩

open scoped Classical in
/-- The numbers smaller than the member of `p` in their residue class modulo `N`. -/
private noncomputable def coreBeads (N : ℕ) (p : ι → ℕ) : Finset ℕ :=
  {x ∈ range (univ.sup p) | ∃ i, x ≡ p i [MOD N] ∧ x < p i}

private theorem mem_coreBeads {N : ℕ} {p : ι → ℕ} {x : ℕ} :
    x ∈ coreBeads N p ↔ ∃ i, x ≡ p i [MOD N] ∧ x < p i := by
  classical
  simp only [coreBeads, mem_filter, mem_range]
  exact ⟨fun h ↦ h.2, fun ⟨i, h, hx⟩ ↦
    ⟨hx.trans_le (Finset.le_sup (f := p) (mem_univ i)), i, h, hx⟩⟩

private theorem notMem_coreBeads {N : ℕ} (hN : 0 < N) {p : ι → ℕ} (hp : IsResidueSystem N p)
    {y : ℕ} : y ∉ coreBeads N p ↔ ∃ i, y ≡ p i [MOD N] ∧ p i ≤ y := by
  rw [mem_coreBeads]
  constructor
  · intro h
    obtain ⟨i, hi⟩ := hp.exists_modEq hN y
    exact ⟨i, hi, not_lt.mp fun hlt ↦ h ⟨i, hi, hlt⟩⟩
  · rintro ⟨i, hi, hle⟩ ⟨j, hj, hlt⟩
    obtain rfl := hp.eq_of_modEq i j (hi.symm.trans hj)
    exact hlt.not_ge hle

/-- The pairs `(v, w)` with `N * (v + 1 + w) < δ`. -/
private def stepPairs (N : ℕ) (δ : ℤ) : Finset (ℕ × ℕ) :=
  {v ∈ range δ.toNat ×ˢ range δ.toNat | (N * (v.1 + 1 + v.2) : ℤ) < δ}

private theorem mem_stepPairs {N : ℕ} (hN : 0 < N) {δ : ℤ} {v : ℕ × ℕ} :
    v ∈ stepPairs N δ ↔ (N * (v.1 + 1 + v.2) : ℤ) < δ := by
  simp only [stepPairs, mem_filter, mem_product, mem_range, and_iff_right_iff_imp]
  intro h
  have h₁ : (v.1 + 1 + v.2 : ℤ) ≤ N * (v.1 + 1 + v.2) := by
    have : (1 : ℤ) ≤ N := by exact_mod_cast hN
    nlinarith
  constructor <;> omega

/-- The differences between the beads below `a` and the gaps from `b` on, in the residue classes
of `a` and `b` modulo `N`, in terms of `δ = a - b`. -/
private def runnerHooks (N : ℕ) (δ : ℤ) : Multiset ℕ :=
  ∑ v ∈ stepPairs N δ, {(δ - N * (v.1 + 1 + v.2)).toNat}

private theorem sum_beadGapPairs_coreBeads {N : ℕ} (hN : 0 < N) {p : ι → ℕ}
    (hp : IsResidueSystem N p) :
    ∑ c ∈ beadGapPairs (coreBeads N p), ({c.1 - c.2} : Multiset ℕ) =
      ∑ i : ι × ι, runnerHooks N ((p i.1 : ℤ) - p i.2) := by
  unfold runnerHooks
  rw [Finset.sum_sigma']
  symm
  have key : ∀ x ∈ (univ : Finset (ι × ι)).sigma fun i ↦ stepPairs N ((p i.1 : ℤ) - p i.2),
      N * (x.2.1 + 1) + (p x.1.2 + N * x.2.2) < p x.1.1 := by
    rintro ⟨⟨i, j⟩, v⟩ h
    have h := (mem_stepPairs hN).mp (mem_sigma.mp h).2
    dsimp only at h ⊢
    zify
    linarith
  refine Finset.sum_bij (fun x _ ↦ (p x.1.1 - N * (x.2.1 + 1), p x.1.2 + N * x.2.2))
    (fun x hx ↦ ?_) (fun x hx y hy hxy ↦ ?_) ?_ fun x hx ↦ ?_
  · have h := key x hx
    have h' : 0 < N * (x.2.1 + 1) := Nat.mul_pos hN (Nat.succ_pos _)
    exact mem_beadGapPairs.mpr ⟨mem_coreBeads.mpr
      ⟨x.1.1, (Nat.modEq_iff_dvd' (by omega)).mpr ⟨x.2.1 + 1, by omega⟩, by omega⟩, by omega,
      (notMem_coreBeads hN hp).mpr ⟨x.1.2, by simp [Nat.ModEq], by omega⟩⟩
  · have h := key x hx
    have h' := key y hy
    obtain ⟨h₁, h₂⟩ := Prod.mk.inj hxy
    have e₂ : x.1.2 = y.1.2 := by
      apply hp.eq_of_modEq
      have : p x.1.2 + N * x.2.2 ≡ p y.1.2 + N * y.2.2 [MOD N] := by rw [h₂]
      simpa [Nat.ModEq] using this
    have e₁ : x.1.1 = y.1.1 := by
      apply hp.eq_of_modEq
      have a₁ : p x.1.1 = (p x.1.1 - N * (x.2.1 + 1)) + N * (x.2.1 + 1) := by omega
      have a₂ : p y.1.1 = (p x.1.1 - N * (x.2.1 + 1)) + N * (y.2.1 + 1) := by omega
      rw [a₁, a₂]
      simp [Nat.ModEq]
    obtain ⟨⟨i, j⟩, v, w⟩ := x
    obtain ⟨⟨i', j'⟩, v', w'⟩ := y
    dsimp only at *
    subst e₁ e₂
    have c₂ : w = w' := Nat.eq_of_mul_eq_mul_left hN (by omega)
    have c₁ : v + 1 = v' + 1 := Nat.eq_of_mul_eq_mul_left hN (by omega)
    obtain rfl : v = v' := by omega
    subst c₂
    rfl
  · rintro ⟨x, y⟩ hxy
    obtain ⟨hx, hlt, hy⟩ := mem_beadGapPairs.mp hxy
    obtain ⟨i, hi, hxi⟩ := mem_coreBeads.mp hx
    obtain ⟨j, hj, hyj⟩ := (notMem_coreBeads hN hp).mp hy
    obtain ⟨u, hu⟩ := (Nat.modEq_iff_dvd' hxi.le).mp hi
    obtain ⟨w, hw⟩ := (Nat.modEq_iff_dvd' hyj).mp hj.symm
    have hu0 : u ≠ 0 := by
      rintro rfl
      omega
    obtain ⟨v, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hu0
    rw [Nat.succ_eq_add_one] at hu
    refine ⟨⟨(i, j), (v, w)⟩, mem_sigma.mpr ⟨mem_univ _, (mem_stepPairs hN).mpr ?_⟩, ?_⟩
    · dsimp only
      have h₁ : p i = x + N * (v + 1) := by omega
      have h₂ : y = p j + N * w := by omega
      zify at h₁ h₂ hlt
      linarith
    · ext <;> dsimp only <;> omega
  · have h := key x hx
    congr 1
    have e : (N * (x.2.1 + 1 + x.2.2) : ℤ) =
        ((N * (x.2.1 + 1) : ℕ) : ℤ) + ((N * x.2.2 : ℕ) : ℤ) := by
      push_cast
      ring
    rw [e]
    omega

/-- The hook lengths of a core depend only on the differences between the members of its residue
system. -/
private theorem map_hookLength_coreBeads {N : ℕ} (hN : 0 < N) {p : ι → ℕ}
    (hp : IsResidueSystem N p) :
    (ofBetaSet (coreBeads N p)).cells.val.map (hookLength (ofBetaSet (coreBeads N p))) =
      ∑ i : ι × ι, runnerHooks N ((p i.1 : ℤ) - p i.2) := by
  rw [map_hookLength_ofBetaSet, ← sum_beadGapPairs_coreBeads hN hp,
    ← Multiset.sum_map_singleton ((beadGapPairs (coreBeads N p)).val.map _), Multiset.map_map]
  rfl

private theorem sum_coreBeads {N : ℕ} (hN : 0 < N) {p : ι → ℕ} (hp : IsResidueSystem N p)
    (f : ℕ → ℕ) :
    ∑ x ∈ coreBeads N p, f x = ∑ i, ∑ v ∈ range (p i / N), f (p i % N + N * v) := by
  rw [Finset.sum_sigma']
  symm
  refine Finset.sum_bij (fun x _ ↦ p x.1 % N + N * x.2) ?_ ?_ (fun x hx ↦ ?_) fun _ _ ↦ rfl
  · rintro ⟨i, v⟩ h
    have hv : v < p i / N := mem_range.mp (mem_sigma.mp h).2
    refine mem_coreBeads.mpr ⟨i, by simp [Nat.ModEq], ?_⟩
    have h₁ := Nat.mod_add_div (p i) N
    have h₂ := Nat.mul_lt_mul_of_pos_left hv hN
    dsimp only
    omega
  · rintro ⟨i, v⟩ hx ⟨j, w⟩ hy hxy
    dsimp only at hxy
    obtain rfl : i = j := by
      apply hp.eq_of_modEq
      have : p i % N + N * v ≡ p j % N + N * w [MOD N] := by rw [hxy]
      simpa [Nat.ModEq] using this
    rw [Nat.eq_of_mul_eq_mul_left hN (Nat.add_left_cancel hxy)]
  · obtain ⟨i, hi, hlt⟩ := mem_coreBeads.mp hx
    rw [Nat.ModEq] at hi
    refine ⟨⟨i, x / N⟩, mem_sigma.mpr ⟨mem_univ _, mem_range.mpr ?_⟩, ?_⟩
    · have h₁ := Nat.mod_add_div (p i) N
      have h₂ := Nat.mod_add_div x N
      by_contra hle
      have h₃ : N * (p i / N) ≤ N * (x / N) := Nat.mul_le_mul_left N (not_lt.mp hle)
      omega
    · dsimp only
      rw [← hi]
      exact Nat.mod_add_div x N

private theorem card_coreBeads {N : ℕ} (hN : 0 < N) {p : ι → ℕ} (hp : IsResidueSystem N p) :
    #(coreBeads N p) = ∑ i, p i / N := by
  simpa using sum_coreBeads hN hp fun _ ↦ 1

private theorem card_coreBeads_add {N : ℕ} (hN : 0 < N) {p : ι → ℕ} (hp : IsResidueSystem N p) :
    N * #(coreBeads N p) + ∑ r ∈ range N, r = ∑ i, p i := by
  have h : ∑ i, p i % N = ∑ r ∈ range N, r := by
    refine Finset.sum_bij (fun i _ ↦ p i % N) (fun i _ ↦ mem_range.mpr (Nat.mod_lt _ hN))
      (fun i _ j _ hij ↦ hp.eq_of_modEq i j hij) (fun r hr ↦ ?_) fun _ _ ↦ rfl
    obtain ⟨i, hi⟩ := hp.exists_modEq hN r
    exact ⟨i, mem_univ i, by rw [← hi, Nat.mod_eq_of_lt (mem_range.mp hr)]⟩
  rw [card_coreBeads hN hp, ← h, mul_sum, ← sum_add_distrib]
  exact sum_congr rfl fun i _ ↦ Nat.div_add_mod (p i) N

end Core

/-! ### Refining a residue system -/

section Inflate

variable {κ : Type*} {M Q : ℕ}

/-- The numbers `M * (A a + s r) + r`, for `r < M`. -/
private def inflate (A : κ → ℕ) (s : Fin M → ℕ) (i : κ × Fin M) : ℕ :=
  M * (A i.1 + s i.2) + i.2

private theorem inflate_div (hM : 0 < M) (A : κ → ℕ) (s : Fin M → ℕ) (i : κ × Fin M) :
    inflate A s i / (M * Q) = (A i.1 + s i.2) / Q := by
  rw [← Nat.div_div_eq_div_mul, inflate, Nat.mul_add_div hM, Nat.div_eq_of_lt i.2.isLt, add_zero]

private theorem inflate_mod (hM : 0 < M) (A : κ → ℕ) (s : Fin M → ℕ) (i : κ × Fin M) :
    inflate A s i % (M * Q) = M * ((A i.1 + s i.2) % Q) + i.2 := by
  rw [Nat.mod_mul, inflate, Nat.mul_add_mod, Nat.mod_eq_of_lt i.2.isLt, Nat.mul_add_div hM,
    Nat.div_eq_of_lt i.2.isLt, add_zero, add_comm]

variable [Fintype κ]

private theorem isResidueSystem_inflate {A : κ → ℕ} (hA : IsResidueSystem Q A) (s : Fin M → ℕ)
    (hM : 0 < M) : IsResidueSystem (M * Q) (inflate A s) := by
  refine ⟨by rw [Fintype.card_prod, hA.card_eq, Fintype.card_fin, mul_comm], ?_⟩
  rintro ⟨a, r⟩ ⟨b, t⟩ h
  unfold inflate at h
  dsimp only at h
  obtain rfl : r = t := by
    have := h.of_mul_right Q
    simp only [Nat.ModEq, Nat.mul_add_mod, Nat.mod_eq_of_lt r.isLt, Nat.mod_eq_of_lt t.isLt]
      at this
    exact Fin.ext this
  have h' := Nat.ModEq.mul_left_cancel' hM.ne' (Nat.ModEq.add_right_cancel' _ h)
  rw [hA.eq_of_modEq a b (Nat.ModEq.add_right_cancel' _ h')]

/-- The sum of the numbers smaller than `t` that are congruent to `t` modulo `Q`. -/
private def runnerSum (Q t : ℕ) : ℕ := ∑ v ∈ range (t / Q), (t % Q + Q * v)

private theorem runnerSum_succ (Q t : ℕ) :
    runnerSum Q (t + 1) = runnerSum Q t + t / Q := by
  unfold runnerSum
  have h₀ := Nat.mod_add_div t Q
  have h₀' := Nat.mod_add_div (t + 1) Q
  by_cases h : Q ∣ t + 1
  · have h₁ : (t + 1) % Q = 0 := Nat.mod_eq_zero_of_dvd h
    have h₂ : (t + 1) / Q = t / Q + 1 := by rw [Nat.succ_div, ite_eq_left h]
    have h₃ : t % Q + 1 = Q := by
      rw [h₁, h₂, mul_add, mul_one] at h₀'
      omega
    rw [h₁, h₂, sum_range_succ']
    simp only [zero_add, mul_zero, add_zero]
    calc ∑ v ∈ range (t / Q), Q * (v + 1) = ∑ v ∈ range (t / Q), (t % Q + Q * v + 1) :=
          sum_congr rfl fun v _ ↦ by rw [mul_add]; omega
      _ = _ := by rw [sum_add_distrib]; simp
  · have h₁ : (t + 1) / Q = t / Q := by rw [Nat.succ_div, ite_eq_right h, add_zero]
    have h₂ : (t + 1) % Q = t % Q + 1 := by
      rw [h₁] at h₀'
      omega
    rw [h₁, h₂]
    simp only [sum_add_distrib, sum_const, card_range, smul_eq_mul, mul_one]
    omega

private theorem sum_succ_div (hQ : 0 < Q) {A : κ → ℕ} (hA : IsResidueSystem Q A) :
    ∑ a, (A a + 1) / Q = ∑ a, A a / Q + 1 := by
  classical
  obtain ⟨b, hb⟩ := hA.exists_modEq hQ (Q - 1)
  have hQ0 : Q ≡ 0 [MOD Q] := Nat.modEq_zero_iff_dvd.mpr dvd_rfl
  have key : ∀ a, (A a + 1) / Q = A a / Q + if a = b then 1 else 0 := by
    intro a
    rw [Nat.succ_div]
    refine congrArg _ (if_congr ⟨fun h ↦ ?_, ?_⟩ rfl rfl)
    · refine hA.eq_of_modEq a b (Nat.ModEq.trans (Nat.ModEq.add_right_cancel' 1 ?_) hb)
      rw [Nat.sub_add_cancel hQ]
      exact (Nat.modEq_zero_iff_dvd.mpr h).trans hQ0.symm
    · rintro rfl
      have h := hb.add_right 1
      rw [Nat.sub_add_cancel hQ] at h
      exact Nat.modEq_zero_iff_dvd.mp (h.symm.trans hQ0)
  simp only [key, sum_add_distrib, sum_ite_eq', mem_univ, ite_true]

private theorem card_coreBeads_inflate (hM : 0 < M) (hQ : 0 < Q) {A : κ → ℕ}
    (hA : IsResidueSystem Q A) {s : Fin M → ℕ} (hs : ∀ r, s r = 0 ∨ s r = 1) :
    #(coreBeads (M * Q) (inflate A s)) = M * #(coreBeads Q A) + ∑ r, s r := by
  rw [card_coreBeads (Nat.mul_pos hM hQ) (isResidueSystem_inflate hA s hM), card_coreBeads hQ hA]
  simp only [inflate_div hM]
  rw [Fintype.sum_prod_type_right]
  have key : ∀ r, ∑ a, (A a + s r) / Q = ∑ a, A a / Q + s r := by
    intro r
    rcases hs r with h | h
    · simp [h]
    · rw [h, sum_succ_div hQ hA]
  simp only [key, sum_add_distrib, sum_const, card_univ, Fintype.card_fin, smul_eq_mul]

private theorem sum_coreBeads_inflate (hM : 0 < M) (hQ : 0 < Q) {A : κ → ℕ}
    (hA : IsResidueSystem Q A) {s : Fin M → ℕ} (hs : ∀ r, s r = 0 ∨ s r = 1) :
    ∑ x ∈ coreBeads (M * Q) (inflate A s), x =
      M * M * (∑ x ∈ coreBeads Q A, x) + M * #(coreBeads Q A) * ∑ r, s r +
        #(coreBeads Q A) * ∑ r ∈ range M, r + ∑ r, s r * r := by
  rw [sum_coreBeads (Nat.mul_pos hM hQ) (isResidueSystem_inflate hA s hM), sum_coreBeads hQ hA,
    card_coreBeads hQ hA]
  have h₀ : ∑ i, ∑ v ∈ range (A i / Q), (A i % Q + Q * v) = ∑ a, runnerSum Q (A a) := rfl
  rw [h₀]
  simp only [inflate_div hM, inflate_mod hM]
  rw [Fintype.sum_prod_type_right]
  have h₁ : ∀ (a : κ) (r : Fin M), ∑ v ∈ range ((A a + s r) / Q),
      (M * ((A a + s r) % Q) + r + M * Q * v) =
        M * runnerSum Q (A a + s r) + r * ((A a + s r) / Q) := by
    intro a r
    simp only [runnerSum, mul_sum]
    rw [show ∑ v ∈ range ((A a + s r) / Q), (M * ((A a + s r) % Q) + r + M * Q * v) =
      ∑ v ∈ range ((A a + s r) / Q), (M * ((A a + s r) % Q + Q * v) + r) from
        sum_congr rfl fun v _ ↦ by ring]
    rw [sum_add_distrib, sum_const, card_range, smul_eq_mul, mul_comm (r : ℕ)]
  have h₂ : ∀ r : Fin M, ∑ a, runnerSum Q (A a + s r) =
      ∑ a, runnerSum Q (A a) + s r * ∑ a, A a / Q := by
    intro r
    rcases hs r with h | h
    · simp [h]
    · simp only [h, runnerSum_succ, sum_add_distrib, one_mul]
  have h₃ : ∀ r : Fin M, ∑ a, (A a + s r) / Q = ∑ a, A a / Q + s r := by
    intro r
    rcases hs r with h | h
    · simp [h]
    · rw [h, sum_succ_div hQ hA]
  have h₄ : ∑ r : Fin M, (r : ℕ) = ∑ r ∈ range M, r := Fin.sum_univ_eq_sum_range (fun r ↦ r) M
  have h₅ : ∑ r : Fin M, (r : ℕ) * s r = ∑ r, s r * r := sum_congr rfl fun r _ ↦ mul_comm _ _
  simp only [h₁, sum_add_distrib, ← mul_sum, h₂, h₃]
  rw [← h₄]
  simp only [mul_add, sum_add_distrib, ← sum_mul, sum_const, card_univ, Fintype.card_fin,
    smul_eq_mul]
  rw [h₅]
  ring

private theorem card_ofBetaSet_inflate (hM : 0 < M) (hQ : 0 < Q) {A : κ → ℕ}
    (hA : IsResidueSystem Q A) {s : Fin M → ℕ} (hs : ∀ r, s r = 0 ∨ s r = 1) :
    (ofBetaSet (coreBeads (M * Q) (inflate A s))).card + (∑ r, s r).choose 2 =
      M ^ 2 * (ofBetaSet (coreBeads Q A)).card + ∑ r, s r * r := by
  have h₁ := card_ofBetaSet_add_choose (coreBeads (M * Q) (inflate A s))
  rw [card_coreBeads_inflate hM hQ hA hs, sum_coreBeads_inflate hM hQ hA hs,
    ← card_ofBetaSet_add_choose (coreBeads Q A)] at h₁
  have h₂ : (∑ r ∈ range M, (r : ℚ)) * 2 = M * (M - 1) := by
    have : ((∑ r ∈ range M, r : ℕ) : ℚ) * 2 = (M : ℚ) * ((M - 1 : ℕ) : ℚ) := by
      exact_mod_cast Finset.sum_range_id_mul_two M
    rwa [Nat.cast_sub (by omega), Nat.cast_one, Nat.cast_sum] at this
  have h₃ := congrArg (Nat.cast : ℕ → ℚ) h₁
  push_cast [Nat.cast_choose_two] at h₃
  rw [← Nat.cast_inj (R := ℚ)]
  push_cast [Nat.cast_choose_two]
  linear_combination h₃ + (#(coreBeads Q A) : ℚ) / 2 * h₂

end Inflate

/-! ### Reflecting ternary digits -/

section Digits

variable {k M : ℕ}

/-- The digits `0, 1, 5`, which represent the residue classes modulo `3`, or their reflections
`5, 4, 0`. -/
private def digit (e : Bool) (x : Fin 3) : ℕ := if e then ![5, 4, 0] x else ![0, 1, 5] x

/-- The numbers written in base `3` with the digits `digit`, reflected at the positions chosen by
`e`. -/
private def digitSum (e : Fin k → Bool) (a : Fin k → Fin 3) : ℕ :=
  ∑ i : Fin k, 3 ^ (i : ℕ) * digit (e i) (a i)

private theorem digitSum_succ (e : Fin (k + 1) → Bool) (a : Fin (k + 1) → Fin 3) :
    digitSum e a = 3 * digitSum (fun i ↦ e i.succ) (fun i ↦ a i.succ) + digit (e 0) (a 0) := by
  unfold digitSum
  rw [Fin.sum_univ_succ, mul_sum, add_comm]
  congr 1
  · refine sum_congr rfl fun i _ ↦ ?_
    rw [Fin.val_succ, pow_succ]
    ring
  · simp

private theorem isResidueSystem_digitSum (e : Fin k → Bool) :
    IsResidueSystem (3 ^ k) (digitSum e) := by
  refine ⟨by simp, ?_⟩
  induction k with
  | zero => exact fun a b _ ↦ Subsingleton.elim a b
  | succ k ih =>
    intro a b h
    rw [digitSum_succ, digitSum_succ, pow_succ'] at h
    have h₀ : a 0 = b 0 := by
      have h' : digit (e 0) (a 0) ≡ digit (e 0) (b 0) [MOD 3] := by
        simpa [Nat.ModEq, Nat.mul_add_mod] using h.of_mul_right (3 ^ k)
      revert h'
      generalize a 0 = x, b 0 = y, e 0 = c
      revert x y c
      decide
    rw [h₀] at h
    have h₁ := ih _ _ _
      (Nat.ModEq.mul_left_cancel' three_ne_zero (Nat.ModEq.add_right_cancel' _ h))
    exact funext fun i ↦ Fin.cases h₀ (fun j ↦ congrFun h₁ j) i

private theorem digitSum_sub (e : Fin k → Bool) (a b : Fin k → Fin 3) :
    (digitSum e a : ℤ) - digitSum e b =
      digitSum (fun _ ↦ false) (fun i ↦ if e i then b i else a i) -
        digitSum (fun _ ↦ false) (fun i ↦ if e i then a i else b i) := by
  have h : ∀ (c : Bool) (x y : Fin 3), (digit c x : ℤ) - digit c y =
      digit false (if c then y else x) - digit false (if c then x else y) := by decide
  unfold digitSum
  push_cast
  rw [← sum_sub_distrib, ← sum_sub_distrib]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [← mul_sub, ← mul_sub, h]

/-- The core with modulus `M * 3 ^ k` given by the digits reflected as chosen by `e`. -/
private noncomputable def reflected (s : Fin M → ℕ) (e : Fin k → Bool) : YoungDiagram :=
  ofBetaSet (coreBeads (M * 3 ^ k) (inflate (digitSum e) s))

/-- Reflecting digits does not change the hook lengths. -/
private theorem map_hookLength_reflected (hM : 0 < M) (s : Fin M → ℕ) (e : Fin k → Bool) :
    (reflected s e).cells.val.map (hookLength (reflected s e)) =
      (reflected s fun _ : Fin k ↦ false).cells.val.map
        (hookLength (reflected s fun _ : Fin k ↦ false)) := by
  have hN : 0 < M * 3 ^ k := Nat.mul_pos hM (pow_pos three_pos k)
  have hp := fun e : Fin k → Bool ↦ isResidueSystem_inflate (isResidueSystem_digitSum e) s hM
  unfold reflected
  rw [map_hookLength_coreBeads hN (hp e), map_hookLength_coreBeads hN (hp _)]
  let Φ : ((Fin k → Fin 3) × Fin M) × ((Fin k → Fin 3) × Fin M) →
      ((Fin k → Fin 3) × Fin M) × ((Fin k → Fin 3) × Fin M) := fun i ↦
    ((fun j ↦ if e j then i.2.1 j else i.1.1 j, i.1.2),
      (fun j ↦ if e j then i.1.1 j else i.2.1 j, i.2.2))
  have hΦ : Function.Involutive Φ := by
    rintro ⟨⟨a, r⟩, ⟨b, t⟩⟩
    simp only [Φ, Prod.mk.injEq, and_true]
    constructor <;> funext j <;> cases e j <;> simp
  refine Fintype.sum_equiv (Function.Involutive.toPerm Φ hΦ) _ _ fun i ↦ ?_
  rw [Function.Involutive.coe_toPerm]
  congr 1
  simp only [inflate, Φ]
  push_cast
  linear_combination (M : ℤ) * digitSum_sub e i.1.1 i.2.1

private theorem card_reflected (hM : 0 < M) (s : Fin M → ℕ) (e : Fin k → Bool) :
    (reflected s e).card = (reflected s fun _ : Fin k ↦ false).card := by
  simpa using congrArg Multiset.card (map_hookLength_reflected hM s e)

private theorem sum_digitSum (t : Fin k) :
    ∑ a, digitSum (fun i ↦ decide (i = t)) a =
      ∑ a, digitSum (fun _ : Fin k ↦ false) a + 3 ^ (t : ℕ) * 3 ^ k := by
  have h₁ : ∀ a : Fin k → Fin 3, (digitSum (fun i ↦ decide (i = t)) a : ℤ) =
      digitSum (fun _ : Fin k ↦ false) a + 3 ^ (t : ℕ) * (![5, 3, -5] (a t) : ℤ) := by
    intro a
    unfold digitSum
    push_cast
    rw [← sub_eq_iff_eq_add', ← sum_sub_distrib, Finset.sum_eq_single t]
    · rw [← mul_sub]
      congr 1
      simp only [decide_true]
      generalize a t = x
      revert x
      decide
    · intro i _ hi
      simp [hi]
    · exact fun h ↦ absurd (mem_univ t) h
  have h₂ : ∑ a : Fin k → Fin 3, (![5, 3, -5] (a t) : ℤ) = 3 ^ k := by
    have h := Fintype.sum_piFinset_apply (![5, 3, -5] : Fin 3 → ℤ) univ t
    rw [Fintype.piFinset_univ] at h
    rw [h, card_univ, Fintype.card_fin, Fintype.card_fin,
      show ∑ x : Fin 3, (![5, 3, -5] : Fin 3 → ℤ) x = 3 by decide, nsmul_eq_mul]
    push_cast
    rw [← pow_succ, Nat.sub_add_cancel t.pos]
  zify
  simp only [h₁, sum_add_distrib, ← mul_sum, h₂]

private theorem zero_notMem_coreBeads (hM : 0 < M) {s : Fin M → ℕ} (h0 : s ⟨0, hM⟩ = 0)
    (e : Fin k → Bool) : 0 ∉ coreBeads (M * 3 ^ k) (inflate (digitSum e) s) := by
  rw [notMem_coreBeads (Nat.mul_pos hM (pow_pos three_pos k))
    (isResidueSystem_inflate (isResidueSystem_digitSum e) s hM)]
  refine ⟨(fun i ↦ if e i then 2 else 0, ⟨0, hM⟩), ?_⟩
  have h : inflate (digitSum e) s (fun i ↦ if e i then 2 else 0, ⟨0, hM⟩) = 0 := by
    simp only [inflate, h0, digitSum, add_zero, mul_eq_zero, sum_eq_zero_iff, mem_univ,
      true_imp_iff]
    refine Or.inr fun i ↦ Or.inr ?_
    cases e i <;> rfl
  rw [h]
  exact ⟨rfl, le_rfl⟩

/-- The numbers of rows tell apart the diagrams obtained by reflecting a single digit. -/
private theorem reflected_injective (hM : 0 < M) {s : Fin M → ℕ} (hs : ∀ r, s r = 0 ∨ s r = 1)
    (h0 : s ⟨0, hM⟩ = 0) :
    Function.Injective fun t : Fin k ↦ reflected s fun i ↦ decide (i = t) := by
  intro t u h
  have hQ : 0 < 3 ^ k := pow_pos three_pos k
  have hA := fun e : Fin k → Bool ↦ isResidueSystem_digitSum e
  have h₁ := congrArg (fun μ : YoungDiagram ↦ μ.colLen 0) h
  dsimp only [reflected] at h₁
  rw [colLen_zero_ofBetaSet (zero_notMem_coreBeads hM h0 _),
    colLen_zero_ofBetaSet (zero_notMem_coreBeads hM h0 _),
    card_coreBeads_inflate hM hQ (hA _) hs, card_coreBeads_inflate hM hQ (hA _) hs] at h₁
  have h₂ := Nat.eq_of_mul_eq_mul_left hM (Nat.add_right_cancel h₁)
  have h₃ : ∑ a, digitSum (fun i ↦ decide (i = t)) a =
      ∑ a, digitSum (fun i ↦ decide (i = u)) a := by
    rw [← card_coreBeads_add hQ (hA _), ← card_coreBeads_add hQ (hA _), h₂]
  rw [sum_digitSum, sum_digitSum] at h₃
  exact Fin.ext (Nat.pow_right_injective (by decide : 2 ≤ 3)
    (Nat.eq_of_mul_eq_mul_right hQ (Nat.add_left_cancel h₃)))

end Digits

/-! ### Every large size occurs -/

/-- A large `n` is `c * M ^ 2` plus the number of cells in `2 * c + 2` rows of lengths `q` and
`q + 1`, with `M` greater than `q + (2 * c + 2)`. -/
private theorem exists_scale (c : ℕ) : ∃ n₀ : ℕ, ∀ n ≥ n₀, ∃ M q r : ℕ,
    0 < q ∧ r < 2 * c + 2 ∧ q + (2 * c + 2) < M ∧ M ^ 2 * c + ((2 * c + 2) * q + r) = n := by
  set l := 2 * c + 2 with hl
  set M₀ := l * l + c + 1 with hM₀
  refine ⟨c * M₀ ^ 2 + M₀, fun n hn ↦ ?_⟩
  obtain ⟨M, hM, hlo, hhi⟩ :
      ∃ M, M₀ ≤ M ∧ c * M ^ 2 + M ≤ n ∧ n < c * (M + 1) ^ 2 + (M + 1) := by
    have hex : ∃ M, n < c * (M + 1) ^ 2 + (M + 1) :=
      ⟨n, by nlinarith [Nat.zero_le (c * (n + 1) ^ 2)]⟩
    classical
    refine ⟨Nat.find hex, ?_, ?_, Nat.find_spec hex⟩
    · rw [Nat.le_find_iff]
      intro m hm
      rw [not_lt]
      refine le_trans ?_ hn
      have := Nat.mul_le_mul_left c (Nat.pow_le_pow_left (show m + 1 ≤ M₀ from hm) 2)
      omega
    · rcases Nat.eq_zero_or_pos (Nat.find hex) with h | h
      · rw [h]
        simp
      · have h' := Nat.find_min hex (Nat.sub_lt h one_pos)
        rwa [not_lt, Nat.sub_add_cancel (show 1 ≤ Nat.find hex from h)] at h'
  set D := n - c * M ^ 2 with hD
  have hD₁ : M ≤ D := by omega
  have hD₂ : D ≤ (2 * c + 1) * M + c := by
    have : c * (M + 1) ^ 2 + (M + 1) = c * M ^ 2 + ((2 * c + 1) * M + c + 1) := by ring
    omega
  have hqr : l * (D / l) + D % l = D := Nat.div_add_mod D l
  refine ⟨M, D / l, D % l, Nat.div_pos (by nlinarith) (by omega), Nat.mod_lt _ (by omega), ?_, ?_⟩
  · by_contra hle
    have h₁ := Nat.mul_le_mul_left l (not_lt.mp hle)
    have h₂ : l * M = (2 * c + 1) * M + M := by
      rw [hl]
      ring
    rw [mul_add] at h₁
    omega
  · rw [hqr, mul_comm]
    omega

/-- **Many Young diagrams with the same hook lengths.** For every natural number `k` there is a
natural number `n₀` such that for every `n ≥ n₀` there are `k` pairwise different Young diagrams,
each with `n` cells, that all have the same multiset of hook lengths. -/
public theorem exists_injective_map_hookLength_eq (k : ℕ) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, ∃ μ : Fin k → YoungDiagram, Function.Injective μ ∧
      (∀ i, (μ i).card = n) ∧ ∀ i j,
        (μ i).cells.val.map (hookLength (μ i)) = (μ j).cells.val.map (hookLength (μ j)) := by
  set c := (ofBetaSet (coreBeads (3 ^ k) (digitSum fun _ : Fin k ↦ false))).card with hc
  obtain ⟨n₀, h⟩ := exists_scale c
  refine ⟨n₀, fun n hn ↦ ?_⟩
  obtain ⟨M, q, r, hq, hr, hqM, hsum⟩ := h n hn
  set l := 2 * c + 2
  have hM : 0 < M := by omega
  -- the rows of the inner diagram have lengths `q` and `q + 1`
  let R : Finset ℕ := (Icc q (q + l)).erase (q + l - r)
  let s : Fin M → ℕ := fun x ↦ if (x : ℕ) ∈ R then 1 else 0
  have hs : ∀ x, s x = 0 ∨ s x = 1 := fun x ↦ by
    by_cases h : (x : ℕ) ∈ R <;> simp [s, h]
  have h0 : s ⟨0, hM⟩ = 0 := by simp [s, R, hq.ne']
  have hRM : R ⊆ range M := fun x hx ↦ by
    have := (mem_Icc.mp (mem_of_mem_erase hx)).2
    exact mem_range.mpr (by omega)
  have hmem : q + l - r ∈ Icc q (q + l) := mem_Icc.mpr ⟨by omega, by omega⟩
  have hs₁ : ∑ x, s x = l := by
    have h : ∑ x, s x = ∑ x ∈ range M, if x ∈ R then 1 else 0 :=
      Fin.sum_univ_eq_sum_range (fun x ↦ if x ∈ R then 1 else 0) M
    rw [h, sum_ite_mem, inter_eq_right.mpr hRM, sum_const, card_erase_of_mem hmem, Nat.card_Icc,
      smul_eq_mul, mul_one]
    omega
  have hs₂ : ∑ x, s x * x = l * q + l.choose 2 + r := by
    have h : ∑ x, s x * x = ∑ x ∈ range M, if x ∈ R then x else 0 := by
      rw [← Fin.sum_univ_eq_sum_range (fun x ↦ if x ∈ R then x else 0) M]
      exact sum_congr rfl fun x _ ↦ by simp only [s, ite_mul, one_mul, zero_mul]
    have h₁ : ∑ x ∈ Icc q (q + l), x = (l + 1) * q + (l + l.choose 2) := by
      rw [← Finset.Ico_succ_right_eq_Icc, Nat.succ_eq_succ, sum_Ico_eq_sum_range,
        show (q + l).succ - q = l + 1 by omega, sum_add_distrib, sum_const, card_range,
        smul_eq_mul, sum_range_id, ← Nat.choose_two_right, Nat.choose_succ_succ' l 1,
        Nat.choose_one_right]
    have h₂ := sum_erase_add (Icc q (q + l)) (fun x ↦ x) hmem
    rw [h, sum_ite_mem, inter_eq_right.mpr hRM]
    change ∑ x ∈ (Icc q (q + l)).erase (q + l - r), x = _
    rw [h₁, add_mul, one_mul] at h₂
    omega
  refine ⟨fun t ↦ reflected s fun i ↦ decide (i = t), reflected_injective hM hs h0, fun t ↦ ?_,
    fun t u ↦ ?_⟩
  · have h := card_ofBetaSet_inflate hM (pow_pos three_pos k)
      (isResidueSystem_digitSum fun _ : Fin k ↦ false) hs
    rw [hs₁, hs₂, ← hc] at h
    dsimp only
    rw [card_reflected hM s]
    change (ofBetaSet (coreBeads (M * 3 ^ k) (inflate (digitSum fun _ : Fin k ↦ false) s))).card = n
    omega
  · exact (map_hookLength_reflected hM s _).trans (map_hookLength_reflected hM s _).symm

end YoungDiagram
