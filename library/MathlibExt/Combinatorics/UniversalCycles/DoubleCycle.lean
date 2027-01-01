/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.UniversalCycles.Circle
public import MathlibExt.Combinatorics.UniversalCycles.Rooted

/-!
# The tight cycle on twice the uniformity many vertices
-/

namespace MathlibExt.Combinatorics.UniversalCycles

private def interval (k : ℕ) (i : Fin (2 * k)) : Finset (Fin (2 * k)) :=
  Finset.univ.image fun j : Fin k ↦ (⟨(i.val + j.val) % (2 * k),
    Nat.mod_lt _ (lt_of_le_of_lt (Nat.zero_le _) i.isLt)⟩ : Fin (2 * k))

/-- **Tight cycle of length twice the uniformity.** On $2k$ cyclically ordered vertices, the
edges are the sets of $k$ consecutive positions. For $k=0$ the family is empty.

Source: [S. Glock, F. Joos, D. Kühn and D. Osthus, *Euler tours in hypergraphs*
(arXiv:1808.07720v2, §1.2, Theorem 2, p. 2, target tour problem; here: tight
cycles)][glockJoosKuhnOsthus2020]. -/
@[expose] public def tightDoubleCycle (k : ℕ) : Finset (Finset (Fin (2 * k))) :=
  Finset.univ.image fun i : Fin (2 * k) ↦ Finset.univ.image fun j : Fin k ↦
    (⟨(i.val + j.val) % (2 * k),
      Nat.mod_lt _ (lt_of_le_of_lt (Nat.zero_le _) i.isLt)⟩ : Fin (2 * k))

private theorem counts (k : ℕ) (hk : 2 ≤ k) :
    (tightDoubleCycle k).card = 2 * k ∧ (∀ e ∈ tightDoubleCycle k, e.card = k) ∧
      ∀ v, ((tightDoubleCycle k).filter (v ∈ ·)).card = k := by
  let inst : NeZero (2 * k) := ⟨by omega⟩
  apply tight_cycle_counts (by omega : 0 < k) (by omega : k < 2 * k) (interval k)
  intro i
  apply Finset.image_congr
  intro j _
  exact Fin.ext (by rw [Fin.val_add, Fin.val_ofNat, Nat.add_mod_mod])

private theorem single_interval {k : ℕ} (hk : 2 ≤ k) (i : Fin (2 * k))
    (h₀ : (⟨0, by omega⟩ : Fin (2 * k)) ∈ interval k i)
    (h₁ : (⟨k - 1, by omega⟩ : Fin (2 * k)) ∈ interval k i) : i.val = 0 := by
  obtain ⟨a, _, ha⟩ := Finset.mem_image.mp h₀
  obtain ⟨b, _, hb⟩ := Finset.mem_image.mp h₁
  have hza : (i.val + a.val) % (2 * k) = 0 := congrArg Fin.val ha
  have hzb : (i.val + b.val) % (2 * k) = k - 1 := congrArg Fin.val hb
  have hi := i.isLt
  have hia := a.isLt
  have hib := b.isLt
  have hbound : i.val + b.val < 2 * k := by
    by_contra! h
    rw [Nat.mod_eq_sub_mod h, Nat.mod_eq_of_lt (by omega)] at hzb
    omega
  rw [Nat.mod_eq_of_lt hbound] at hzb
  rw [Nat.mod_eq_of_lt (by omega)] at hza
  omega

/-- **Only the first cyclic window contains both ends of its first block.** For $k\ge2$,
the first $k$ positions form an edge of the tight cycle on $2k$ positions. Every edge
containing both positions $0$ and $k-1$ equals this first block.

Source: [S. Glock, F. Joos, D. Kühn and D. Osthus, *Euler tours in hypergraphs*
(arXiv:1808.07720v2, §1.2, Theorem 2, p. 2, target tour problem; here: tight cycles; endpoint
characterization of a window)][glockJoosKuhnOsthus2020]. -/
public theorem first_block_endpoints {k : ℕ} (hk : 2 ≤ k) :
    let first := Finset.univ.image fun i : Fin k ↦
      (⟨i.val, by have h := i.isLt; omega⟩ : Fin (2 * k))
    first ∈ tightDoubleCycle k ∧ ∀ e ∈ tightDoubleCycle k,
      (⟨0, by omega⟩ : Fin (2 * k)) ∈ e → (⟨k - 1, by omega⟩ : Fin (2 * k)) ∈ e → e = first := by
  intro first
  let z : Fin (2 * k) := ⟨0, by omega⟩
  have eq : interval k z = first := Finset.image_congr fun j _ ↦ Fin.ext (by
    change (0 + j.val) % (2 * k) = j.val
    rw [Nat.zero_add, Nat.mod_eq_of_lt (by have h := j.isLt; omega)])
  refine ⟨eq ▸ Finset.mem_image_of_mem _ (Finset.mem_univ z), fun e he a b ↦ ?_⟩
  obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp he
  exact (congrArg (interval k) (show i = z from Fin.ext (single_interval hk i a b))).trans eq

/-- **Divisibility parameters of the tight double cycle.** For each $k\ge2$ the tight
$k$-cycle on $2k$ vertices has $2k$ edges, all of size $k$, and vertex degree $k$. For
every $s$ with $2\le s\le k$, some $s$-set lies in exactly one edge. In particular the
greatest common divisor of the degrees of the $s$-sets is $1$ for every such $s$.

Source: [S. Glock, F. Joos, D. Kühn and D. Osthus, *Euler tours in hypergraphs*
(arXiv:1808.07720v2, §1.2, Theorem 2, p. 2, target tour problem; here: tight-cycle
divisibility)][glockJoosKuhnOsthus2020]. -/
public theorem tight_double_cycle_parameters (k : ℕ) (hk : 2 ≤ k) :
    (tightDoubleCycle k).card = 2 * k ∧ (∀ e ∈ tightDoubleCycle k, e.card = k) ∧
    (∀ v, ((tightDoubleCycle k).filter (v ∈ ·)).card = k) ∧
    ∀ s, 2 ≤ s → s ≤ k → ∃ A : Finset (Fin (2 * k)), A.card = s ∧
      ((tightDoubleCycle k).filter (A ⊆ ·)).card = 1 := by
  obtain ⟨hF, hs, hv⟩ := counts k hk
  refine ⟨hF, hs, hv, fun s hs₂ hsk ↦ ?_⟩
  let z : Fin (2 * k) := ⟨0, by omega⟩
  let u : Fin (2 * k) := ⟨k - 1, by omega⟩
  let e := interval k z
  have he : e ∈ tightDoubleCycle k := Finset.mem_image_of_mem _ (Finset.mem_univ z)
  have hp (j : Fin k) : (⟨j.val, by have hj := j.isLt; omega⟩ : Fin (2 * k)) ∈ e :=
    Finset.mem_image.mpr ⟨j, Finset.mem_univ _, Fin.ext (by
      change (0 + j.val) % (2 * k) = j.val
      rw [Nat.zero_add, Nat.mod_eq_of_lt (by have hj := j.isLt; omega)])⟩
  let P : Finset (Fin (2 * k)) := {z, u}
  have hP : P ⊆ e := by
    intro v hvP
    rcases Finset.mem_insert.mp hvP with rfl | hvP
    · exact hp ⟨0, by omega⟩
    · exact (Finset.mem_singleton.mp hvP) ▸ hp ⟨k - 1, by omega⟩
  have hne : z ≠ u := by intro heq; have h := congrArg Fin.val heq; dsimp [z, u] at h; omega
  obtain ⟨A, hPA, hAe, hcard⟩ := Finset.exists_subsuperset_card_eq hP
    (by simpa [P, hne] using hs₂) (by simpa [hs _ he] using hsk)
  refine ⟨A, hcard, Finset.card_eq_one.mpr ⟨e, Finset.eq_singleton_iff_unique_mem.mpr ?_⟩⟩
  refine ⟨Finset.mem_filter.mpr ⟨he, hAe⟩, ?_⟩
  intro v hv
  obtain ⟨hvF, hAv⟩ := Finset.mem_filter.mp hv
  obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hvF
  have hPv := hPA.trans hAv
  have hi : i = z := Fin.ext (single_interval hk i (hPv (Finset.mem_insert_self z _))
    (hPv (Finset.mem_insert_of_mem (Finset.mem_singleton_self u))))
  exact congrArg (interval k) hi

/-- **Three switching positions on a tight double cycle.** For $k\ge2$ there are distinct
positions $a,b,c$ and an edge $e_0$ containing $a,b$. This is the only edge containing
both $a$ and $b$. Every edge contains exactly one of $a$ and $c$. Thus the position $c$
can be varied along with $b$ without adding any second edge on which both switches act.

Source: [S. Glock, F. Joos, D. Kühn and D. Osthus, *Euler tours in hypergraphs*
(arXiv:1808.07720v2, §1.2, Theorem 2, p. 2, target tour problem; here: tight cycles; switching
positions)][glockJoosKuhnOsthus2020]. -/
public theorem tight_double_cycle_switch_sites (k : ℕ) (hk : 2 ≤ k) :
    ∃ a b c : Fin (2 * k), ∃ e₀ ∈ tightDoubleCycle k, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧
      a ∈ e₀ ∧ b ∈ e₀ ∧ (∀ e ∈ tightDoubleCycle k, a ∈ e → b ∈ e → e = e₀) ∧
      ∀ e ∈ tightDoubleCycle k, (a ∈ e ↔ c ∉ e) := by
  let a : Fin (2 * k) := ⟨0, by omega⟩
  let b : Fin (2 * k) := ⟨k - 1, by omega⟩
  let c : Fin (2 * k) := ⟨k, by omega⟩
  let e₀ := interval k a
  have atZero (j : Fin k) : (⟨j.val, by have hj := j.isLt; omega⟩ : Fin (2 * k)) ∈ e₀ :=
    Finset.mem_image.mpr ⟨j, Finset.mem_univ _, Fin.ext (by
      change (0 + j.val) % (2 * k) = j.val
      rw [Nat.zero_add, Nat.mod_eq_of_lt (by have hj := j.isLt; omega)])⟩
  refine ⟨a, b, c, e₀, Finset.mem_image_of_mem _ (Finset.mem_univ a), ?_, ?_, ?_,
    atZero ⟨0, by omega⟩, atZero ⟨k-1, by omega⟩, ?_, ?_⟩
  · intro h; have hh := congrArg Fin.val h; dsimp [a, b] at hh; omega
  · intro h; have hh := congrArg Fin.val h; dsimp [a, c] at hh; omega
  · intro h; have hh := congrArg Fin.val h; dsimp [b, c] at hh; omega
  · intro e he h₁ h₂
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp he
    exact congrArg (interval k) (show i = a from Fin.ext (single_interval hk i h₁ h₂))
  · intro e he
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp he
    have hi := i.isLt
    change a ∈ interval k i ↔ c ∉ interval k i
    have low (j : Fin k) (h : i.val + j.val < 2 * k) :
        (i.val + j.val) % (2 * k) = i.val + j.val := Nat.mod_eq_of_lt h
    have high (j : Fin k) (h : 2 * k ≤ i.val + j.val) :
        (i.val + j.val) % (2 * k) = i.val + j.val - 2 * k := by
      rw [Nat.mod_eq_sub_mod h, Nat.mod_eq_of_lt (by have hj := j.isLt; omega)]
    constructor
    · intro ha hc
      obtain ⟨j, _, hj⟩ := Finset.mem_image.mp ha
      obtain ⟨l, _, hl⟩ := Finset.mem_image.mp hc
      have h₁ : (i.val + j.val) % (2 * k) = 0 := congrArg Fin.val hj
      have h₂ : (i.val + l.val) % (2 * k) = k := congrArg Fin.val hl
      have hj' := j.isLt
      have hl' := l.isLt
      by_cases h : i.val + j.val < 2 * k <;> by_cases h' : i.val + l.val < 2 * k
      all_goals first | rw [low j h] at h₁ | rw [high j (by omega)] at h₁
      all_goals first | rw [low l h'] at h₂ | rw [high l (by omega)] at h₂
      all_goals omega
    · intro h
      by_cases hz : i.val = 0
      · have hia : i = a := Fin.ext hz
        exact hia.symm ▸ atZero ⟨0, by omega⟩
      by_cases hl : i.val ≤ k
      · exfalso
        apply h
        let j : Fin k := ⟨k - i.val, by omega⟩
        exact Finset.mem_image.mpr ⟨j, Finset.mem_univ _, Fin.ext (by
          change (i.val + (k - i.val)) % (2 * k) = k
          rw [Nat.add_sub_of_le hl, Nat.mod_eq_of_lt (by omega)])⟩
      · let j : Fin k := ⟨2 * k - i.val, by omega⟩
        exact Finset.mem_image.mpr ⟨j, Finset.mem_univ _, Fin.ext (by
          change (i.val + (2 * k - i.val)) % (2 * k) = 0
          rw [Nat.add_sub_of_le hi.le, Nat.mod_self])⟩

end MathlibExt.Combinatorics.UniversalCycles
