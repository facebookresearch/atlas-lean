/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.ComputationalBiology.TopologicalRNAStructures

/-!
# The genus-zero functional equation for topological RNA structures

This file proves the genus-`0` functional equation `(x²y)^r 𝐃_0² - 𝐁 𝐃_0 + 𝐀 = 0` for the
bivariate generating function `𝐃_0 = genFun 0 λ r` of topological RNA structures of genus `0`
with minimum arc-length `λ` and minimum stack-length `r ≥ 1`: the theorem
`genFun_zero_functional_equation` of the namespace
`WantedExt.Biology.ComputationalBiology.TopologicalRNAStructuresWanted`.

The proof has four steps.

* **Genus zero means noncrossing.** For a diagram `σ` on `n ≥ 1` vertices with `a` arcs, the
  number `b` of cycles of the boundary permutation `γ ∘ σ` (`γ = finRotate n`) satisfies
  `b = a + 1` when no two arcs cross and `b + 1 ≤ a` otherwise. Deleting an unpaired vertex
  keeps `a + 1 - b`; deleting a fixed point of `γ ∘ σ`, the right end of a short arc or the
  vertex `0` of an arc `(0, n - 1)`, lowers `a` and `b` by one; a diagram with neither has a
  crossing and at most `a` boundary cycles, and `b ≡ a + 1 (mod 2)` by comparing signs.
* **First-vertex decomposition.** A noncrossing structure splits after the arc at its vertex `0`
  (or after `0` when it is unpaired), so `𝐃 = 1 + (x + 𝐏) 𝐃`, where `𝐏` counts the closed
  structures, those in which `0` is paired with the last vertex.
* **Stack decomposition.** A closed structure starts with a stack of at least `r` arcs. Removing
  its outer arc when the stack has more than `r` arcs, and the whole stack when it has exactly
  `r`, gives `𝐏 = x²y 𝐏 + (x²y)^r (𝐎 - ∑_{i=0}^{λ-2} xⁱ)`, where `𝐎 = 𝐃 - 𝐏` counts the
  structures that are not closed: below `λ - 1` vertices the only structure has no arc.
* **Algebra.** These three identities give the quadratic equation.

Diagrams are handled as functions on `ℕ` that are involutions of `{0, …, n - 1}` and the identity
from `n` on, so that concatenating, nesting and splitting them is arithmetic.

The hypothesis `1 ≤ λ` of the theorem is the source's; the proof does not use it, since for
`λ = 0` the structures and the polynomial `𝐁` are those of `λ = 1`.

## References

* T. J. X. Li and C. M. Reidys, *Statistics of topological RNA structures*, arXiv:1606.06956
  (2016), Theorem 5, equation (3), p. 8, credited there to C. Barrett, T. J. X. Li and
  C. M. Reidys, *RNA secondary structures having a compatible sequence of certain nucleotide
  ratios*, J. Comput. Biol. (2016). The source states the theorem without proof, and states that
  the structures of genus `0` are the secondary structures (p. 3); the proofs here are derived
  here.
-/

open Finset Equiv MetaMathlibExt

namespace Domains.Biology.ComputationalBiology.TopologicalRNAStructures.GenusZero

/-! ### Value lemmas -/

theorem val_succAbove {m : ℕ} (p : Fin (m + 1)) (z : Fin m) :
    ((p.succAbove z : Fin (m + 1)) : ℕ) = if (z : ℕ) < p then (z : ℕ) else (z : ℕ) + 1 := by
  unfold Fin.succAbove
  split_ifs with h1 h2 h2
  · rfl
  · exact absurd (Fin.lt_def.mp h1) (by simpa using h2)
  · exact absurd (Fin.lt_def.mpr (by simpa using h2)) h1
  · rfl

theorem val_cycleRange {m : ℕ} (p v : Fin (m + 1)) :
    ((Fin.cycleRange p v : Fin (m + 1)) : ℕ) =
      if (v : ℕ) < p then (v : ℕ) + 1 else if (v : ℕ) = p then 0 else (v : ℕ) := by
  split_ifs with h1 h2
  · rw [Fin.coe_cycleRange_of_lt (Fin.lt_def.mpr h1)]
  · rw [show v = p from Fin.ext h2, Fin.cycleRange_self]; rfl
  · rw [Fin.cycleRange_of_gt (Fin.lt_def.mpr (by omega))]

theorem val_finRotate {k : ℕ} (v : Fin (k + 1)) :
    ((finRotate (k + 1) v : Fin (k + 1)) : ℕ) = if (v : ℕ) = k then 0 else (v : ℕ) + 1 := by
  rw [coe_finRotate]
  simp only [Fin.ext_iff, Fin.val_last]

theorem val_swap_zero {k : ℕ} (q x : Fin (k + 1)) :
    ((swap 0 q x : Fin (k + 1)) : ℕ) =
      if (x : ℕ) = 0 then (q : ℕ) else if (x : ℕ) = q then 0 else (x : ℕ) := by
  by_cases h1 : (x : ℕ) = 0
  · have hx : x = 0 := Fin.ext h1
    subst hx
    simp
  · by_cases h2 : (x : ℕ) = q
    · have hx : x = q := Fin.ext h2
      subst hx
      simp [h1]
    · rw [swap_apply_of_ne_of_ne (fun h => h1 (by rw [h]; rfl)) (fun h => h2 (by rw [h]))]
      simp [h1, h2]

/-! ### Cycle counts -/

theorem cycleQuotientCount_conj {α : Type*} [Fintype α] (τ π : Perm α) :
    cycleQuotientCount (τ * π * τ⁻¹) = cycleQuotientCount π := by
  classical
  rw [cycleQuotientCount_eq, cycleQuotientCount_eq, Perm.cycleType_conj, Perm.card_fixedPoints,
    Perm.card_fixedPoints, Perm.cycleType_conj]

/-- Deleting the point `p` from a permutation of `Fin (m + 1)`. -/
theorem cycleQuotientCount_delete {m : ℕ} (π : Perm (Fin (m + 1))) (p : Fin (m + 1))
    (e : Perm (Fin m))
    (he : ∀ z, Fin.cycleRange p (π (p.succAbove z)) =
      swap 0 (Fin.cycleRange p (π p)) (e z).succ) :
    cycleQuotientCount π = cycleQuotientCount e + if π p = p then 1 else 0 := by
  set τ := Fin.cycleRange p
  set q := τ (π p) with hq
  have hconj : τ * π * τ⁻¹ = Perm.decomposeFin.symm (q, e) := by
    ext1 x
    obtain ⟨y, rfl⟩ := τ.surjective x
    rw [Perm.mul_apply, Perm.mul_apply, Perm.inv_def, Equiv.symm_apply_apply]
    rcases Fin.eq_self_or_eq_succAbove p y with rfl | ⟨z, rfl⟩
    · rw [show τ y = 0 from Fin.cycleRange_self y, Perm.decomposeFin_symm_apply_zero]
    · rw [show τ (p.succAbove z) = z.succ from Fin.cycleRange_succAbove p z,
        Perm.decomposeFin_symm_apply_succ, he]
  rw [← cycleQuotientCount_conj τ π, hconj]
  by_cases hp : π p = p
  · have : q = 0 := by rw [hq, hp]; exact Fin.cycleRange_self p
    rw [this, cycleQuotientCount_decomposeFin_zero]
    simp [hp]
  · have hq0 : q ≠ 0 := by
      rw [hq]
      intro h
      apply hp
      have h2 : τ (π p) = τ p := by rw [h]; exact (Fin.cycleRange_self p).symm
      exact τ.injective h2
    obtain ⟨q', hq'⟩ := Fin.exists_succ_eq.mpr hq0
    rw [← hq', cycleQuotientCount_decomposeFin_succ]
    simp [hp]


/-! ### Deleting a vertex of a partial chord diagram -/

/-- The index of `y ≠ p` once `p` is deleted. -/
def skip {m : ℕ} (p y : Fin (m + 1)) (h : y ≠ p) : Fin m :=
  ⟨if (y : ℕ) < p then y else y - 1, by
    have := y.isLt
    have := p.isLt
    have : (y : ℕ) ≠ p := fun e => h (Fin.ext e)
    split_ifs <;> omega⟩

theorem val_skip {m : ℕ} (p y : Fin (m + 1)) (h : y ≠ p) :
    ((skip p y h : Fin m) : ℕ) = if (y : ℕ) < p then (y : ℕ) else (y : ℕ) - 1 := rfl

theorem succAbove_skip {m : ℕ} (p y : Fin (m + 1)) (h : y ≠ p) : p.succAbove (skip p y h) = y := by
  have : (y : ℕ) ≠ p := fun e => h (Fin.ext e)
  apply Fin.ext
  rw [val_succAbove, val_skip]
  split_ifs <;> omega

theorem skip_succAbove {m : ℕ} (p : Fin (m + 1)) (z : Fin m) (h : p.succAbove z ≠ p) :
    skip p (p.succAbove z) h = z := by
  apply Fin.ext
  rw [val_skip, val_succAbove]
  split_ifs <;> omega

/-- Delete the vertex `p`; its partner, if any, becomes unpaired. -/
def delFun {m : ℕ} (σ : PartialChordDiagram (m + 1)) (p : Fin (m + 1)) (z : Fin m) : Fin m :=
  if h : σ.1 (p.succAbove z) = p then z else skip p _ h

/-- Following the pairing twice returns to the original vertex. -/
public theorem sigma_sigma {n : ℕ} (σ : PartialChordDiagram n) (x : Fin n) : σ.1 (σ.1 x) = x := by
  rw [← Perm.mul_apply, σ.2, Perm.one_apply]

theorem delFun_involutive {m : ℕ} (σ : PartialChordDiagram (m + 1)) (p : Fin (m + 1)) :
    Function.Involutive (delFun σ p) := by
  intro z
  by_cases h : σ.1 (p.succAbove z) = p
  · simp only [delFun, h, dite_true]
  · have h1 : delFun σ p z = skip p _ h := by simp only [delFun, h, dite_false]
    rw [h1]
    have h2 : σ.1 (p.succAbove (skip p _ h)) = p.succAbove z := by
      rw [succAbove_skip, sigma_sigma]
    simp [delFun, h2, skip_succAbove, Fin.succAbove_ne]

/-- The partial chord diagram with the vertex `p` deleted. -/
def delete {m : ℕ} (σ : PartialChordDiagram (m + 1)) (p : Fin (m + 1)) :
    PartialChordDiagram m :=
  ⟨(delFun_involutive σ p).toPerm _, by
    ext z
    simp [Perm.mul_apply, delFun_involutive σ p z]⟩

theorem delete_apply {m : ℕ} (σ : PartialChordDiagram (m + 1)) (p : Fin (m + 1)) (z : Fin m) :
    (delete σ p).1 z = delFun σ p z := rfl

theorem val_delete {m : ℕ} (σ : PartialChordDiagram (m + 1)) (p : Fin (m + 1)) (z : Fin m) :
    ((delete σ p).1 z : ℕ) =
      if (σ.1 (p.succAbove z) : ℕ) = p then (z : ℕ)
      else if (σ.1 (p.succAbove z) : ℕ) < p then (σ.1 (p.succAbove z) : ℕ)
      else (σ.1 (p.succAbove z) : ℕ) - 1 := by
  by_cases h : σ.1 (p.succAbove z) = p
  · simp [delete_apply, delFun, h]
  · have h' : ¬ ((σ.1 (p.succAbove z) : Fin (m + 1)) : ℕ) = p := fun e => h (Fin.ext e)
    simp [delete_apply, delFun, h, h', val_skip]


set_option maxHeartbeats 1000000 in
-- The case analysis on the positions of the vertices, closed by `omega`, needs more time.
/-- Deleting an unpaired vertex `p` keeps the number of boundary components; deleting a vertex
`p` that is a fixed point of the boundary permutation (the right end of a short arc, or `0` when
`(0, n - 1)` is an arc) removes one boundary component. -/
theorem cqc_boundary_delete {k : ℕ} (σ : PartialChordDiagram (k + 1 + 1)) (p : Fin (k + 1 + 1))
    (h : σ.1 p = p ∨ finRotate (k + 1 + 1) (σ.1 p) = p) :
    cycleQuotientCount (finRotate (k + 1 + 1) * σ.1) =
      cycleQuotientCount (finRotate (k + 1) * (delete σ p).1) +
        if finRotate (k + 1 + 1) (σ.1 p) = p then 1 else 0 := by
  have key := cycleQuotientCount_delete (finRotate (k + 1 + 1) * σ.1) p
    (finRotate (k + 1) * (delete σ p).1) ?_
  · convert key using 3
    simp only [Perm.mul_apply]
  intro z
  simp only [Perm.mul_apply]
  have hXne : p.succAbove z ≠ p := Fin.succAbove_ne p z
  have hYX : σ.1 (σ.1 (p.succAbove z)) = p.succAbove z := sigma_sigma σ _
  have hSp : σ.1 (σ.1 p) = p := sigma_sigma σ p
  have hYS : ((σ.1 (p.succAbove z) : Fin (k + 1 + 1)) : ℕ) ≠ (σ.1 p : ℕ) := fun e => hXne (by
    rw [← hYX, Fin.ext e, hSp])
  have hYP : ((σ.1 (p.succAbove z) : Fin (k + 1 + 1)) : ℕ) = p →
      ((p.succAbove z : Fin (k + 1 + 1)) : ℕ) = (σ.1 p : ℕ) := fun e => by
    rw [← hYX, Fin.ext e]
  have hXv := val_succAbove p z
  have hYlt := (σ.1 (p.succAbove z)).isLt
  have hplt := p.isLt
  have hzlt := z.isLt
  rcases h with h | h
  · rw [h] at hYS hYP ⊢
    apply Fin.ext
    generalize hY : σ.1 (p.succAbove z) = Y at *
    simp only [val_cycleRange, val_swap_zero, Fin.val_succ, val_finRotate, val_delete, hY]
    split_ifs at hXv ⊢ <;> first | contradiction | omega
  · rw [h, Fin.cycleRange_self, swap_self, refl_apply]
    have hSv := val_finRotate (σ.1 p)
    rw [h] at hSv
    have hS : ((σ.1 p : Fin (k + 1 + 1)) : ℕ) = if (p : ℕ) = 0 then k + 1 else (p : ℕ) - 1 := by
      have := (σ.1 p).isLt
      split_ifs at hSv ⊢ <;> omega
    split_ifs at hS with hp0
    all_goals
      apply Fin.ext
      generalize hY : σ.1 (p.succAbove z) = Y at *
      generalize σ.1 p = S at *
      simp only [val_cycleRange, Fin.val_succ, val_finRotate, val_delete, hY]
      split_ifs at hXv ⊢ <;> omega


/-! ### Arcs and crossings under deletion -/

theorem delFun_eq_of_ne {m : ℕ} (σ : PartialChordDiagram (m + 1)) (p : Fin (m + 1)) (z : Fin m)
    (h : σ.1 (p.succAbove z) ≠ p) : p.succAbove (delFun σ p z) = σ.1 (p.succAbove z) := by
  simp only [delFun, h, dite_false, succAbove_skip]

theorem delFun_eq_of_eq {m : ℕ} (σ : PartialChordDiagram (m + 1)) (p : Fin (m + 1)) (z : Fin m)
    (h : σ.1 (p.succAbove z) = p) : delFun σ p z = z := by
  simp only [delFun, h, dite_true]

/-- After deleting `p`, `(z, w)` is an arc exactly when `(p.succAbove z, p.succAbove w)` is. -/
theorem delete_arc_iff {m : ℕ} (σ : PartialChordDiagram (m + 1)) (p : Fin (m + 1))
    (z w : Fin m) (hzw : z ≠ w) :
    (delete σ p).1 z = w ↔ σ.1 (p.succAbove z) = p.succAbove w := by
  rw [delete_apply]
  by_cases h : σ.1 (p.succAbove z) = p
  · rw [delFun_eq_of_eq σ p z h, h]
    exact ⟨fun e => absurd e hzw, fun e => absurd e.symm (Fin.succAbove_ne p w)⟩
  · rw [← delFun_eq_of_ne σ p z h]
    exact ⟨fun e => by rw [e], fun e => Fin.succAbove_right_injective e⟩

theorem arcCount_delete {m : ℕ} (σ : PartialChordDiagram (m + 1)) (p : Fin (m + 1)) :
    (delete σ p).arcCount + (if σ.1 p = p then 0 else 1) = σ.arcCount := by
  classical
  unfold PartialChordDiagram.arcCount
  have hmap : (univ.filter fun z : Fin m => z < (delete σ p).1 z).map p.succAboveEmb =
      univ.filter fun x : Fin (m + 1) => x < σ.1 x ∧ x ≠ p ∧ σ.1 x ≠ p := by
    ext x
    simp only [mem_map, mem_filter, mem_univ, true_and, Fin.coe_succAboveEmb]
    constructor
    · rintro ⟨z, hz, rfl⟩
      have hne : σ.1 (p.succAbove z) ≠ p := by
        intro h
        rw [delete_apply, delFun_eq_of_eq σ p z h] at hz
        exact lt_irrefl _ hz
      refine ⟨?_, Fin.succAbove_ne p z, hne⟩
      rw [← delFun_eq_of_ne σ p z hne, ← delete_apply]
      exact Fin.succAbove_lt_succAbove_iff.mpr hz
    · rintro ⟨hlt, hxp, hσp⟩
      obtain ⟨z, rfl⟩ := Fin.exists_succAbove_eq hxp
      refine ⟨z, ?_, rfl⟩
      rw [← Fin.succAbove_lt_succAbove_iff (p := p), delete_apply, delFun_eq_of_ne σ p z hσp]
      exact hlt
  rw [← card_map p.succAboveEmb, hmap]
  have hsplit := card_filter_add_card_filter_not
    (s := univ.filter fun x : Fin (m + 1) => x < σ.1 x) fun x => x ≠ p ∧ σ.1 x ≠ p
  rw [filter_filter, filter_filter] at hsplit
  rw [← hsplit]
  congr 1
  by_cases hp : σ.1 p = p
  · simp only [hp, ↓reduceIte]
    symm
    rw [card_eq_zero, filter_eq_empty_iff]
    intro x _ ⟨hlt, hx⟩
    apply hx
    refine ⟨fun e => ?_, fun e => ?_⟩
    · rw [e, hp] at hlt; exact lt_irrefl _ hlt
    · have : x = p := by rw [← sigma_sigma σ x, e, hp]
      rw [this, hp] at hlt; exact lt_irrefl _ hlt
  · simp only [hp, ↓reduceIte]
    symm
    rw [card_eq_one]
    refine ⟨min p (σ.1 p), ?_⟩
    ext x
    simp only [mem_filter, mem_univ, true_and, mem_singleton, not_and_or, not_not]
    constructor
    · rintro ⟨hlt, rfl | e⟩
      · have : x < σ.1 x := hlt
        exact (min_eq_left this.le).symm
      · have hx : x = σ.1 p := by rw [← e, sigma_sigma]
        rw [hx, sigma_sigma] at hlt
        rw [hx]
        exact (min_eq_right hlt.le).symm
    · rintro rfl
      rcases lt_or_gt_of_ne (Ne.symm hp) with h | h
      · rw [min_eq_left h.le]
        exact ⟨h, Or.inl rfl⟩
      · rw [min_eq_right h.le, sigma_sigma]
        exact ⟨h, Or.inr rfl⟩


/-- Two crossing arcs `(a, c)` and `(b, d)` with `a < b < c < d`. -/
def Crossing {n : ℕ} (σ : PartialChordDiagram n) : Prop :=
  ∃ a b c d : Fin n, a < b ∧ b < c ∧ c < d ∧ σ.1 a = c ∧ σ.1 b = d

theorem crossing_delete_iff {m : ℕ} (σ : PartialChordDiagram (m + 1)) (p : Fin (m + 1))
    (hp : ∀ a b c d : Fin (m + 1), a < b → b < c → c < d → σ.1 a = c → σ.1 b = d →
      a ≠ p ∧ b ≠ p ∧ c ≠ p ∧ d ≠ p) :
    Crossing (delete σ p) ↔ Crossing σ := by
  constructor
  · rintro ⟨a, b, c, d, hab, hbc, hcd, hac, hbd⟩
    refine ⟨p.succAbove a, p.succAbove b, p.succAbove c, p.succAbove d,
      Fin.succAbove_lt_succAbove_iff.mpr hab, Fin.succAbove_lt_succAbove_iff.mpr hbc,
      Fin.succAbove_lt_succAbove_iff.mpr hcd, ?_, ?_⟩
    · exact (delete_arc_iff σ p a c (hab.trans hbc).ne).mp hac
    · exact (delete_arc_iff σ p b d (hbc.trans hcd).ne).mp hbd
  · rintro ⟨a, b, c, d, hab, hbc, hcd, hac, hbd⟩
    obtain ⟨ha, hb, hc, hd⟩ := hp a b c d hab hbc hcd hac hbd
    obtain ⟨a', rfl⟩ := Fin.exists_succAbove_eq ha
    obtain ⟨b', rfl⟩ := Fin.exists_succAbove_eq hb
    obtain ⟨c', rfl⟩ := Fin.exists_succAbove_eq hc
    obtain ⟨d', rfl⟩ := Fin.exists_succAbove_eq hd
    rw [Fin.succAbove_lt_succAbove_iff] at hab hbc hcd
    exact ⟨a', b', c', d', hab, hbc, hcd,
      (delete_arc_iff σ p a' c' (hab.trans hbc).ne).mpr hac,
      (delete_arc_iff σ p b' d' (hbc.trans hcd).ne).mpr hbd⟩

theorem not_mem_crossing_of_fixed {n : ℕ} (σ : PartialChordDiagram n) (p : Fin n)
    (hσ : σ.1 p = p) : ∀ a b c d : Fin n, a < b → b < c → c < d → σ.1 a = c → σ.1 b = d →
      a ≠ p ∧ b ≠ p ∧ c ≠ p ∧ d ≠ p := by
  intro a b c d hab hbc hcd hac hbd
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro rfl; rw [hσ] at hac; exact absurd hac (hab.trans hbc).ne
  · rintro rfl; rw [hσ] at hbd; exact absurd hbd (hbc.trans hcd).ne
  · rintro rfl
    have : a = c := by rw [← sigma_sigma σ a, hac, hσ]
    exact absurd this (hab.trans hbc).ne
  · rintro rfl
    have : b = d := by rw [← sigma_sigma σ b, hbd, hσ]
    exact absurd this (hbc.trans hcd).ne

theorem not_mem_crossing_of_rotate_fixed {k : ℕ} (σ : PartialChordDiagram (k + 1))
    (p : Fin (k + 1)) (hσ : finRotate (k + 1) (σ.1 p) = p) :
    ∀ a b c d : Fin (k + 1), a < b → b < c → c < d → σ.1 a = c → σ.1 b = d →
      a ≠ p ∧ b ≠ p ∧ c ≠ p ∧ d ≠ p := by
  intro a b c d hab hbc hcd hac hbd
  have hv := val_finRotate (σ.1 p)
  rw [hσ] at hv
  have hab' := Fin.lt_def.mp hab
  have hbc' := Fin.lt_def.mp hbc
  have hcd' := Fin.lt_def.mp hcd
  have hd := d.isLt
  have hca : σ.1 c = a := by rw [← hac, sigma_sigma]
  have hdb : σ.1 d = b := by rw [← hbd, sigma_sigma]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro rfl
    rw [hac] at hv
    split_ifs at hv <;> omega
  · rintro rfl
    rw [hbd] at hv
    split_ifs at hv <;> omega
  · rintro rfl
    rw [hca] at hv
    split_ifs at hv <;> omega
  · rintro rfl
    rw [hdb] at hv
    split_ifs at hv <;> omega

/-- Each arc contributes two paired vertices; unpaired vertices are precisely the fixed points. -/
public theorem two_mul_arcCount {n : ℕ} (σ : PartialChordDiagram n) :
    2 * σ.arcCount = #(univ.filter fun x : Fin n => σ.1 x ≠ x) := by
  classical
  have hswap : #(univ.filter fun i : Fin n => σ.1 i < i) = σ.arcCount := by
    unfold PartialChordDiagram.arcCount
    refine card_nbij' σ.1 σ.1 (fun i hi => ?_) (fun i hi => ?_) (fun i _ => sigma_sigma σ i)
      (fun i _ => sigma_sigma σ i)
    · simp only [coe_filter, mem_univ, true_and] at hi ⊢
      change σ.1 i < σ.1 (σ.1 i)
      rw [sigma_sigma]; exact hi
    · simp only [coe_filter, mem_univ, true_and] at hi ⊢
      change σ.1 (σ.1 i) < σ.1 i
      rw [sigma_sigma]; exact hi
  have hsplit := card_filter_add_card_filter_not
    (s := univ.filter fun x : Fin n => σ.1 x ≠ x) fun x => x < σ.1 x
  rw [filter_filter, filter_filter] at hsplit
  have h1 : (univ.filter fun x : Fin n => σ.1 x ≠ x ∧ x < σ.1 x) =
      univ.filter fun x : Fin n => x < σ.1 x := by
    ext x; simp only [mem_filter, mem_univ, true_and]
    exact ⟨fun h => h.2, fun h => ⟨h.ne', h⟩⟩
  have h2 : (univ.filter fun x : Fin n => σ.1 x ≠ x ∧ ¬ x < σ.1 x) =
      univ.filter fun x : Fin n => σ.1 x < x := by
    ext x; simp only [mem_filter, mem_univ, true_and, not_lt]
    exact ⟨fun h => lt_of_le_of_ne h.2 h.1, fun h => ⟨h.ne, h.le⟩⟩
  rw [h1, h2, hswap] at hsplit
  unfold PartialChordDiagram.arcCount at hsplit ⊢
  omega

theorem sign_of_involution {n : ℕ} (σ : PartialChordDiagram n) :
    Perm.sign σ.1 = (-1) ^ σ.arcCount := by
  classical
  have hmem : ∀ m ∈ σ.1.cycleType, m = 2 := by
    intro m hm
    have h2 := Perm.two_le_of_mem_cycleType hm
    have hd : m ∣ 2 := (Perm.dvd_of_mem_cycleType hm).trans
      (orderOf_dvd_of_pow_eq_one (by rw [sq]; exact σ.2))
    have := Nat.le_of_dvd (by norm_num) hd
    omega
  have hrep : σ.1.cycleType = Multiset.replicate (Multiset.card σ.1.cycleType) 2 :=
    Multiset.eq_replicate_card.mpr hmem
  have hsum : σ.1.cycleType.sum = 2 * Multiset.card σ.1.cycleType := by
    conv_lhs => rw [hrep]
    rw [Multiset.sum_replicate, smul_eq_mul, mul_comm]
  have hsupp : σ.1.cycleType.sum = 2 * σ.arcCount := by
    rw [Perm.sum_cycleType, two_mul_arcCount]
    congr 1
  rw [Perm.sign_of_cycleType]
  have hcard : Multiset.card σ.1.cycleType = σ.arcCount := by omega
  rw [hsupp, hcard, pow_add, pow_mul]
  simp

/-- The number of boundary components has the parity of the number of arcs plus one. -/
theorem cqc_parity {n : ℕ} (hn : 1 ≤ n) (σ : PartialChordDiagram n) :
    cycleQuotientCount (finRotate n * σ.1) % 2 = (σ.arcCount + 1) % 2 := by
  classical
  set π := finRotate n * σ.1
  have hsign : Perm.sign π = (-1) ^ (n - 1) * (-1) ^ σ.arcCount := by
    rw [Perm.sign_mul, sign_finRotate, sign_of_involution]
  have hc := cycleQuotientCount_eq π
  have hfix := Perm.card_fixedPoints π
  have hle := Perm.sum_cycleType_le π
  rw [Fintype.card_fin] at hfix hle
  have hs2 : Perm.sign π = (-1) ^ (n + cycleQuotientCount π) := by
    rw [Perm.sign_of_cycleType]
    have : π.cycleType.sum + Multiset.card π.cycleType + 2 * Fintype.card (Function.fixedPoints π) =
        n + cycleQuotientCount π := by omega
    rw [← this, pow_add _ (π.cycleType.sum + Multiset.card π.cycleType), pow_mul]
    simp
  rw [hs2, ← pow_add] at hsign
  have h1 := Int.units_pow_eq_pow_mod_two (-1) (n + cycleQuotientCount π)
  have h2 := Int.units_pow_eq_pow_mod_two (-1) (n - 1 + σ.arcCount)
  rw [hsign, h2] at h1
  have key : (n + cycleQuotientCount π) % 2 = (n - 1 + σ.arcCount) % 2 := by
    rcases Nat.mod_two_eq_zero_or_one (n + cycleQuotientCount π) with h | h <;>
    rcases Nat.mod_two_eq_zero_or_one (n - 1 + σ.arcCount) with h' | h'
    · omega
    · rw [h, h'] at h1; exact absurd h1 (by decide)
    · rw [h, h'] at h1; exact absurd h1 (by decide)
    · omega
  omega

theorem exists_short_arc {n : ℕ} (σ : PartialChordDiagram n) (hnc : ¬ Crossing σ)
    (hfix : ∀ x, σ.1 x ≠ x) (x0 : Fin n) :
    ∃ a b : Fin n, (b : ℕ) = a + 1 ∧ σ.1 a = b := by
  classical
  set A := univ.filter fun a : Fin n => a < σ.1 a with hA
  have hAne : A.Nonempty := by
    rcases lt_or_gt_of_ne (hfix x0) with h | h
    · exact ⟨σ.1 x0, by simp only [hA, mem_filter, mem_univ, true_and, sigma_sigma]; exact h⟩
    · exact ⟨x0, by simp only [hA, mem_filter, mem_univ, true_and]; exact h⟩
  obtain ⟨a, haA, hmin⟩ := exists_min_image A (fun a => (σ.1 a : ℕ) - a) hAne
  have hac : a < σ.1 a := by simpa [hA] using haA
  have hac' := Fin.lt_def.mp hac
  by_contra hno
  push Not at hno
  have hc_ne : (σ.1 a : ℕ) ≠ a + 1 := fun e => hno a (σ.1 a) e rfl
  have hb_lt : (a : ℕ) + 1 < n := by have := (σ.1 a).isLt; omega
  set b : Fin n := ⟨a + 1, hb_lt⟩ with hb
  have hbv : (b : ℕ) = a + 1 := rfl
  have hdb : σ.1 (σ.1 b) = b := sigma_sigma σ b
  have hca : σ.1 (σ.1 a) = a := sigma_sigma σ a
  have hdne : σ.1 b ≠ b := hfix b
  have hdv : (σ.1 b : ℕ) ≠ b := fun e => hdne (Fin.ext e)
  rcases lt_trichotomy (σ.1 b : ℕ) a with hd | hd | hd
  · exact hnc ⟨σ.1 b, a, b, σ.1 a, Fin.lt_def.mpr hd, Fin.lt_def.mpr (by omega),
      Fin.lt_def.mpr (by omega), hdb, rfl⟩
  · have : σ.1 b = a := Fin.ext hd
    have hb' : b = σ.1 a := by rw [← this, hdb]
    exact hc_ne (by rw [← hb'])
  · rcases lt_trichotomy (σ.1 b : ℕ) (σ.1 a) with hd' | hd' | hd'
    · have hbA : b ∈ A := by
        simp only [hA, mem_filter, mem_univ, true_and]
        exact Fin.lt_def.mpr (by omega)
      have := hmin b hbA
      omega
    · have : σ.1 b = σ.1 a := Fin.ext hd'
      have : b = a := σ.1.injective this
      have := congrArg Fin.val this
      omega
    · exact hnc ⟨a, b, σ.1 a, σ.1 b, Fin.lt_def.mpr (by omega), Fin.lt_def.mpr (by omega),
        Fin.lt_def.mpr hd', rfl, rfl⟩

theorem base_case {k : ℕ} (σ : PartialChordDiagram (k + 1)) (hfix : ∀ x, σ.1 x ≠ x)
    (hγ : ∀ x, finRotate (k + 1) (σ.1 x) ≠ x) :
    Crossing σ ∧ cycleQuotientCount (finRotate (k + 1) * σ.1) ≤ σ.arcCount := by
  classical
  constructor
  · by_contra hnc
    obtain ⟨a, b, hab, hσ⟩ := exists_short_arc σ hnc hfix 0
    apply hγ b
    have hb := sigma_sigma σ b
    rw [← hσ, sigma_sigma]
    apply Fin.ext
    rw [val_finRotate]
    have := b.isLt
    split_ifs <;> omega
  · set π := finRotate (k + 1) * σ.1
    have hc := cycleQuotientCount_eq π
    have hfix0 : Fintype.card (Function.fixedPoints π) = 0 := by
      rw [Fintype.card_eq_zero_iff]
      exact ⟨fun ⟨x, hx⟩ => hγ x hx⟩
    have h2 : Multiset.card π.cycleType • 2 ≤ π.cycleType.sum :=
      Multiset.card_nsmul_le_sum fun x hx => Perm.two_le_of_mem_cycleType hx
    have hle := Perm.sum_cycleType_le π
    rw [Fintype.card_fin] at hle
    have hn : 2 * σ.arcCount = k + 1 := by
      rw [two_mul_arcCount]
      simp [hfix]
    rw [smul_eq_mul] at h2
    omega

theorem finRotate_ne_self {k : ℕ} (p : Fin (k + 1 + 1)) : finRotate (k + 1 + 1) p ≠ p := by
  intro h
  have := val_finRotate p
  rw [h] at this
  split_ifs at this <;> omega

theorem boundary_arc_relation :
    ∀ n, 1 ≤ n → ∀ σ : PartialChordDiagram n,
      (¬ Crossing σ → cycleQuotientCount (finRotate n * σ.1) = σ.arcCount + 1) ∧
      (Crossing σ → cycleQuotientCount (finRotate n * σ.1) + 1 ≤ σ.arcCount) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro hn σ
  rcases Nat.lt_or_ge n 2 with hn2 | hn2
  · obtain rfl : n = 1 := by omega
    have hσ1 : σ.1 = 1 := Subsingleton.elim _ _
    have hnc : ¬ Crossing σ := by
      rintro ⟨a, b, c, d, hab, hbc, hcd, -, -⟩
      have := Fin.lt_def.mp hab; have := Fin.lt_def.mp hbc; have := Fin.lt_def.mp hcd
      have := d.isLt; omega
    refine ⟨fun _ => ?_, fun h => absurd h hnc⟩
    have harc : σ.arcCount = 0 := by
      unfold PartialChordDiagram.arcCount
      simp [hσ1]
    rw [harc, hσ1, mul_one, cycleQuotientCount_eq]
    have : finRotate 1 = 1 := Subsingleton.elim _ _
    rw [this]
    simp
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 + 1 := ⟨n - 2, by omega⟩
  have ih' := ih (k + 1) (by omega) (by omega)
  by_cases hU : ∃ p, σ.1 p = p
  · obtain ⟨p, hp⟩ := hU
    have hc := cqc_boundary_delete σ p (Or.inl hp)
    have hγp : finRotate (k + 1 + 1) (σ.1 p) ≠ p := by rw [hp]; exact finRotate_ne_self p
    simp only [hγp, ↓reduceIte, add_zero] at hc
    have ha := arcCount_delete σ p
    simp only [hp, ↓reduceIte, add_zero] at ha
    have hx := crossing_delete_iff σ p (not_mem_crossing_of_fixed σ p hp)
    obtain ⟨h1, h2⟩ := ih' (delete σ p)
    rw [hc, ← ha]
    exact ⟨fun h => h1 (by rwa [hx]), fun h => h2 (by rwa [hx])⟩
  by_cases hF : ∃ p, finRotate (k + 1 + 1) (σ.1 p) = p
  · obtain ⟨p, hp⟩ := hF
    have hc := cqc_boundary_delete σ p (Or.inr hp)
    simp only [hp, ↓reduceIte] at hc
    have hσp : σ.1 p ≠ p := by
      intro h; rw [h] at hp; exact finRotate_ne_self p hp
    have ha := arcCount_delete σ p
    simp only [hσp, ↓reduceIte] at ha
    have hx := crossing_delete_iff σ p (not_mem_crossing_of_rotate_fixed σ p hp)
    obtain ⟨h1, h2⟩ := ih' (delete σ p)
    rw [hc, ← ha]
    exact ⟨fun h => by rw [h1 (by rwa [hx])], fun h => by have := h2 (by rwa [hx]); omega⟩
  push Not at hU hF
  obtain ⟨hcross, hle⟩ := base_case σ hU hF
  have hpar := cqc_parity (by omega) σ
  refine ⟨fun h => absurd hcross h, fun _ => ?_⟩
  omega

/-- **Genus zero means noncrossing.** -/
theorem genus_eq_zero_iff {n : ℕ} (σ : PartialChordDiagram n) :
    σ.genus = 0 ↔ ¬ Crossing σ := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have : ¬ Crossing σ := fun ⟨a, _⟩ => a.elim0
    simp only [this, not_false_eq_true, iff_true]
    unfold PartialChordDiagram.genus PartialChordDiagram.arcCount
      PartialChordDiagram.boundaryCount
    simp
  obtain ⟨h1, h2⟩ := boundary_arc_relation n hn σ
  have hb : σ.boundaryCount = cycleQuotientCount (finRotate n * σ.1) :=
    PartialChordDiagram.boundaryCount_eq_cycleQuotientCount σ
  unfold PartialChordDiagram.genus
  rw [hb]
  constructor
  · intro hg hc
    have := h2 hc
    omega
  · intro hnc
    rw [h1 hnc]
    omega

/-! ### Diagrams as involutions of `ℕ` -/

/-- A diagram on `n` vertices as a function on `ℕ`, the identity from `n` on. -/
def phi {n : ℕ} (σ : PartialChordDiagram n) (i : ℕ) : ℕ :=
  if h : i < n then (σ.1 ⟨i, h⟩ : ℕ) else i

/-- `f` is an involution of `{0, …, n - 1}` and the identity from `n` on. -/
structure IsInvOn (n : ℕ) (f : ℕ → ℕ) : Prop where
  lt : ∀ i < n, f i < n
  inv : ∀ i < n, f (f i) = i
  fix : ∀ i, n ≤ i → f i = i

theorem phi_lt {n : ℕ} (σ : PartialChordDiagram n) {i : ℕ} (hi : i < n) : phi σ i < n := by
  simp only [phi, hi, dite_true]; exact (σ.1 _).isLt

theorem phi_fin {n : ℕ} (σ : PartialChordDiagram n) (i : Fin n) : phi σ i = σ.1 i := by
  simp only [phi, i.isLt, dite_true]

theorem phi_isInvOn {n : ℕ} (σ : PartialChordDiagram n) : IsInvOn n (phi σ) where
  lt i hi := phi_lt σ hi
  inv i hi := by
    have h1 : phi σ i = σ.1 ⟨i, hi⟩ := phi_fin σ ⟨i, hi⟩
    rw [h1, phi_fin, sigma_sigma]
  fix i hi := by simp only [phi, show ¬ i < n by omega, dite_false]

theorem IsInvOn.involutive_fin {n : ℕ} {f : ℕ → ℕ} (hf : IsInvOn n f) :
    Function.Involutive (fun i : Fin n => (⟨f i, hf.lt i i.isLt⟩ : Fin n)) := by
  intro i
  ext
  exact hf.inv i i.isLt

/-- The diagram given by an involution of `{0, …, n - 1}`. -/
def ofFun (n : ℕ) (f : ℕ → ℕ) (hf : IsInvOn n f) : PartialChordDiagram n :=
  ⟨hf.involutive_fin.toPerm _, by
    ext i
    simp [Perm.mul_apply, hf.involutive_fin i]⟩

theorem ofFun_apply (n : ℕ) (f : ℕ → ℕ) (hf : IsInvOn n f) (i : Fin n) :
    ((ofFun n f hf).1 i : ℕ) = f i := rfl

theorem phi_ofFun (n : ℕ) (f : ℕ → ℕ) (hf : IsInvOn n f) : phi (ofFun n f hf) = f := by
  funext i
  by_cases hi : i < n
  · rw [phi_fin (ofFun n f hf) ⟨i, hi⟩, ofFun_apply]
  · simp only [phi, hi, dite_false]
    exact (hf.fix i (by omega)).symm

theorem phi_injective {n : ℕ} {σ τ : PartialChordDiagram n} (h : phi σ = phi τ) : σ = τ := by
  apply Subtype.ext
  ext i
  have := congrFun h i
  rwa [phi_fin, phi_fin] at this


/-! ### The conditions in terms of `phi` -/

/-- Noncrossing. -/
def NC (n : ℕ) (f : ℕ → ℕ) : Prop :=
  ¬ ∃ a b c d, a < b ∧ b < c ∧ c < d ∧ d < n ∧ f a = c ∧ f b = d

/-- `(i, j)` is an arc. -/
def ArcAt (n : ℕ) (f : ℕ → ℕ) (i j : ℕ) : Prop := i < j ∧ j < n ∧ f i = j

/-- Minimum arc length. -/
def MinArc (lam n : ℕ) (f : ℕ → ℕ) : Prop := ∀ i < n, i < f i → lam ≤ f i - i

/-- Minimum stack length. -/
def MinStack (r n : ℕ) (f : ℕ → ℕ) : Prop :=
  ∀ i < n, i < f i → ¬ (1 ≤ i ∧ ArcAt n f (i - 1) (f i + 1)) → ∀ t < r, ArcAt n f (i + t) (f i - t)

/-- Noncrossing structure. -/
def Good (lam r n : ℕ) (f : ℕ → ℕ) : Prop := NC n f ∧ MinArc lam n f ∧ MinStack r n f

/-- Number of arcs. -/
def AC (n : ℕ) (f : ℕ → ℕ) : ℕ := #((range n).filter fun i => i < f i)

theorem crossing_iff {n : ℕ} (σ : PartialChordDiagram n) : Crossing σ ↔ ¬ NC n (phi σ) := by
  unfold NC
  rw [not_not]
  constructor
  · rintro ⟨a, b, c, d, hab, hbc, hcd, hac, hbd⟩
    exact ⟨a, b, c, d, hab, hbc, hcd, d.isLt, by rw [phi_fin, hac], by rw [phi_fin, hbd]⟩
  · rintro ⟨a, b, c, d, hab, hbc, hcd, hd, hac, hbd⟩
    refine ⟨⟨a, by omega⟩, ⟨b, by omega⟩, ⟨c, by omega⟩, ⟨d, hd⟩, hab, hbc, hcd, ?_, ?_⟩
    · exact Fin.ext (by rw [← phi_fin]; exact hac)
    · exact Fin.ext (by rw [← phi_fin]; exact hbd)

theorem isArcAt_iff {n : ℕ} (σ : PartialChordDiagram n) (i j : ℕ) :
    IsArcAt σ i j ↔ ArcAt n (phi σ) i j := by
  unfold IsArcAt ArcAt
  constructor
  · rintro ⟨hi, hj, hij, h⟩
    refine ⟨hij, hj, ?_⟩
    rw [phi_fin σ ⟨i, hi⟩, h]
  · rintro ⟨hij, hj, h⟩
    refine ⟨by omega, hj, hij, ?_⟩
    exact Fin.ext (by rw [← phi_fin]; exact h)

theorem hasMinArcLength_iff {n : ℕ} (lam : ℕ) (σ : PartialChordDiagram n) :
    HasMinArcLength lam σ ↔ MinArc lam n (phi σ) := by
  unfold HasMinArcLength MinArc
  constructor
  · intro h i hi hlt
    have := h ⟨i, hi⟩
    rw [phi_fin σ ⟨i, hi⟩] at hlt ⊢
    exact this (Fin.lt_def.mpr hlt)
  · intro h i hlt
    have := h i i.isLt
    rw [phi_fin] at this
    exact this (Fin.lt_def.mp hlt)

theorem hasMinStackLength_iff {n : ℕ} (r : ℕ) (σ : PartialChordDiagram n) :
    HasMinStackLength r σ ↔ MinStack r n (phi σ) := by
  unfold HasMinStackLength MinStack
  simp only [isArcAt_iff]
  constructor
  · intro h i hi hlt hno t ht
    have := h ⟨i, hi⟩
    rw [phi_fin σ ⟨i, hi⟩] at hlt hno ⊢
    exact this (Fin.lt_def.mpr hlt) hno t ht
  · intro h i hlt hno t ht
    have := h i i.isLt
    rw [phi_fin] at this
    exact this (Fin.lt_def.mp hlt) hno t ht

theorem arcCount_eq {n : ℕ} (σ : PartialChordDiagram n) : σ.arcCount = AC n (phi σ) := by
  unfold PartialChordDiagram.arcCount AC
  have : ((range n).filter fun i => i < phi σ i) =
      (univ.filter fun i : Fin n => i < σ.1 i).map Fin.valEmbedding := by
    ext i
    simp only [mem_filter, mem_range, mem_map, mem_univ, true_and, Fin.valEmbedding_apply]
    constructor
    · rintro ⟨hi, hlt⟩
      refine ⟨⟨i, hi⟩, ?_, rfl⟩
      rw [Fin.lt_def, ← phi_fin σ ⟨i, hi⟩]
      exact hlt
    · rintro ⟨j, hj, rfl⟩
      exact ⟨j.isLt, by rw [phi_fin]; exact Fin.lt_def.mp hj⟩
  rw [this, card_map]

open Classical in
theorem structureCount_zero_eq (lam r n l : ℕ) :
    structureCount 0 lam r n l =
      #(univ.filter fun σ : PartialChordDiagram n => Good lam r n (phi σ) ∧ AC n (phi σ) = l) := by
  unfold structureCount
  congr 1
  ext σ
  simp only [mem_filter, mem_univ, true_and]
  rw [genus_eq_zero_iff, crossing_iff, not_not, IsStructure, hasMinArcLength_iff,
    hasMinStackLength_iff, arcCount_eq, Good]
  tauto

/-! ### Concatenation -/

/-- `g` on `{0, …, a - 1}` followed by `h` on `{a, …, a + b - 1}`. -/
def concatF (a b : ℕ) (g h : ℕ → ℕ) (i : ℕ) : ℕ :=
  if i < a then g i else if i < a + b then h (i - a) + a else i

/-- The restriction to `{0, …, a - 1}`. -/
def leftF (a : ℕ) (f : ℕ → ℕ) (i : ℕ) : ℕ := if i < a then f i else i

/-- The restriction to `{a, …, a + b - 1}`, shifted down by `a`. -/
def rightF (a b : ℕ) (f : ℕ → ℕ) (i : ℕ) : ℕ := if i < b then f (i + a) - a else i

theorem isInvOn_concatF {a b : ℕ} {g h : ℕ → ℕ} (hg : IsInvOn a g) (hh : IsInvOn b h) :
    IsInvOn (a + b) (concatF a b g h) where
  lt i hi := by
    unfold concatF
    split_ifs with h1
    · have := hg.lt i h1; omega
    · have := hh.lt (i - a) (by omega); omega
  inv i hi := by
    unfold concatF
    by_cases h1 : i < a
    · have := hg.lt i h1
      simp only [h1, ite_true, this]
      exact hg.inv i h1
    · have h2 : i < a + b := hi
      have := hh.lt (i - a) (by omega)
      simp only [h1, ite_false, h2, ite_true]
      rw [ite_eq_right (by omega), ite_eq_left (by omega), Nat.add_sub_cancel, hh.inv _ (by omega)]
      omega
  fix i hi := by
    unfold concatF
    rw [ite_eq_right (by omega), ite_eq_right (by omega)]

theorem isInvOn_leftF {a n : ℕ} {f : ℕ → ℕ} (hf : IsInvOn n f) (han : a ≤ n)
    (hclosed : ∀ i < a, f i < a) : IsInvOn a (leftF a f) where
  lt i hi := by simp only [leftF, hi, ite_true]; exact hclosed i hi
  inv i hi := by
    simp only [leftF, hi, ite_true, hclosed i hi]
    exact hf.inv i (by omega)
  fix i hi := by simp only [leftF, show ¬ i < a by omega, ite_false]

theorem isInvOn_rightF {a b : ℕ} {f : ℕ → ℕ} (hf : IsInvOn (a + b) f)
    (hclosed : ∀ i < a, f i < a) : IsInvOn b (rightF a b f) where
  lt i hi := by
    simp only [rightF, hi, ite_true]
    have h1 := hf.lt (i + a) (by omega)
    have h2 : a ≤ f (i + a) := by
      by_contra hlt
      push Not at hlt
      have := hclosed _ hlt
      rw [hf.inv _ (by omega)] at this
      omega
    omega
  inv i hi := by
    have h1 := hf.lt (i + a) (by omega)
    have h2 : a ≤ f (i + a) := by
      by_contra hlt
      push Not at hlt
      have := hclosed _ hlt
      rw [hf.inv _ (by omega)] at this
      omega
    simp only [rightF, hi, ite_true]
    rw [ite_eq_left (by omega), Nat.sub_add_cancel h2, hf.inv _ (by omega)]
    omega
  fix i hi := by simp only [rightF, show ¬ i < b by omega, ite_false]

/-- A good diagram splits after the arc (or unpaired vertex) at `0`. -/
theorem closed_of_NC {n : ℕ} {f : ℕ → ℕ} (hf : IsInvOn n f) (hnc : NC n f) (hn : 0 < n) :
    ∀ i < f 0 + 1, f i < f 0 + 1 := by
  intro i hi
  by_contra hlt
  push Not at hlt
  have h0 := hf.lt 0 hn
  rcases Nat.eq_zero_or_pos i with rfl | hi0
  · omega
  · have hfi := hf.lt i (by omega)
    have hinv := hf.inv 0 hn
    have hne : i ≠ f 0 := fun e => by rw [e, hinv] at hlt; omega
    apply hnc
    refine ⟨0, i, f 0, f i, hi0, by omega, by omega, hfi, rfl, rfl⟩

theorem concatF_leftF_rightF {a b : ℕ} {f : ℕ → ℕ} (hf : IsInvOn (a + b) f)
    (hclosed : ∀ i < a, f i < a) : concatF a b (leftF a f) (rightF a b f) = f := by
  funext i
  unfold concatF leftF rightF
  by_cases h1 : i < a
  · simp only [h1, ite_true]
  · by_cases h2 : i < a + b
    · have h3 : a ≤ f i := by
        by_contra hlt
        push Not at hlt
        have := hclosed _ hlt
        rw [hf.inv _ h2] at this
        omega
      simp only [h1, ite_false, h2, ite_true]
      rw [ite_eq_left (by omega), Nat.sub_add_cancel (show a ≤ i by omega)]
      omega
    · simp only [h1, ite_false, h2]
      exact (hf.fix i (by omega)).symm

theorem leftF_concatF {a b : ℕ} {g h : ℕ → ℕ} (hg : IsInvOn a g) :
    leftF a (concatF a b g h) = g := by
  funext i
  unfold leftF concatF
  by_cases h1 : i < a
  · simp only [h1, ite_true]
  · simp only [h1, ite_false]
    exact (hg.fix i (by omega)).symm

theorem rightF_concatF {a b : ℕ} {g h : ℕ → ℕ} (hh : IsInvOn b h) :
    rightF a b (concatF a b g h) = h := by
  funext i
  unfold rightF concatF
  by_cases h1 : i < b
  · simp only [h1, ite_true]
    rw [ite_eq_right (by omega), ite_eq_left (by omega), Nat.add_sub_cancel, Nat.add_sub_cancel]
  · simp only [h1, ite_false]
    exact (hh.fix i (by omega)).symm

section Concat

variable {a b : ℕ} {g h : ℕ → ℕ}

theorem concatF_of_lt {i : ℕ} (hi : i < a) : concatF a b g h i = g i := by
  simp only [concatF, hi, ite_true]

theorem concatF_of_ge {i : ℕ} (hi : a ≤ i) (hi' : i < a + b) :
    concatF a b g h i = h (i - a) + a := by
  simp only [concatF, show ¬ i < a by omega, hi', ite_true, ite_false]

theorem concatF_add {i : ℕ} (hi : i < b) : concatF a b g h (i + a) = h i + a := by
  rw [concatF_of_ge (by omega) (by omega), Nat.add_sub_cancel]

theorem NC_concatF (hg : IsInvOn a g) :
    NC (a + b) (concatF a b g h) ↔ NC a g ∧ NC b h := by
  unfold NC
  constructor
  · intro hf
    refine ⟨fun ⟨p, q, c, d, hpq, hqc, hcd, hd, hpc, hqd⟩ => hf ?_,
      fun ⟨p, q, c, d, hpq, hqc, hcd, hd, hpc, hqd⟩ => hf ?_⟩
    · exact ⟨p, q, c, d, hpq, hqc, hcd, by omega, by rw [concatF_of_lt (by omega), hpc],
        by rw [concatF_of_lt (by omega), hqd]⟩
    · refine ⟨p + a, q + a, c + a, d + a, by omega, by omega, by omega, by omega, ?_, ?_⟩
      · rw [concatF_add (by omega), hpc]
      · rw [concatF_add (by omega), hqd]
  · rintro ⟨hng, hnh⟩ ⟨p, q, c, d, hpq, hqc, hcd, hd, hpc, hqd⟩
    by_cases hpa : p < a
    · rw [concatF_of_lt hpa] at hpc
      have hc := hg.lt p hpa
      rw [concatF_of_lt (by omega)] at hqd
      have hd' := hg.lt q (by omega)
      exact hng ⟨p, q, c, d, hpq, hqc, hcd, by omega, hpc, hqd⟩
    · rw [concatF_of_ge (by omega) (by omega)] at hpc
      rw [concatF_of_ge (by omega) (by omega)] at hqd
      exact hnh ⟨p - a, q - a, c - a, d - a, by omega, by omega, by omega, by omega,
        by omega, by omega⟩

theorem MinArc_concatF (lam : ℕ) :
    MinArc lam (a + b) (concatF a b g h) ↔ MinArc lam a g ∧ MinArc lam b h := by
  unfold MinArc
  constructor
  · intro hf
    refine ⟨fun i hi hlt => ?_, fun i hi hlt => ?_⟩
    · have := hf i (by omega) (by rw [concatF_of_lt hi]; exact hlt)
      rwa [concatF_of_lt hi] at this
    · have := hf (i + a) (by omega) (by rw [concatF_add hi]; omega)
      rw [concatF_add hi] at this
      omega
  · rintro ⟨h1, h2⟩ i hi hlt
    by_cases hia : i < a
    · rw [concatF_of_lt hia] at hlt ⊢
      exact h1 i hia hlt
    · rw [concatF_of_ge (by omega) hi] at hlt ⊢
      have := h2 (i - a) (by omega) (by omega)
      omega

theorem ArcAt_concatF_left {i j : ℕ} (hg : IsInvOn a g) (hi : i < a) :
    ArcAt (a + b) (concatF a b g h) i j ↔ ArcAt a g i j := by
  unfold ArcAt
  rw [concatF_of_lt hi]
  have := hg.lt i hi
  constructor
  · rintro ⟨h1, h2, h3⟩; exact ⟨h1, by omega, h3⟩
  · rintro ⟨h1, h2, h3⟩; exact ⟨h1, by omega, h3⟩

theorem ArcAt_concatF_right {i j : ℕ} (hi : i < b) :
    ArcAt (a + b) (concatF a b g h) (i + a) (j + a) ↔ ArcAt b h i j := by
  unfold ArcAt
  rw [concatF_add hi]
  constructor
  · rintro ⟨h1, h2, h3⟩; exact ⟨by omega, by omega, by omega⟩
  · rintro ⟨h1, h2, h3⟩; exact ⟨by omega, by omega, by omega⟩

theorem MinStack_concatF (r : ℕ) (hg : IsInvOn a g) (hh : IsInvOn b h) :
    MinStack r (a + b) (concatF a b g h) ↔ MinStack r a g ∧ MinStack r b h := by
  unfold MinStack
  constructor
  · intro hf
    refine ⟨fun i hi hlt hno t ht => ?_, fun i hi hlt hno t ht => ?_⟩
    · have hgi := hg.lt i hi
      have key := hf i (by omega) (by rw [concatF_of_lt hi]; exact hlt) (by
        rw [concatF_of_lt hi]
        rintro ⟨h1, h2⟩
        exact hno ⟨h1, (ArcAt_concatF_left hg (by omega)).mp h2⟩) t ht
      rw [concatF_of_lt hi] at key
      have hit : i + t < g i - t := key.1
      exact (ArcAt_concatF_left hg (by omega)).mp key
    · have hhi := hh.lt i hi
      have key := hf (i + a) (by omega) (by rw [concatF_add hi]; omega) (by
        rw [concatF_add hi]
        rintro ⟨h1, h2⟩
        rcases Nat.eq_zero_or_pos i with rfl | hi0
        · have h3 := h2.2.2
          rw [concatF_of_lt (by omega)] at h3
          have := hg.lt (0 + a - 1) (by omega)
          omega
        · apply hno
          refine ⟨hi0, ?_⟩
          have := (ArcAt_concatF_right (a := a) (b := b) (g := g) (h := h) (i := i - 1)
            (j := h i + 1) (by omega)).mp (by
              rw [show i - 1 + a = i + a - 1 by omega, show h i + 1 + a = h i + a + 1 by omega]
              exact h2)
          exact this) t ht
      rw [concatF_add hi] at key
      have h1 : i + a + t = (i + t) + a := by omega
      have h2 : h i + a - t = (h i - t) + a := by
        have := key.1
        omega
      rw [h1, h2] at key
      exact (ArcAt_concatF_right (a := a) (b := b) (g := g) (h := h)
        (by have := key.1; omega)).mp key
  · rintro ⟨h1, h2⟩ i hi hlt hno t ht
    by_cases hia : i < a
    · rw [concatF_of_lt hia] at hlt hno ⊢
      have hgi := hg.lt i hia
      have key := h1 i hia hlt (by
        rintro ⟨h3, h4⟩
        exact hno ⟨h3, (ArcAt_concatF_left hg (by omega)).mpr h4⟩) t ht
      exact (ArcAt_concatF_left hg (by have := key.1; omega)).mpr key
    · have hia' : a ≤ i := by omega
      rw [concatF_of_ge hia' hi] at hlt hno ⊢
      have hhi := hh.lt (i - a) (by omega)
      have key := h2 (i - a) (by omega) (by omega) (by
        rintro ⟨h3, h4⟩
        apply hno
        refine ⟨by omega, ?_⟩
        have := (ArcAt_concatF_right (a := a) (b := b) (g := g) (h := h) (i := i - a - 1)
          (j := h (i - a) + 1) (by omega)).mpr h4
        rwa [show i - a - 1 + a = i - 1 by omega,
          show h (i - a) + 1 + a = h (i - a) + a + 1 by omega] at this) t ht
      have := (ArcAt_concatF_right (a := a) (b := b) (g := g) (h := h) (i := i - a + t)
        (j := h (i - a) - t) (by have := key.1; omega)).mpr key
      rwa [show i - a + t + a = i + t by omega,
        show h (i - a) - t + a = h (i - a) + a - t by have := key.1; omega] at this

theorem AC_concatF :
    AC (a + b) (concatF a b g h) = AC a g + AC b h := by
  unfold AC
  simp only [card_filter]
  rw [sum_range_add]
  congr 1
  · apply sum_congr rfl
    intro i hi
    rw [concatF_of_lt (mem_range.mp hi)]
  · apply sum_congr rfl
    intro i hi
    rw [add_comm a i, concatF_add (mem_range.mp hi)]
    simp only [add_lt_add_iff_right]

end Concat

/-! ### Wrapping in `k` nested arcs -/

/-- `g` on `{0, …, m - 1}` inside the arcs `(t, m + 2k - 1 - t)`, `t < k`. -/
def wrapF (k m : ℕ) (g : ℕ → ℕ) (i : ℕ) : ℕ :=
  if i < k then m + 2 * k - 1 - i
  else if i < k + m then g (i - k) + k
  else if i < m + 2 * k then m + 2 * k - 1 - i
  else i

/-- The inside of `k` nested outer arcs. -/
def stripF (k m : ℕ) (f : ℕ → ℕ) (i : ℕ) : ℕ := if i < m then f (i + k) - k else i

section Wrap

variable {k m : ℕ} {g : ℕ → ℕ}

theorem wrapF_of_lt {t : ℕ} (ht : t < k) : wrapF k m g t = m + 2 * k - 1 - t := by
  simp only [wrapF, ht, ite_true]

theorem wrapF_add {i : ℕ} (hi : i < m) : wrapF k m g (i + k) = g i + k := by
  simp only [wrapF, show ¬ i + k < k by omega, show i + k < k + m by omega, ite_true, ite_false,
    Nat.add_sub_cancel]

theorem wrapF_of_ge {i : ℕ} (hi : k + m ≤ i) (hi' : i < m + 2 * k) :
    wrapF k m g i = m + 2 * k - 1 - i := by
  simp only [wrapF, show ¬ i < k by omega, show ¬ i < k + m by omega, hi', ite_true, ite_false]

theorem wrapF_of_mid {i : ℕ} (hi : k ≤ i) (hi' : i < k + m) : wrapF k m g i = g (i - k) + k := by
  have := wrapF_add (k := k) (m := m) (g := g) (i := i - k) (by omega)
  rwa [Nat.sub_add_cancel hi] at this

theorem isInvOn_wrapF (hg : IsInvOn m g) : IsInvOn (m + 2 * k) (wrapF k m g) where
  lt i hi := by
    by_cases h1 : i < k
    · rw [wrapF_of_lt h1]; omega
    · by_cases h2 : i < k + m
      · rw [wrapF_of_mid (by omega) h2]; have := hg.lt (i - k) (by omega); omega
      · rw [wrapF_of_ge (by omega) hi]; omega
  inv i hi := by
    by_cases h1 : i < k
    · rw [wrapF_of_lt h1, wrapF_of_ge (by omega) (by omega)]; omega
    · by_cases h2 : i < k + m
      · have := hg.lt (i - k) (by omega)
        rw [wrapF_of_mid (by omega) h2, wrapF_add this, hg.inv _ (by omega)]
        omega
      · rw [wrapF_of_ge (by omega) hi, wrapF_of_lt (by omega)]; omega
  fix i hi := by
    simp only [wrapF, show ¬ i < k by omega, show ¬ i < k + m by omega,
      show ¬ i < m + 2 * k by omega, ite_false]

theorem stripF_wrapF (hg : IsInvOn m g) : stripF k m (wrapF k m g) = g := by
  funext i
  unfold stripF
  by_cases hi : i < m
  · rw [ite_eq_left hi, wrapF_add hi, Nat.add_sub_cancel]
  · rw [ite_eq_right hi]; exact (hg.fix i (by omega)).symm

theorem wrap_closed {f : ℕ → ℕ} (hf : IsInvOn (m + 2 * k) f)
    (hw : ∀ t < k, f t = m + 2 * k - 1 - t) {i : ℕ} (hi : k ≤ i) (hi' : i < k + m) :
    k ≤ f i ∧ f i < k + m := by
  have hfi := hf.lt i (by omega)
  constructor
  · by_contra hlt
    push Not at hlt
    have := hw _ hlt
    rw [hf.inv i (by omega)] at this
    omega
  · by_contra hlt
    push Not at hlt
    have h2 := hw (m + 2 * k - 1 - f i) (by omega)
    rw [show m + 2 * k - 1 - (m + 2 * k - 1 - f i) = f i by omega] at h2
    have h3 := hf.inv i (by omega)
    have h4 := hf.inv (m + 2 * k - 1 - f i) (by omega)
    rw [h2, h3] at h4
    omega

theorem isInvOn_stripF {f : ℕ → ℕ} (hf : IsInvOn (m + 2 * k) f)
    (hw : ∀ t < k, f t = m + 2 * k - 1 - t) : IsInvOn m (stripF k m f) where
  lt i hi := by
    simp only [stripF, hi, ite_true]
    have := wrap_closed hf hw (i := i + k) (by omega) (by omega)
    omega
  inv i hi := by
    have h1 := wrap_closed hf hw (i := i + k) (by omega) (by omega)
    simp only [stripF, hi, ite_true]
    rw [ite_eq_left (by omega), Nat.sub_add_cancel h1.1, hf.inv _ (by omega)]
    omega
  fix i hi := by simp only [stripF, show ¬ i < m by omega, ite_false]

theorem wrapF_stripF {f : ℕ → ℕ} (hf : IsInvOn (m + 2 * k) f)
    (hw : ∀ t < k, f t = m + 2 * k - 1 - t) : wrapF k m (stripF k m f) = f := by
  funext i
  by_cases h1 : i < k
  · rw [wrapF_of_lt h1, hw i h1]
  · by_cases h2 : i < k + m
    · rw [wrapF_of_mid (by omega) h2]
      have := wrap_closed hf hw (i := i) (by omega) h2
      simp only [stripF, show i - k < m by omega, ite_true, Nat.sub_add_cancel (by omega : k ≤ i)]
      omega
    · by_cases h3 : i < m + 2 * k
      · rw [wrapF_of_ge (by omega) h3]
        have h4 := hw (m + 2 * k - 1 - i) (by omega)
        have h5 := hf.inv (m + 2 * k - 1 - i) (by omega)
        rw [h4, show m + 2 * k - 1 - (m + 2 * k - 1 - i) = i by omega] at h5
        omega
      · simp only [wrapF, h1, h2, h3, ite_false]
        exact (hf.fix i (by omega)).symm

theorem NC_wrapF (hg : IsInvOn m g) : NC (m + 2 * k) (wrapF k m g) ↔ NC m g := by
  unfold NC
  constructor
  · rintro hf ⟨p, q, c, d, hpq, hqc, hcd, hd, hpc, hqd⟩
    apply hf
    refine ⟨p + k, q + k, c + k, d + k, by omega, by omega, by omega, by omega, ?_, ?_⟩
    · rw [wrapF_add (by omega), hpc]
    · rw [wrapF_add (by omega), hqd]
  · rintro hng ⟨p, q, c, d, hpq, hqc, hcd, hd, hpc, hqd⟩
    -- an arc meeting a wrapper vertex is a wrapper arc, which crosses nothing
    by_cases hp : p < k
    · rw [wrapF_of_lt hp] at hpc
      by_cases hq : q < k
      · rw [wrapF_of_lt hq] at hqd; omega
      · by_cases hq' : q < k + m
        · rw [wrapF_of_mid (by omega) hq'] at hqd
          have := hg.lt (q - k) (by omega); omega
        · rw [wrapF_of_ge (by omega) (by omega)] at hqd; omega
    · by_cases hp' : p < k + m
      · rw [wrapF_of_mid (by omega) hp'] at hpc
        have hgp := hg.lt (p - k) (by omega)
        by_cases hq' : q < k + m
        · rw [wrapF_of_mid (by omega) hq'] at hqd
          have hgq := hg.lt (q - k) (by omega)
          exact hng ⟨p - k, q - k, c - k, d - k, by omega, by omega, by omega, by omega,
            by omega, by omega⟩
        · omega
      · rw [wrapF_of_ge (by omega) (by omega)] at hpc; omega

theorem MinArc_wrapF (lam : ℕ) (hk : 1 ≤ k) :
    MinArc lam (m + 2 * k) (wrapF k m g) ↔ MinArc lam m g ∧ lam ≤ m + 1 := by
  unfold MinArc
  constructor
  · intro hf
    refine ⟨fun i hi hlt => ?_, ?_⟩
    · have := hf (i + k) (by omega) (by rw [wrapF_add hi]; omega)
      rw [wrapF_add hi] at this
      omega
    · have := hf (k - 1) (by omega) (by rw [wrapF_of_lt (by omega)]; omega)
      rw [wrapF_of_lt (by omega)] at this
      omega
  · rintro ⟨h1, h2⟩ i hi hlt
    by_cases hik : i < k
    · rw [wrapF_of_lt hik]; omega
    · by_cases hik' : i < k + m
      · rw [wrapF_of_mid (by omega) hik'] at hlt ⊢
        have := h1 (i - k) (by omega) (by omega)
        omega
      · rw [wrapF_of_ge (by omega) hi] at hlt; omega

/-- Minimum stack length, except possibly at the arc `(0, m - 1)`. -/
def MinStack' (r m : ℕ) (g : ℕ → ℕ) : Prop :=
  ∀ i < m, i < g i → ¬ (1 ≤ i ∧ ArcAt m g (i - 1) (g i + 1)) → ¬ (i = 0 ∧ g 0 = m - 1) →
    ∀ t < r, ArcAt m g (i + t) (g i - t)

theorem ArcAt_wrapF (hg : IsInvOn m g) {i j : ℕ} (hi : i < m) :
    ArcAt (m + 2 * k) (wrapF k m g) (i + k) (j + k) ↔ ArcAt m g i j := by
  unfold ArcAt
  rw [wrapF_add hi]
  have := hg.lt i hi
  constructor
  · rintro ⟨h1, h2, h3⟩; exact ⟨by omega, by omega, by omega⟩
  · rintro ⟨h1, h2, h3⟩; exact ⟨by omega, by omega, by omega⟩

theorem MinStack_wrapF (r : ℕ) (hk : 1 ≤ k) (hg : IsInvOn m g) :
    MinStack r (m + 2 * k) (wrapF k m g) ↔
      (∀ t < r, ArcAt (m + 2 * k) (wrapF k m g) t (m + 2 * k - 1 - t)) ∧ MinStack' r m g := by
  unfold MinStack MinStack'
  constructor
  · intro hf
    refine ⟨fun t ht => ?_, fun i hi hlt hno hno' t ht => ?_⟩
    · have := hf 0 (by omega) (by rw [wrapF_of_lt (by omega)]; omega) (by omega) t ht
      rw [wrapF_of_lt (by omega)] at this
      simpa only [zero_add, Nat.sub_zero] using this
    · have hgi := hg.lt i hi
      have key := hf (i + k) (by omega) (by rw [wrapF_add hi]; omega) (by
        rw [wrapF_add hi]
        rintro ⟨-, h2⟩
        rcases Nat.eq_zero_or_pos i with rfl | hi0
        · have h3 := h2.2.2
          rw [wrapF_of_lt (by omega)] at h3
          apply hno'
          exact ⟨rfl, by omega⟩
        · apply hno
          refine ⟨hi0, ?_⟩
          have := (ArcAt_wrapF (k := k) (m := m) (g := g) hg (i := i - 1) (j := g i + 1)
            (by omega)).mp (by
              rw [show i - 1 + k = i + k - 1 by omega, show g i + 1 + k = g i + k + 1 by omega]
              exact h2)
          exact this) t ht
      rw [wrapF_add hi] at key
      have hkey := key.1
      have := (ArcAt_wrapF (k := k) (m := m) (g := g) hg (i := i + t) (j := g i - t)
        (by omega)).mp (by
          rw [show i + t + k = i + k + t by omega, show g i - t + k = g i + k - t by omega]
          exact key)
      exact this
  · rintro ⟨h1, h2⟩ i hi hlt hno t ht
    by_cases hik : i < k
    · rcases Nat.eq_zero_or_pos i with rfl | hi0
      · rw [wrapF_of_lt (by omega)]
        simpa only [zero_add, Nat.sub_zero] using h1 t ht
      · exfalso
        apply hno
        refine ⟨hi0, ?_⟩
        unfold ArcAt
        rw [wrapF_of_lt hik, wrapF_of_lt (by omega)]
        omega
    · by_cases hik' : i < k + m
      · have hgi := hg.lt (i - k) (by omega)
        rw [wrapF_of_mid (by omega) hik'] at hlt hno ⊢
        have key := h2 (i - k) (by omega) (by omega) (by
          rintro ⟨h3, h4⟩
          apply hno
          refine ⟨by omega, ?_⟩
          have := (ArcAt_wrapF (k := k) (m := m) (g := g) hg (i := i - k - 1)
            (j := g (i - k) + 1) (by omega)).mpr h4
          rwa [show i - k - 1 + k = i - 1 by omega,
            show g (i - k) + 1 + k = g (i - k) + k + 1 by omega] at this) (by
          rintro ⟨h3, h4⟩
          apply hno
          refine ⟨by omega, ?_⟩
          unfold ArcAt
          rw [wrapF_of_lt (by omega), h3]
          omega) t ht
        have hkey := key.1
        have := (ArcAt_wrapF (k := k) (m := m) (g := g) hg (i := i - k + t) (j := g (i - k) - t)
          (by omega)).mpr key
        rwa [show i - k + t + k = i + t by omega,
          show g (i - k) - t + k = g (i - k) + k - t by omega] at this
      · rw [wrapF_of_ge (by omega) hi] at hlt; omega

theorem MinStack_iff_MinStack' (r : ℕ) :
    MinStack r m g ↔ MinStack' r m g ∧
      (2 ≤ m → g 0 = m - 1 → ∀ t < r, ArcAt m g t (m - 1 - t)) := by
  unfold MinStack MinStack'
  constructor
  · intro hf
    refine ⟨fun i hi hlt hno _ => hf i hi hlt hno, fun hm h0 t ht => ?_⟩
    have := hf 0 (by omega) (by omega) (by omega) t ht
    rw [h0] at this
    simpa only [zero_add] using this
  · rintro ⟨h1, h2⟩ i hi hlt hno t ht
    by_cases hc : i = 0 ∧ g 0 = m - 1
    · obtain ⟨rfl, h0⟩ := hc
      rw [h0]
      simpa only [zero_add] using h2 (by omega) h0 t ht
    · exact h1 i hi hlt hno hc t ht

theorem AC_wrapF : AC (m + 2 * k) (wrapF k m g) = AC m g + k := by
  unfold AC
  simp only [card_filter]
  rw [show m + 2 * k = k + (m + k) by omega, sum_range_add, sum_range_add]
  have h1 : ∑ x ∈ range k, (if x < wrapF k m g x then 1 else 0) = k := by
    rw [sum_congr rfl fun x hx => by
      rw [wrapF_of_lt (mem_range.mp hx), ite_eq_left (by have := mem_range.mp hx; omega)]]
    simp
  have h2 : ∑ x ∈ range m, (if k + x < wrapF k m g (k + x) then 1 else 0) =
      ∑ x ∈ range m, if x < g x then 1 else 0 := by
    apply sum_congr rfl
    intro x hx
    rw [add_comm k x, wrapF_add (mem_range.mp hx)]
    simp only [add_lt_add_iff_right]
  have h3 : ∑ x ∈ range k, (if k + (m + x) < wrapF k m g (k + (m + x)) then 1 else 0) = 0 := by
    apply sum_eq_zero
    intro x hx
    rw [wrapF_of_ge (by omega) (by have := mem_range.mp hx; omega),
      ite_eq_right (by have := mem_range.mp hx; omega)]
  rw [h1, h2, h3]
  omega

end Wrap

/-! ### Total versions of the restrictions -/

/-- The restriction to `{0, …, a - 1}`, with vertices paired outside made unpaired. -/
def leftS (a : ℕ) (f : ℕ → ℕ) (i : ℕ) : ℕ := if i < a ∧ f i < a then f i else i

/-- The inside of `{a, …, a + b - 1}`, shifted down, with vertices paired outside made unpaired. -/
def rightS (a b : ℕ) (f : ℕ → ℕ) (i : ℕ) : ℕ :=
  if i < b ∧ a ≤ f (i + a) ∧ f (i + a) < a + b then f (i + a) - a else i

theorem isInvOn_leftS {a n : ℕ} {f : ℕ → ℕ} (hf : IsInvOn n f) (han : a ≤ n) :
    IsInvOn a (leftS a f) where
  lt i hi := by
    unfold leftS
    split_ifs with h
    · exact h.2
    · exact hi
  inv i hi := by
    unfold leftS
    by_cases h : i < a ∧ f i < a
    · rw [ite_eq_left h, ite_eq_left ⟨h.2, by rw [hf.inv i (by omega)]; exact h.1⟩,
        hf.inv i (by omega)]
    · rw [ite_eq_right h, ite_eq_right h]
  fix i hi := by
    unfold leftS
    rw [ite_eq_right (by omega)]

theorem isInvOn_rightS {a b n : ℕ} {f : ℕ → ℕ} (hf : IsInvOn n f) (habn : a + b ≤ n) :
    IsInvOn b (rightS a b f) where
  lt i hi := by
    unfold rightS
    split_ifs with h
    · omega
    · exact hi
  inv i hi := by
    unfold rightS
    by_cases h : i < b ∧ a ≤ f (i + a) ∧ f (i + a) < a + b
    · have e1 : f (i + a) - a + a = f (i + a) := Nat.sub_add_cancel h.2.1
      have e2 : f (f (i + a)) = i + a := hf.inv _ (by omega)
      rw [ite_eq_left h, ite_eq_left ⟨by omega, by rw [e1, e2]; omega, by rw [e1, e2]; omega⟩,
        e1, e2]
      omega
    · rw [ite_eq_right h, ite_eq_right h]
  fix i hi := by
    unfold rightS
    rw [ite_eq_right (by omega)]

theorem leftS_eq_leftF {a : ℕ} {f : ℕ → ℕ} (hclosed : ∀ i < a, f i < a) :
    leftS a f = leftF a f := by
  funext i
  unfold leftS leftF
  by_cases hi : i < a
  · rw [ite_eq_left ⟨hi, hclosed i hi⟩, ite_eq_left hi]
  · rw [ite_eq_right (by tauto), ite_eq_right hi]

theorem rightS_eq_rightF {a b : ℕ} {f : ℕ → ℕ} (hf : IsInvOn (a + b) f)
    (hclosed : ∀ i < a, f i < a) : rightS a b f = rightF a b f := by
  funext i
  unfold rightS rightF
  by_cases hi : i < b
  · have h1 := hf.lt (i + a) (by omega)
    have h2 : a ≤ f (i + a) := by
      by_contra hlt
      push Not at hlt
      have := hclosed _ hlt
      rw [hf.inv _ (by omega)] at this
      omega
    rw [ite_eq_left ⟨hi, h2, h1⟩, ite_eq_left hi]
  · rw [ite_eq_right (by tauto), ite_eq_right hi]

/-- The inside of `k` nested outer arcs, with vertices paired outside made unpaired. -/
def stripS (k m : ℕ) (f : ℕ → ℕ) (i : ℕ) : ℕ :=
  if i < m ∧ k ≤ f (i + k) ∧ f (i + k) < k + m then f (i + k) - k else i

theorem isInvOn_stripS {k m n : ℕ} {f : ℕ → ℕ} (hf : IsInvOn n f) (hkmn : k + m ≤ n) :
    IsInvOn m (stripS k m f) := by
  have := isInvOn_rightS (a := k) (b := m) hf hkmn
  exact this

theorem stripS_eq_stripF {k m : ℕ} {f : ℕ → ℕ} (hf : IsInvOn (m + 2 * k) f)
    (hw : ∀ t < k, f t = m + 2 * k - 1 - t) : stripS k m f = stripF k m f := by
  funext i
  unfold stripS stripF
  by_cases hi : i < m
  · have := wrap_closed hf hw (i := i + k) (by omega) (by omega)
    rw [ite_eq_left ⟨hi, this.1, this.2⟩, ite_eq_left hi]
  · rw [ite_eq_right (by tauto), ite_eq_right hi]

open Classical in
/-- Good diagrams on `n` vertices with `l` arcs. -/
noncomputable def SD (lam r n l : ℕ) : Finset (PartialChordDiagram n) :=
  univ.filter fun σ => Good lam r n (phi σ) ∧ AC n (phi σ) = l

open Classical in
/-- Irreducible good diagrams on `a ≥ 1` vertices with `l` arcs: `0` is unpaired (`a = 1`) or
paired with `a - 1`. -/
noncomputable def SI (lam r a l : ℕ) : Finset (PartialChordDiagram a) :=
  univ.filter fun σ => 1 ≤ a ∧ Good lam r a (phi σ) ∧ AC a (phi σ) = l ∧ phi σ 0 = a - 1

theorem good_concatF_iff {lam r a b : ℕ} {g h : ℕ → ℕ} (hg : IsInvOn a g) (hh : IsInvOn b h) :
    Good lam r (a + b) (concatF a b g h) ↔ Good lam r a g ∧ Good lam r b h := by
  unfold Good
  rw [NC_concatF hg, MinArc_concatF, MinStack_concatF r hg hh]
  tauto

open Classical in
theorem card_fiber_concat (lam r a b l l₁ : ℕ) (ha : 1 ≤ a) (hl : l₁ ≤ l) :
    #((SD lam r (a + b) l).filter fun σ => phi σ 0 = a - 1 ∧ AC a (leftS a (phi σ)) = l₁) =
      #(SI lam r a l₁) * #(SD lam r b (l - l₁)) := by
  rw [← card_product]
  refine card_nbij'
    (fun σ => (ofFun a (leftS a (phi σ)) (isInvOn_leftS (phi_isInvOn σ) (by omega)),
      ofFun b (rightS a b (phi σ)) (isInvOn_rightS (phi_isInvOn σ) le_rfl)))
    (fun p => ofFun (a + b) (concatF a b (phi p.1) (phi p.2))
      (isInvOn_concatF (phi_isInvOn p.1) (phi_isInvOn p.2))) ?_ ?_ ?_ ?_
  · intro σ hσ
    rw [mem_coe] at hσ ⊢
    simp only [SD, mem_filter, mem_univ, true_and] at hσ
    obtain ⟨⟨hgood, hac⟩, h0, hl₁⟩ := hσ
    have hf := phi_isInvOn σ
    have hclosed : ∀ i < a, phi σ i < a := by
      have := closed_of_NC hf hgood.1 (by omega)
      rwa [h0, Nat.sub_add_cancel ha] at this
    have hL := leftS_eq_leftF hclosed
    have hR := rightS_eq_rightF hf hclosed
    have hcat := concatF_leftF_rightF hf hclosed
    have hgL := isInvOn_leftF hf (by omega) hclosed
    have hgR := isInvOn_rightF hf hclosed
    rw [← hcat, good_concatF_iff hgL hgR] at hgood
    rw [← hcat, AC_concatF] at hac
    rw [mem_product]
    simp only [SI, SD, mem_filter, mem_univ, true_and, phi_ofFun]
    rw [hL, hR]
    rw [hL] at hl₁
    refine ⟨⟨ha, hgood.1, hl₁, ?_⟩, hgood.2, by omega⟩
    simp only [leftF, show 0 < a by omega, ite_true]
    exact h0
  · rintro ⟨c, g⟩ hp
    rw [mem_coe, mem_product] at hp
    rw [mem_coe]
    simp only [SI, SD, mem_filter, mem_univ, true_and] at hp
    obtain ⟨⟨-, hgc, hacc, h0c⟩, hgg, hacg⟩ := hp
    have hc := phi_isInvOn c
    have hg := phi_isInvOn g
    have hclosed : ∀ i < a, concatF a b (phi c) (phi g) i < a := fun i hi => by
      rw [concatF_of_lt hi]; exact hc.lt i hi
    simp only [SD, mem_filter, mem_univ, true_and, phi_ofFun]
    refine ⟨⟨(good_concatF_iff hc hg).mpr ⟨hgc, hgg⟩, by rw [AC_concatF, hacc, hacg]; omega⟩, ?_,
      ?_⟩
    · rw [concatF_of_lt (by omega)]; exact h0c
    · rw [leftS_eq_leftF hclosed, leftF_concatF hc, hacc]
  · intro σ hσ
    rw [mem_coe] at hσ
    simp only [SD, mem_filter, mem_univ, true_and] at hσ
    obtain ⟨⟨hgood, -⟩, h0, -⟩ := hσ
    have hf := phi_isInvOn σ
    have hclosed : ∀ i < a, phi σ i < a := by
      have := closed_of_NC hf hgood.1 (by omega)
      rwa [h0, Nat.sub_add_cancel ha] at this
    apply phi_injective
    simp only [phi_ofFun]
    rw [leftS_eq_leftF hclosed, rightS_eq_rightF hf hclosed]
    exact concatF_leftF_rightF hf hclosed
  · rintro ⟨c, g⟩ -
    have hc := phi_isInvOn c
    have hg := phi_isInvOn g
    have hclosed : ∀ i < a, concatF a b (phi c) (phi g) i < a := fun i hi => by
      rw [concatF_of_lt hi]; exact hc.lt i hi
    have hcat := isInvOn_concatF hc hg
    ext1
    · apply phi_injective
      simp only [phi_ofFun]
      rw [leftS_eq_leftF hclosed, leftF_concatF hc]
    · apply phi_injective
      simp only [phi_ofFun]
      rw [rightS_eq_rightF hcat hclosed, rightF_concatF hg]

/-- Closed: `0` is paired with `n - 1`. -/
def Closed (n : ℕ) (f : ℕ → ℕ) : Prop := 2 ≤ n ∧ f 0 = n - 1

open Classical in
/-- Closed good diagrams. -/
noncomputable def SC (lam r n l : ℕ) : Finset (PartialChordDiagram n) :=
  univ.filter fun σ => Good lam r n (phi σ) ∧ AC n (phi σ) = l ∧ Closed n (phi σ)

open Classical in
/-- Open good diagrams. -/
noncomputable def SO (lam r n l : ℕ) : Finset (PartialChordDiagram n) :=
  univ.filter fun σ => Good lam r n (phi σ) ∧ AC n (phi σ) = l ∧ ¬ Closed n (phi σ)

/-- A closed good diagram starts with a stack of at least `r` arcs. -/
theorem stack_of_closed {lam r n : ℕ} {f : ℕ → ℕ} (hgood : Good lam r n f)
    (hc : Closed n f) : ∀ t < r, ArcAt n f t (n - 1 - t) := by
  intro t ht
  obtain ⟨hc1, hc2⟩ := hc
  have := hgood.2.2 0 (by omega) (by rw [hc2]; omega) (fun h => absurd h.1 (by omega)) t ht
  rw [hc2] at this
  simpa only [zero_add] using this

theorem AC_ge_of_stack {n r : ℕ} {f : ℕ → ℕ} (h : ∀ t < r, ArcAt n f t (n - 1 - t)) :
    r ≤ AC n f := by
  unfold AC
  calc r = #(range r) := (card_range r).symm
    _ ≤ _ := card_le_card fun t ht => by
      have := h t (mem_range.mp ht)
      unfold ArcAt at this
      simp only [mem_filter, mem_range]
      exact ⟨by omega, by rw [this.2.2]; exact this.1⟩

theorem two_mul_le_of_stack {n r : ℕ} {f : ℕ → ℕ} (hr : 1 ≤ r)
    (h : ∀ t < r, ArcAt n f t (n - 1 - t)) : 2 * r ≤ n := by
  have := h (r - 1) (by omega)
  unfold ArcAt at this
  omega

theorem good_wrapF_iff {lam r k m : ℕ} {g : ℕ → ℕ} (hk : 1 ≤ k) (hg : IsInvOn m g) :
    Good lam r (m + 2 * k) (wrapF k m g) ↔
      NC m g ∧ (MinArc lam m g ∧ lam ≤ m + 1) ∧
        (∀ t < r, ArcAt (m + 2 * k) (wrapF k m g) t (m + 2 * k - 1 - t)) ∧ MinStack' r m g := by
  unfold Good
  rw [NC_wrapF hg, MinArc_wrapF lam hk, MinStack_wrapF r hk hg]

open Classical in
/-- Removing the outermost arc of a stack of more than `r` arcs. -/
theorem card_closed_long (lam r m l : ℕ) (hr : 1 ≤ r) (hl : 1 ≤ l) :
    #((SC lam r (m + 2 * 1) l).filter fun σ =>
        ArcAt (m + 2 * 1) (phi σ) r (m + 2 * 1 - 1 - r)) = #(SC lam r m (l - 1)) := by
  refine card_nbij' (fun σ => ofFun m (stripS 1 m (phi σ)) (isInvOn_stripS (phi_isInvOn σ)
      (by omega)))
    (fun τ => ofFun (m + 2 * 1) (wrapF 1 m (phi τ)) (isInvOn_wrapF (phi_isInvOn τ))) ?_ ?_ ?_ ?_
  · intro σ hσ
    rw [mem_coe] at hσ ⊢
    simp only [SC, mem_filter, mem_univ, true_and] at hσ
    obtain ⟨⟨hgood, hac, hc⟩, harc⟩ := hσ
    have hf := phi_isInvOn σ
    have hst := stack_of_closed hgood hc
    have hw : ∀ t < 1, phi σ t = m + 2 * 1 - 1 - t := fun t ht => by
      obtain rfl : t = 0 := by omega
      rw [hc.2]; omega
    have hS := stripS_eq_stripF hf hw
    have hW := wrapF_stripF hf hw
    have hg := isInvOn_stripF hf hw
    rw [← hW, good_wrapF_iff le_rfl hg] at hgood
    rw [← hW, AC_wrapF] at hac
    simp only [SC, mem_filter, mem_univ, true_and, phi_ofFun, hS]
    have harcs : ∀ t < r + 1, ArcAt (m + 2 * 1) (phi σ) t (m + 2 * 1 - 1 - t) := by
      intro t ht
      rcases Nat.lt_or_ge t r with h | h
      · exact hst t h
      · obtain rfl : t = r := by omega
        exact harc
    have hin : ∀ t < r, ArcAt m (stripF 1 m (phi σ)) t (m - 1 - t) := by
      intro t ht
      have h1 := harcs (t + 1) (by omega)
      rw [← hW] at h1
      have h2 := (ArcAt_wrapF (k := 1) (m := m) (g := stripF 1 m (phi σ)) hg (i := t)
        (j := m - 1 - t) (by unfold ArcAt at h1; omega)).mp (by
          rw [show m - 1 - t + 1 = m + 2 * 1 - 1 - (t + 1) by unfold ArcAt at h1; omega]
          exact h1)
      exact h2
    have hm : 2 ≤ m := by
      have := harc.1
      omega
    have hc' : Closed m (stripF 1 m (phi σ)) := by
      refine ⟨hm, ?_⟩
      have := (hin 0 (by omega)).2.2
      simpa using this
    refine ⟨⟨hgood.1, hgood.2.1.1, (MinStack_iff_MinStack' r).mpr ⟨hgood.2.2.2, fun _ _ => hin⟩⟩,
      by omega, hc'⟩
  · intro τ hτ
    rw [mem_coe] at hτ ⊢
    simp only [SC, mem_filter, mem_univ, true_and] at hτ
    obtain ⟨hgood, hac, hc⟩ := hτ
    have hg := phi_isInvOn τ
    have hst := stack_of_closed hgood hc
    have hMS := (MinStack_iff_MinStack' r).mp hgood.2.2
    obtain ⟨hc1, hc2⟩ := hc
    simp only [SC, mem_filter, mem_univ, true_and, phi_ofFun]
    have harc : ∀ t < r + 1, ArcAt (m + 2 * 1) (wrapF 1 m (phi τ)) t (m + 2 * 1 - 1 - t) := by
      intro t ht
      rcases Nat.eq_zero_or_pos t with rfl | ht0
      · unfold ArcAt
        rw [wrapF_of_lt (by omega)]
        omega
      · have h1 := hst (t - 1) (by omega)
        have := (ArcAt_wrapF (k := 1) (m := m) (g := phi τ) hg (i := t - 1)
          (j := m - 1 - (t - 1)) (by unfold ArcAt at h1; omega)).mpr h1
        rwa [show t - 1 + 1 = t by omega,
          show m - 1 - (t - 1) + 1 = m + 2 * 1 - 1 - t by unfold ArcAt at h1; omega] at this
    have hlam : lam ≤ m + 1 := by
      have := hgood.2.1 0 (by omega) (by rw [hc2]; omega)
      omega
    refine ⟨⟨(good_wrapF_iff le_rfl hg).mpr ⟨hgood.1, ⟨hgood.2.1, hlam⟩,
      fun t ht => harc t (by omega), hMS.1⟩, by rw [AC_wrapF, hac]; omega,
      by omega, by rw [wrapF_of_lt (by omega)]; omega⟩, harc r (by omega)⟩
  · intro σ hσ
    rw [mem_coe] at hσ
    simp only [SC, mem_filter, mem_univ, true_and] at hσ
    obtain ⟨⟨-, -, hc⟩, -⟩ := hσ
    have hf := phi_isInvOn σ
    have hw : ∀ t < 1, phi σ t = m + 2 * 1 - 1 - t := fun t ht => by
      obtain rfl : t = 0 := by omega
      rw [hc.2]; omega
    apply phi_injective
    simp only [phi_ofFun]
    rw [stripS_eq_stripF hf hw, wrapF_stripF hf hw]
  · intro τ _
    have hg := phi_isInvOn τ
    apply phi_injective
    simp only [phi_ofFun]
    rw [stripS_eq_stripF (isInvOn_wrapF hg) fun t ht => wrapF_of_lt ht, stripF_wrapF hg]

open Classical in
/-- Removing a stack of exactly `r` arcs. -/
theorem card_closed_short (lam r m l : ℕ) (hr : 1 ≤ r) (hl : r ≤ l) :
    #((SC lam r (m + 2 * r) l).filter fun σ =>
        ¬ ArcAt (m + 2 * r) (phi σ) r (m + 2 * r - 1 - r)) =
      #((SO lam r m (l - r)).filter fun _ => lam ≤ m + 1) := by
  refine card_nbij' (fun σ => ofFun m (stripS r m (phi σ)) (isInvOn_stripS (phi_isInvOn σ)
      (by omega)))
    (fun τ => ofFun (m + 2 * r) (wrapF r m (phi τ)) (isInvOn_wrapF (phi_isInvOn τ))) ?_ ?_ ?_ ?_
  · intro σ hσ
    rw [mem_coe] at hσ ⊢
    simp only [SC, mem_filter, mem_univ, true_and] at hσ
    obtain ⟨⟨hgood, hac, hc⟩, harc⟩ := hσ
    have hf := phi_isInvOn σ
    have hst := stack_of_closed hgood hc
    have hw : ∀ t < r, phi σ t = m + 2 * r - 1 - t := fun t ht => (hst t ht).2.2
    have hS := stripS_eq_stripF hf hw
    have hW := wrapF_stripF hf hw
    have hg := isInvOn_stripF hf hw
    rw [← hW, good_wrapF_iff hr hg] at hgood
    rw [← hW, AC_wrapF] at hac
    simp only [SO, mem_filter, mem_univ, true_and, phi_ofFun, hS]
    have hopen : ¬ Closed m (stripF r m (phi σ)) := by
      rintro ⟨hm, h0⟩
      apply harc
      have h1 := wrapF_add (k := r) (m := m) (g := stripF r m (phi σ)) (i := 0) (by omega)
      rw [zero_add] at h1
      rw [← hW]
      unfold ArcAt
      rw [h1, h0]
      omega
    refine ⟨⟨⟨hgood.1, hgood.2.1.1, (MinStack_iff_MinStack' r).mpr ⟨hgood.2.2.2,
      fun hm h0 => absurd ⟨hm, h0⟩ hopen⟩⟩, by omega, hopen⟩, hgood.2.1.2⟩
  · intro τ hτ
    rw [mem_coe] at hτ ⊢
    simp only [SO, mem_filter, mem_univ, true_and] at hτ
    obtain ⟨⟨hgood, hac, hopen⟩, hlam⟩ := hτ
    have hg := phi_isInvOn τ
    have hMS := (MinStack_iff_MinStack' r).mp hgood.2.2
    simp only [SC, mem_filter, mem_univ, true_and, phi_ofFun]
    refine ⟨⟨(good_wrapF_iff hr hg).mpr ⟨hgood.1, ⟨hgood.2.1, hlam⟩, fun t ht => ?_, hMS.1⟩,
      by rw [AC_wrapF, hac]; omega, by omega, by rw [wrapF_of_lt (by omega)]; omega⟩, ?_⟩
    · unfold ArcAt
      rw [wrapF_of_lt ht]
      omega
    · unfold ArcAt
      rintro ⟨h1, h2, h3⟩
      rcases Nat.eq_zero_or_pos m with hm | hm
      · omega
      · have h4 := wrapF_add (k := r) (m := m) (g := phi τ) (i := 0) hm
        rw [zero_add] at h4
        rw [h4] at h3
        apply hopen
        exact ⟨by omega, by omega⟩
  · intro σ hσ
    rw [mem_coe] at hσ
    simp only [SC, mem_filter, mem_univ, true_and] at hσ
    obtain ⟨⟨hgood, -, hc⟩, -⟩ := hσ
    have hf := phi_isInvOn σ
    have hw : ∀ t < r, phi σ t = m + 2 * r - 1 - t := fun t ht =>
      (stack_of_closed hgood hc t ht).2.2
    apply phi_injective
    simp only [phi_ofFun]
    rw [stripS_eq_stripF hf hw, wrapF_stripF hf hw]
  · intro τ _
    have hg := phi_isInvOn τ
    apply phi_injective
    simp only [phi_ofFun]
    rw [stripS_eq_stripF (isInvOn_wrapF hg) fun t ht => wrapF_of_lt ht, stripF_wrapF hg]

theorem card_SD_eq (lam r n l : ℕ) : #(SD lam r n l) = #(SC lam r n l) + #(SO lam r n l) := by
  classical
  unfold SD SC SO
  rw [← card_union_of_disjoint]
  · congr 1
    ext σ
    simp only [mem_filter, mem_univ, true_and, mem_union]
    tauto
  · rw [disjoint_filter]
    intro σ _ h1 h2
    exact h2.2.2 h1.2.2

theorem card_SI_eq (lam r a l : ℕ) :
    #(SI lam r a l) = (if a = 1 ∧ l = 0 then 1 else 0) + #(SC lam r a l) := by
  classical
  rcases Nat.lt_trichotomy a 1 with ha | rfl | ha
  · obtain rfl : a = 0 := by omega
    have h1 : SI lam r 0 l = ∅ := by
      unfold SI; rw [filter_eq_empty_iff]; intro σ _ h; omega
    have h2 : SC lam r 0 l = ∅ := by
      unfold SC; rw [filter_eq_empty_iff]; intro σ _ h; exact absurd h.2.2.1 (by omega)
    rw [h1, h2]
    simp
  · have h2 : SC lam r 1 l = ∅ := by
      unfold SC; rw [filter_eq_empty_iff]; intro σ _ h; exact absurd h.2.2.1 (by omega)
    rw [h2, card_empty, add_zero]
    have hσ : ∀ σ : PartialChordDiagram 1, phi σ = id := by
      intro σ
      funext i
      rcases Nat.lt_or_ge i 1 with hi | hi
      · obtain rfl : i = 0 := by omega
        have := phi_lt σ (i := 0) (by omega)
        simp only [id]
        omega
      · exact (phi_isInvOn σ).fix i hi
    have hgood : ∀ σ : PartialChordDiagram 1, Good lam r 1 (phi σ) := by
      intro σ
      rw [hσ]
      refine ⟨fun ⟨p, q, c, d, hpq, hqc, hcd, hd, hpc, _⟩ => ?_, fun i _ hi => ?_,
        fun i _ hi => ?_⟩
      · simp only [id] at hpc; omega
      · simp at hi
      · simp at hi
    have hac : ∀ σ : PartialChordDiagram 1, AC 1 (phi σ) = 0 := by
      intro σ
      rw [hσ]
      simp [AC]
    by_cases hl : l = 0
    · subst hl
      simp only [and_self, ite_true]
      unfold SI
      rw [filter_true_of_mem]
      · rw [card_univ]
        exact Fintype.card_eq_one_iff.mpr
          ⟨⟨1, by simp⟩, fun σ => Subtype.ext (Subsingleton.elim _ _)⟩
      · intro σ _
        exact ⟨le_rfl, hgood σ, hac σ, by rw [hσ]; rfl⟩
    · rw [ite_eq_right (by omega), card_eq_zero]
      unfold SI
      rw [filter_eq_empty_iff]
      intro σ _ h
      exact hl (by rw [← h.2.2.1, hac σ])
  · rw [ite_eq_right (by omega), zero_add]
    congr 1
    unfold SI SC Closed
    ext σ
    simp only [mem_filter, mem_univ, true_and]
    constructor
    · rintro ⟨-, h1, h2, h3⟩; exact ⟨h1, h2, by omega, h3⟩
    · rintro ⟨h1, h2, -, h3⟩; exact ⟨by omega, h1, h2, h3⟩

open Classical in
theorem card_fiber_concat' (lam r n a l l₁ : ℕ) (ha : a < n) (hl : l₁ ≤ l) :
    #((SD lam r n l).filter fun σ => phi σ 0 = a ∧ AC (a + 1) (leftS (a + 1) (phi σ)) = l₁) =
      #(SI lam r (a + 1) l₁) * #(SD lam r (n - (a + 1)) (l - l₁)) := by
  obtain ⟨b, rfl⟩ : ∃ b, n = (a + 1) + b := ⟨n - (a + 1), by omega⟩
  rw [show a + 1 + b - (a + 1) = b by omega, ← card_fiber_concat lam r (a + 1) b l l₁ (by omega) hl]
  rfl

/-- The first-vertex decomposition. -/
theorem card_SD_succ (lam r n l : ℕ) (hn : 1 ≤ n) :
    #(SD lam r n l) = ∑ a ∈ range n, ∑ l₁ ∈ range (l + 1),
      #(SI lam r (a + 1) l₁) * #(SD lam r (n - (a + 1)) (l - l₁)) := by
  classical
  rw [card_eq_sum_card_fiberwise (f := fun σ => phi σ 0) (t := range n)]
  · apply sum_congr rfl
    intro a ha
    rw [card_eq_sum_card_fiberwise (f := fun σ => AC (a + 1) (leftS (a + 1) (phi σ)))
      (t := range (l + 1))]
    · apply sum_congr rfl
      intro l₁ hl₁
      rw [filter_filter, card_fiber_concat' lam r n a l l₁ (mem_range.mp ha)
        (by have := mem_range.mp hl₁; omega)]
    · intro σ hσ
      rw [mem_coe, mem_filter] at hσ
      obtain ⟨hσ, h0⟩ := hσ
      simp only [SD, mem_filter, mem_univ, true_and] at hσ
      obtain ⟨hgood, hac⟩ := hσ
      have hf := phi_isInvOn σ
      have ha' := mem_range.mp ha
      have hclosed : ∀ i < a + 1, phi σ i < a + 1 := by
        have := closed_of_NC hf hgood.1 (by omega)
        rwa [h0] at this
      obtain ⟨b, rfl⟩ : ∃ b, n = (a + 1) + b := ⟨n - (a + 1), by omega⟩
      have hcat := concatF_leftF_rightF hf hclosed
      rw [← hcat, AC_concatF] at hac
      rw [mem_coe, mem_range]
      dsimp only
      rw [leftS_eq_leftF hclosed]
      omega
  · intro σ _
    rw [mem_coe, mem_range]
    exact phi_lt σ hn

/-- The decomposition of closed diagrams by their outer stack. -/
theorem card_SC_eq (lam r n l : ℕ) (hr : 1 ≤ r) :
    #(SC lam r n l) =
      (if 2 ≤ n ∧ 1 ≤ l then #(SC lam r (n - 2) (l - 1)) else 0) +
      (if 2 * r ≤ n ∧ r ≤ l ∧ lam ≤ n - 2 * r + 1 then #(SO lam r (n - 2 * r) (l - r)) else 0) := by
  classical
  rw [← card_filter_add_card_filter_not (s := SC lam r n l)
    (fun σ => ArcAt n (phi σ) r (n - 1 - r))]
  congr 1
  · split_ifs with h
    · obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 * 1 := ⟨n - 2, by omega⟩
      rw [show m + 2 * 1 - 2 = m by omega]
      exact card_closed_long lam r m l hr h.2
    · rw [card_eq_zero, filter_eq_empty_iff]
      intro σ hσ _
      simp only [SC, mem_filter, mem_univ, true_and] at hσ
      obtain ⟨hgood, hac, hc⟩ := hσ
      have := AC_ge_of_stack (stack_of_closed hgood hc)
      exact h ⟨hc.1, by omega⟩
  · split_ifs with h
    · obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 * r := ⟨n - 2 * r, by omega⟩
      rw [show m + 2 * r - 2 * r = m by omega, card_closed_short lam r m l hr h.2.1,
        filter_true_of_mem fun _ _ => by omega]
    · rw [card_eq_zero, filter_eq_empty_iff]
      intro σ hσ hno
      simp only [SC, mem_filter, mem_univ, true_and] at hσ
      obtain ⟨hgood, hac, hc⟩ := hσ
      have hst := stack_of_closed hgood hc
      have h1 := AC_ge_of_stack hst
      have h2 := two_mul_le_of_stack hr hst
      have h3 : lam ≤ n - 2 * r + 1 := by
        have ha1 := (hst (r - 1) (by omega))
        unfold ArcAt at ha1
        have ha2 := hgood.2.1 (r - 1) (by omega) (by omega)
        rw [ha1.2.2] at ha2
        omega
      exact h ⟨h2, by omega, h3⟩

theorem phi_one (n : ℕ) : phi (⟨1, by simp⟩ : PartialChordDiagram n) = id := by
  funext i
  by_cases hi : i < n
  · rw [phi_fin _ ⟨i, hi⟩]; rfl
  · simp only [phi, hi, dite_false, id]

/-- Below the minimum arc length, the only diagram is the one without arcs. -/
theorem card_SO_small (lam r n l : ℕ) (hn : n + 1 < lam) :
    #(SO lam r n l) = if l = 0 then 1 else 0 := by
  classical
  have hid : ∀ σ ∈ SO lam r n l, σ = ⟨1, by simp⟩ := by
    intro σ hσ
    simp only [SO, mem_filter, mem_univ, true_and] at hσ
    apply phi_injective
    rw [phi_one]
    funext i
    have hf := phi_isInvOn σ
    by_cases hi : i < n
    · by_contra hne
      have hne' : phi σ i ≠ i := hne
      rcases lt_or_gt_of_ne hne' with h | h
      · have := hσ.1.2.1 (phi σ i) (hf.lt i hi) (by rw [hf.inv i hi]; exact h)
        rw [hf.inv i hi] at this
        have := hf.lt i hi
        omega
      · have := hσ.1.2.1 i hi h
        have := hf.lt i hi
        omega
    · exact hf.fix i (by omega)
  have hmem : ∀ l, (⟨1, by simp⟩ : PartialChordDiagram n) ∈ SO lam r n l ↔ l = 0 := by
    intro l
    simp only [SO, mem_filter, mem_univ, true_and, phi_one]
    have hAC : AC n id = 0 := by simp [AC]
    rw [hAC]
    constructor
    · rintro ⟨-, h, -⟩; exact h.symm
    · rintro rfl
      refine ⟨⟨fun ⟨p, q, c, d, hpq, hqc, hcd, hd, hpc, hqd⟩ => by simp at hpc; omega,
        fun i _ hi => by simp at hi, fun i _ hi => by simp at hi⟩, rfl, ?_⟩
      rintro ⟨h1, h2⟩
      simp at h2
      omega
  split_ifs with hl
  · subst hl
    rw [card_eq_one]
    exact ⟨_, eq_singleton_iff_unique_mem.mpr ⟨(hmem 0).mpr rfl, hid⟩⟩
  · rw [card_eq_zero, eq_empty_iff_forall_notMem]
    intro σ hσ
    have := hid σ hσ
    subst this
    exact hl ((hmem l).mp hσ)

/-- The exponent `(a, b)`, that is `xᵃ yᵇ`. -/
noncomputable def ex (a b : ℕ) : Fin 2 →₀ ℕ := Finsupp.single 0 a + Finsupp.single 1 b

@[simp] theorem ex_zero (a b : ℕ) : ex a b 0 = a := by simp [ex]
@[simp] theorem ex_one (a b : ℕ) : ex a b 1 = b := by simp [ex]

theorem eq_ex (e : Fin 2 →₀ ℕ) : e = ex (e 0) (e 1) := by
  ext i
  fin_cases i <;> simp

theorem ex_le_iff (a b : ℕ) (e : Fin 2 →₀ ℕ) : ex a b ≤ e ↔ a ≤ e 0 ∧ b ≤ e 1 := by
  rw [Finsupp.le_def]
  constructor
  · intro h; exact ⟨by simpa using h 0, by simpa using h 1⟩
  · rintro ⟨h0, h1⟩ i
    fin_cases i <;> simpa

theorem sum_antidiagonal_fin2 (e : Fin 2 →₀ ℕ) (F : ℕ → ℕ → ℕ → ℕ → ℚ) :
    ∑ p ∈ antidiagonal e, F (p.1 0) (p.1 1) (p.2 0) (p.2 1) =
      ∑ a ∈ range (e 0 + 1), ∑ b ∈ range (e 1 + 1), F a b (e 0 - a) (e 1 - b) := by
  rw [← sum_product']
  refine sum_nbij' (fun p => (p.1 0, p.1 1)) (fun q => (ex q.1 q.2, e - ex q.1 q.2)) ?_ ?_ ?_ ?_ ?_
  · intro p hp
    rw [mem_antidiagonal] at hp
    rw [mem_product, mem_range, mem_range]
    have h0 := congrArg (· 0) hp
    have h1 := congrArg (· 1) hp
    simp only [Finsupp.coe_add, Pi.add_apply] at h0 h1
    omega
  · intro q hq
    rw [mem_product, mem_range, mem_range] at hq
    rw [mem_antidiagonal]
    exact add_tsub_cancel_of_le ((ex_le_iff _ _ _).mpr ⟨by omega, by omega⟩)
  · intro p hp
    rw [mem_antidiagonal] at hp
    ext1
    · exact (eq_ex p.1).symm
    · simp only
      rw [← eq_ex p.1, ← hp, add_tsub_cancel_left]
  · intro q _
    simp
  · intro p hp
    rw [mem_antidiagonal] at hp
    have h0 := congrArg (· 0) hp
    have h1 := congrArg (· 1) hp
    simp only [Finsupp.coe_add, Pi.add_apply] at h0 h1
    simp only
    rw [show p.2 0 = e 0 - p.1 0 by omega, show p.2 1 = e 1 - p.1 1 by omega]

/-- The series of a count. -/
noncomputable def ser (c : ℕ → ℕ → ℕ) : MvPowerSeries (Fin 2) ℚ := fun e => (c (e 0) (e 1) : ℚ)

theorem coeff_ser (c : ℕ → ℕ → ℕ) (e : Fin 2 →₀ ℕ) :
    MvPowerSeries.coeff e (ser c) = (c (e 0) (e 1) : ℚ) := rfl

theorem card_SD_zero (lam r l : ℕ) : #(SD lam r 0 l) = if l = 0 then 1 else 0 := by
  classical
  have hgood : ∀ σ : PartialChordDiagram 0, Good lam r 0 (phi σ) := fun σ =>
    ⟨fun ⟨_, _, _, _, _, _, _, hd, _⟩ => by omega, fun i hi => by omega, fun i hi => by omega⟩
  have hac : ∀ σ : PartialChordDiagram 0, AC 0 (phi σ) = 0 := fun σ => by simp [AC]
  split_ifs with hl
  · subst hl
    unfold SD
    rw [filter_true_of_mem fun σ _ => ⟨hgood σ, hac σ⟩, card_univ]
    exact Fintype.card_eq_one_iff.mpr ⟨⟨1, by simp⟩, fun σ => Subtype.ext (Subsingleton.elim _ _)⟩
  · rw [card_eq_zero]
    unfold SD
    rw [filter_eq_empty_iff]
    intro σ _ h
    exact hl (by rw [← h.2, hac σ])

theorem genFun_eq_ser (lam r : ℕ) : genFun 0 lam r = ser (fun n l => #(SD lam r n l)) := by
  ext e
  rw [coeff_genFun, coeff_ser, structureCount_zero_eq]
  rfl

theorem ser_D_eq (lam r : ℕ) :
    ser (fun n l => #(SD lam r n l)) =
      ser (fun n l => #(SC lam r n l)) + ser (fun n l => #(SO lam r n l)) := by
  ext e
  rw [map_add, coeff_ser, coeff_ser, coeff_ser, card_SD_eq]
  push_cast
  rfl

theorem ser_D_rec (lam r : ℕ) :
    ser (fun n l => #(SD lam r n l)) =
      1 + (MvPowerSeries.X 0 + ser (fun n l => #(SC lam r n l))) *
        ser (fun n l => #(SD lam r n l)) := by
  classical
  ext e
  rw [map_add, MvPowerSeries.coeff_one, MvPowerSeries.coeff_mul, coeff_ser]
  have hI : ∀ p : (Fin 2 →₀ ℕ) × (Fin 2 →₀ ℕ),
      MvPowerSeries.coeff p.1 (MvPowerSeries.X 0 + ser fun n l => #(SC lam r n l)) *
        MvPowerSeries.coeff p.2 (ser fun n l => #(SD lam r n l)) =
      (#(SI lam r (p.1 0) (p.1 1)) : ℚ) * (#(SD lam r (p.2 0) (p.2 1)) : ℚ) := by
    intro p
    rw [map_add, MvPowerSeries.coeff_X, coeff_ser, coeff_ser, card_SI_eq]
    congr 1
    push_cast
    congr 1
    have : (p.1 = Finsupp.single 0 1) ↔ (p.1 0 = 1 ∧ p.1 1 = 0) := by
      constructor
      · rintro h; rw [h]; simp
      · rintro ⟨h0, h1⟩
        rw [eq_ex p.1, h0, h1]
        simp [ex]
    by_cases h : p.1 0 = 1 ∧ p.1 1 = 0
    · rw [ite_eq_left (this.mpr h), ite_eq_left h]
    · rw [ite_eq_right (fun h' => h (this.mp h')), ite_eq_right h]
  rw [sum_congr rfl fun p _ => hI p]
  rw [sum_antidiagonal_fin2 e (fun a b c d => (#(SI lam r a b) : ℚ) * (#(SD lam r c d) : ℚ))]
  rcases Nat.eq_zero_or_pos (e 0) with h0 | h0
  · rw [h0]
    simp only [zero_add, range_one, sum_singleton]
    have hSI : ∀ b, #(SI lam r 0 b) = 0 := fun b => by
      rw [card_SI_eq]
      have : SC lam r 0 b = ∅ := by
        unfold SC; rw [filter_eq_empty_iff]; intro σ _ h; exact absurd h.2.2.1 (by omega)
      simp [this]
    simp only [hSI, Nat.cast_zero, zero_mul, sum_const_zero, add_zero]
    rw [card_SD_zero]
    have : e = 0 ↔ e 1 = 0 := by
      constructor
      · rintro rfl; rfl
      · intro h1; rw [eq_ex e, h0, h1]; simp [ex]
    by_cases h1 : e 1 = 0
    · rw [ite_eq_left h1, ite_eq_left (this.mpr h1)]; simp
    · rw [ite_eq_right h1, ite_eq_right (fun h => h1 (this.mp h))]; simp
  · have he : e ≠ 0 := fun h => by rw [h] at h0; simp at h0
    rw [ite_eq_right he, zero_add, sum_range_succ', card_SD_succ lam r (e 0) (e 1) h0]
    have hSI : ∀ b, #(SI lam r 0 b) = 0 := fun b => by
      rw [card_SI_eq]
      have : SC lam r 0 b = ∅ := by
        unfold SC; rw [filter_eq_empty_iff]; intro σ _ h; exact absurd h.2.2.1 (by omega)
      simp [this]
    simp only [hSI, Nat.cast_zero, zero_mul, sum_const_zero, add_zero]
    push_cast
    rfl

theorem coe_eq_ringHom (φ : MvPolynomial (Fin 2) ℚ) :
    (φ : MvPowerSeries (Fin 2) ℚ) = MvPolynomial.coeToMvPowerSeries.ringHom φ := rfl

theorem arcMonomial_pow_eq (r : ℕ) :
    ((arcMonomial ^ r : MvPolynomial (Fin 2) ℚ) : MvPowerSeries (Fin 2) ℚ) =
      MvPowerSeries.monomial (ex (2 * r) r) 1 := by
  have h1 : arcMonomial = MvPolynomial.monomial (ex 2 1) (1 : ℚ) := by
    rw [arcMonomial, MvPolynomial.X_pow_eq_monomial, MvPolynomial.X,
      MvPolynomial.monomial_mul_monomial, one_mul]
    rfl
  have hex : r • ex 2 1 = ex (2 * r) r := by
    ext i
    fin_cases i <;> simp [ex, mul_comm]
  rw [h1, MvPolynomial.monomial_pow, one_pow, MvPolynomial.coe_monomial, hex]

theorem sub_ex_zero (e : Fin 2 →₀ ℕ) (a b : ℕ) : (e - ex a b) 0 = e 0 - a := by
  rw [Finsupp.tsub_apply]
  simp [ex]

theorem sub_ex_one (e : Fin 2 →₀ ℕ) (a b : ℕ) : (e - ex a b) 1 = e 1 - b := by
  rw [Finsupp.tsub_apply]
  simp [ex]

theorem coeff_S (lam : ℕ) (e : Fin 2 →₀ ℕ) :
    MvPowerSeries.coeff e
        ((∑ i ∈ range (lam - 1), MvPolynomial.X 0 ^ i : MvPolynomial (Fin 2) ℚ) :
          MvPowerSeries (Fin 2) ℚ) =
      if e 1 = 0 ∧ e 0 < lam - 1 then 1 else 0 := by
  rw [MvPolynomial.coeff_coe, MvPolynomial.coeff_sum]
  simp only [MvPolynomial.X_pow_eq_monomial, MvPolynomial.coeff_monomial]
  by_cases h1 : e 1 = 0
  · have : ∀ i, (Finsupp.single (0 : Fin 2) i = e) ↔ (i = e 0) := by
      intro i
      constructor
      · rintro rfl; simp
      · rintro rfl; rw [eq_ex e, h1]; simp [ex]
    simp only [this, sum_ite_eq', mem_range, h1, true_and]
  · rw [sum_eq_zero, ite_eq_right (fun h => h1 h.1)]
    intro i _
    rw [ite_eq_right]
    rintro rfl
    simp at h1

theorem ser_P_rec (lam r : ℕ) (hr : 1 ≤ r) :
    ser (fun n l => #(SC lam r n l)) =
      ((arcMonomial : MvPolynomial (Fin 2) ℚ) : MvPowerSeries (Fin 2) ℚ) *
          ser (fun n l => #(SC lam r n l)) +
        ((arcMonomial ^ r : MvPolynomial (Fin 2) ℚ) : MvPowerSeries (Fin 2) ℚ) *
          (ser (fun n l => #(SO lam r n l)) -
            ((∑ i ∈ range (lam - 1), MvPolynomial.X 0 ^ i : MvPolynomial (Fin 2) ℚ) :
              MvPowerSeries (Fin 2) ℚ)) := by
  have hM : ((arcMonomial : MvPolynomial (Fin 2) ℚ) : MvPowerSeries (Fin 2) ℚ) =
      MvPowerSeries.monomial (ex 2 1) 1 := by
    have := arcMonomial_pow_eq 1
    rwa [pow_one] at this
  rw [hM, arcMonomial_pow_eq]
  ext e
  rw [map_add, MvPowerSeries.coeff_monomial_mul, MvPowerSeries.coeff_monomial_mul, coeff_ser,
    card_SC_eq lam r (e 0) (e 1) hr]
  push_cast
  congr 1
  · by_cases h : 2 ≤ e 0 ∧ 1 ≤ e 1
    · rw [ite_eq_left h, ite_eq_left ((ex_le_iff _ _ _).mpr h), one_mul, coeff_ser,
        sub_ex_zero, sub_ex_one]
    · rw [ite_eq_right h, ite_eq_right (fun h' => h ((ex_le_iff _ _ _).mp h'))]
  · by_cases h : 2 * r ≤ e 0 ∧ r ≤ e 1
    · rw [ite_eq_left ((ex_le_iff _ _ _).mpr h), one_mul, map_sub, coeff_ser, coeff_S]
      rw [sub_ex_zero, sub_ex_one]
      by_cases hl : lam ≤ e 0 - 2 * r + 1
      · rw [ite_eq_left ⟨h.1, h.2, hl⟩, ite_eq_right (by omega), sub_zero]
      · rw [ite_eq_right (by tauto), card_SO_small lam r (e 0 - 2 * r) (e 1 - r) (by omega)]
        by_cases h0 : e 1 - r = 0
        · rw [ite_eq_left h0, ite_eq_left ⟨h0, by omega⟩]; simp
        · rw [ite_eq_right h0, ite_eq_right (by tauto)]; simp
    · rw [ite_eq_right (fun h' => h ((ex_le_iff _ _ _).mp h')), ite_eq_right (by tauto)]

theorem functional_equation (lam r : ℕ) (hr : 1 ≤ r) :
    ((arcMonomial ^ r : MvPolynomial (Fin 2) ℚ) : MvPowerSeries (Fin 2) ℚ) * genFun 0 lam r ^ 2 -
        (polyB lam r : MvPowerSeries (Fin 2) ℚ) * genFun 0 lam r +
          (polyA r : MvPowerSeries (Fin 2) ℚ) = 0 := by
  have h1 := ser_D_eq lam r
  have h2 := ser_D_rec lam r
  have h3 := ser_P_rec lam r hr
  rw [genFun_eq_ser]
  set D := ser (fun n l => #(SD lam r n l))
  set P := ser (fun n l => #(SC lam r n l))
  set O := ser (fun n l => #(SO lam r n l))
  set M := ((arcMonomial : MvPolynomial (Fin 2) ℚ) : MvPowerSeries (Fin 2) ℚ)
  set S := ((∑ i ∈ range (lam - 1), MvPolynomial.X 0 ^ i : MvPolynomial (Fin 2) ℚ) :
    MvPowerSeries (Fin 2) ℚ)
  have hMr : ((arcMonomial ^ r : MvPolynomial (Fin 2) ℚ) : MvPowerSeries (Fin 2) ℚ) = M ^ r := by
    rw [coe_eq_ringHom, map_pow]; rfl
  have hA : (polyA r : MvPowerSeries (Fin 2) ℚ) = 1 - M + M ^ r := by
    rw [polyA, coe_eq_ringHom, map_add, map_sub, map_one, map_pow]; rfl
  have hB : (polyB lam r : MvPowerSeries (Fin 2) ℚ) =
      (1 - MvPowerSeries.X 0) * (1 - M + M ^ r) + M ^ r * S := by
    rw [polyB, coe_eq_ringHom, map_add, map_mul, map_mul, map_sub, map_one,
      show MvPolynomial.coeToMvPowerSeries.ringHom (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℚ) =
        MvPowerSeries.X 0 from MvPolynomial.coe_X 0, ← coe_eq_ringHom (polyA r), hA,
      ← coe_eq_ringHom (arcMonomial ^ r), hMr]
    rfl
  rw [hMr] at h3 ⊢
  rw [hA, hB]
  linear_combination (D * M ^ r) * h1 + (-(1 - M + M ^ r)) * h2 + (-D) * h3

end Domains.Biology.ComputationalBiology.TopologicalRNAStructures.GenusZero

namespace WantedExt.Biology.ComputationalBiology.TopologicalRNAStructuresWanted

open Domains.Biology.ComputationalBiology.TopologicalRNAStructures

-- The hypothesis `1 ≤ λ` is the source's and goes unused: for `λ = 0` the structures and the
-- polynomial `𝐁` are those of `λ = 1`.
/-- **Genus-0 functional equation** (Li–Reidys 2016, Theorem 5, equation (3)): for `λ ≥ 1` and
`r ≥ 1`, the genus-`0` generating function `𝐃_0 = genFun 0 λ r` satisfies
`(x²y)^r 𝐃_0² - 𝐁 𝐃_0 + 𝐀 = 0` in `ℚ⟦x, y⟧`.

Source: T. J. X. Li and C. M. Reidys, *Statistics of topological RNA structures*,
arXiv:1606.06956 (2016), Theorem 5, equation (3), attributed there to C. Barrett,
T. J. X. Li and C. M. Reidys, *RNA secondary structures having a compatible sequence of certain
nucleotide ratios*, J. Comput. Biol. (2016). -/
public theorem genFun_zero_functional_equation {lam r : ℕ} (_hlam : 1 ≤ lam)
    (hr : 1 ≤ r) :
    ((arcMonomial ^ r : MvPolynomial (Fin 2) ℚ) : MvPowerSeries (Fin 2) ℚ) * genFun 0 lam r ^ 2 -
        (polyB lam r : MvPowerSeries (Fin 2) ℚ) * genFun 0 lam r +
          (polyA r : MvPowerSeries (Fin 2) ℚ) = 0 :=
  GenusZero.functional_equation lam r hr

end WantedExt.Biology.ComputationalBiology.TopologicalRNAStructuresWanted

namespace Domains.Biology.ComputationalBiology.TopologicalRNAStructures.GenusZero

private theorem genus_delete_fixed_pos {k : ℕ} (s : PartialChordDiagram (k + 1 + 1))
    (p : Fin (k + 1 + 1)) (hp : s.1 p = p) : s.genus = (delete s p).genus := by
  have hb := cqc_boundary_delete s p (Or.inl hp)
  have hrot : finRotate _ (s.1 p) ≠ p := by rw [hp]; exact finRotate_ne_self p
  rw [ite_eq_right hrot, add_zero] at hb
  have ha := arcCount_delete s p
  rw [ite_eq_left hp,add_zero] at ha
  simp only [PartialChordDiagram.genus, PartialChordDiagram.boundaryCount_eq_cycleQuotientCount,
    PartialChordDiagram.boundaryPerm,hb,ha]

private theorem genus_delete_fixed {k : ℕ} (s : PartialChordDiagram (k + 1))
    (p : Fin (k + 1)) (hp : s.1 p = p) : s.genus = (delete s p).genus := by
  cases k with
  | zero =>
    have h₁ : s.genus = 0 := genus_eq_zero_iff s |>.mpr (fun ⟨a,b,_,_,hab,_⟩ => by
      have he : a = b := Fin.ext (by have h₁ := a.isLt; have h₂ := b.isLt; omega)
      exact hab.ne he)
    have h₂ : (delete s p).genus = 0 := (genus_eq_zero_iff _).mpr (fun ⟨a,_⟩ => a.elim0)
    rw [h₁,h₂]
  | succ k => exact genus_delete_fixed_pos s p hp

/-- An increasing relabeling preserves genus when all vertices outside its image are unpaired. -/
public theorem genus_eq_of_orderEmbedding {m n : ℕ} (e : Fin m ↪o Fin n)
    (s : PartialChordDiagram n) (t : PartialChordDiagram m)
    (he : ∀ i, s.1 (e i) = e (t.1 i)) (hf : ∀ j ∉ Set.range e, s.1 j = j) : s.genus = t.genus := by
  classical
  by_cases hsur : Function.Surjective e
  · have hn : m = n := by
      simpa using Fintype.card_congr (Equiv.ofBijective e ⟨e.injective,hsur⟩)
    subst n
    let u := OrderIso.ofSurjective e hsur
    have hu : u = OrderIso.refl _ := Subsingleton.elim ..
    have hid (i : Fin m) : e i = i := DFunLike.congr_fun hu i
    have ht : s = t := by
      apply Subtype.ext
      exact Equiv.ext fun i => by simpa only [hid] using he i
    rw [ht]
  · obtain ⟨p,hp⟩ : ∃ p, p ∉ Set.range e := by simpa [Function.Surjective] using hsur
    cases n with
    | zero => exact p.elim0
    | succ k =>
      have hm (i : Fin m) : e i ≠ p := fun h => hp ⟨i,h⟩
      let f := fun i => skip p (e i) (hm i)
      have hfe (i : Fin m) : p.succAbove (f i) = e i := succAbove_skip ..
      let g := OrderEmbedding.ofStrictMono f (fun i j hij =>
        Fin.succAbove_lt_succAbove_iff.mp (by rw [hfe,hfe]; exact e.strictMono hij))
      have hg (i : Fin m) : p.succAbove (g i) = e i := hfe i
      rw [genus_delete_fixed s p (hf _ hp)]
      apply genus_eq_of_orderEmbedding g
      · intro i
        refine Fin.succAbove_right_injective (p := p) ?_
        have hne : s.1 (p.succAbove (g i)) ≠ p := by rw [hg,he]; exact hm _
        rw [delete_apply,delFun_eq_of_ne s p _ hne,hg,hg,he]
      · intro j hj
        have hsj : p.succAbove j ∉ Set.range e := fun ⟨i,hi⟩ =>
          hj ⟨i, Fin.succAbove_right_injective ((hg i).trans hi)⟩
        have hf' := hf _ hsj
        have hne : s.val (p.succAbove j) ≠ p := by rw [hf']; exact Fin.succAbove_ne p j
        apply Fin.succAbove_right_injective
        rw [delete_apply,delFun_eq_of_ne s p _ hne,hf']
termination_by n

/-- A genus-zero diagram contains no two interleaved arcs on its linear backbone. -/
public theorem not_interleaved_of_genus_zero {n : ℕ} {s : PartialChordDiagram n} (h : s.genus = 0) :
    ¬ ∃ a b c d : Fin n, a < b ∧ b < c ∧ c < d ∧ s.1 a = c ∧ s.1 b = d :=
  (genus_eq_zero_iff s).mp h

end Domains.Biology.ComputationalBiology.TopologicalRNAStructures.GenusZero
