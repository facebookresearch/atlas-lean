/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Portions of this file are adapted from:

`FormalConjectures/ErdosProblems/1080.lean` (google-deepmind/formal-conjectures, commit
2dafb2979e91c272a3152c91e02491f2674f946f):
Copyright 2025 The Formal Conjectures Authors.
Licensed under the Apache License, Version 2.0 (https://www.apache.org/licenses/LICENSE-2.0).
Authors: The Formal Conjectures Authors.
-/

/-
# Erdős Problem 1080
-/
module

public import Mathlib.Algebra.Order.Floor.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Paths
public import Mathlib.Data.Fintype.Card
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Set.Card
import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.Tactic.LinearCombination

namespace MathlibExt.GraphTheory.ErdosProblem1080Wanted

@[expose] public section

/-! Source record `FC-ErdosProblem1080`, ported from FormalConjectures
`ErdosProblems/1080.lean` (`def IsBipartition`, `theorem erdos_1080`) and
checked against erdosproblems.com/1080. The historical positive proposition
is preserved as `mainPositive` (disproved); its negation is the unregistered
companion `disprovedMain`. Status: resolved false (De Caen–Székely;
formalized in Lean). -/

/-- `IsBipartition G X Y` means `X` and `Y` bipartition the vertices of `G`. -/
def IsBipartition {V : Type*} (G : SimpleGraph V) (X Y : Set V) : Prop :=
  Disjoint X Y ∧ X ∪ Y = Set.univ ∧ ∀ ⦃u v⦄, G.Adj u v → (u ∈ X ↔ v ∈ Y)

/-- The historical claim: bipartite graphs with `⌊n ^ (2/3)⌋` vertices on one
side and linearly many edges contain a `C₆` (disproved). -/
def mainPositive : Prop :=
  ∃ c > (0 : ℝ), ∀ (V : Type) [Fintype V] [Nonempty V] (G : SimpleGraph V) (X Y : Set V),
    IsBipartition G X Y → X.ncard = ⌊(Fintype.card V : ℝ) ^ (2 / 3 : ℝ)⌋₊ →
    G.edgeSet.ncard ≥ c * Fintype.card V →
      ∃ (v : V) (walk : G.Walk v v), walk.IsCycle ∧ walk.length = 6

/-- Its disproof (companion). -/
def disprovedMain : Prop := ¬ mainPositive

end

section Incidence

variable {I B T : Type} (f : I → B → T)

private def incidence : SimpleGraph ((I × T) ⊕ B) where
  Adj
    | .inl (i, x), .inr b | .inr b, .inl (i, x) => x = f i b
    | _, _ => False
  symm := ⟨by rintro (⟨i, x⟩ | b) (⟨j, y⟩ | c) <;> exact id⟩
  loopless := ⟨by rintro (⟨i, x⟩ | b) <;> exact id⟩

private lemma partition : IsBipartition (incidence f) (Set.range Sum.inl) (Set.range Sum.inr) := by
  refine ⟨Set.disjoint_left.mpr ?_, Set.eq_univ_of_forall ?_, ?_⟩
  · rintro _ ⟨x, rfl⟩ ⟨b, h⟩
    cases h
  · rintro (x | b) <;> simp
  · rintro (⟨i, x⟩ | b) (⟨j, y⟩ | c) h <;> simp [incidence] at *

private lemma count_edges [Fintype I] [Fintype B] [Finite T] :
    Fintype.card I * Fintype.card B ≤ (incidence f).edgeSet.ncard := by
  let e : I × B → Sym2 ((I × T) ⊕ B) := fun (i, b) ↦ s(.inl (i, f i b), .inr b)
  have he : Function.Injective e := by
    rintro ⟨i, b⟩ ⟨j, c⟩ h
    simp only [e, Sym2.eq_iff, Sum.inl.injEq, Sum.inr.injEq, Prod.mk.injEq,
      reduceCtorEq, and_false, or_false] at h
    exact Prod.ext h.1.1 h.2
  rw [← Fintype.card_prod, ← Nat.card_eq_fintype_card, ← Set.ncard_range_of_injective he]
  refine Set.ncard_le_ncard ?_
  rintro _ ⟨⟨i, b⟩, rfl⟩
  exact (SimpleGraph.mem_edgeSet _).mpr rfl

private def Rigid : Prop :=
  ∀ ⦃i j k : I⦄ ⦃a b c : B⦄, i ≠ j → i ≠ k →
    f i a = f i b → f j b = f j c → f k c = f k a → a = b

private lemma no_hexagon (hf : Rigid f) {u : I × T} {v₁ v₂ v₃ v₄ v₅ : (I × T) ⊕ B}
    (h₀₁ : (incidence f).Adj (.inl u) v₁) (h₁₂ : (incidence f).Adj v₁ v₂)
    (h₂₃ : (incidence f).Adj v₂ v₃) (h₃₄ : (incidence f).Adj v₃ v₄)
    (h₄₅ : (incidence f).Adj v₄ v₅) (h₅₀ : (incidence f).Adj v₅ (.inl u))
    (h₀₂ : .inl u ≠ v₂) (h₀₄ : .inl u ≠ v₄) (h₅₁ : v₅ ≠ v₁) : False := by
  obtain ⟨i, x⟩ := u
  rcases v₁ with _ | b
  · exact h₀₁
  rcases v₂ with ⟨j, y⟩ | _
  swap; · exact h₁₂
  rcases v₃ with _ | c
  · exact h₂₃
  rcases v₄ with ⟨k, z⟩ | _
  swap; · exact h₃₄
  rcases v₅ with _ | a
  · exact h₄₅
  simp only [incidence] at h₀₁ h₁₂ h₂₃ h₃₄ h₄₅ h₅₀
  have hij : i ≠ j := by rintro rfl; exact h₀₂ (by rw [h₀₁, h₁₂])
  have hik : i ≠ k := by rintro rfl; exact h₀₄ (by rw [h₅₀, h₄₅])
  exact h₅₁ (congrArg Sum.inr (hf hij hik (h₅₀.symm.trans h₀₁)
    (h₁₂.symm.trans h₂₃) (h₃₄.symm.trans h₄₅)))

private lemma no_six_cycle (hf : Rigid f) {v} (w : (incidence f).Walk v v)
    (hw : w.IsCycle) (hl : w.length = 6) : False := by
  have h₀₁ := w.adj_getVert_succ (i := 0) (by omega)
  have h₁₂ := w.adj_getVert_succ (i := 1) (by omega)
  have h₂₃ := w.adj_getVert_succ (i := 2) (by omega)
  have h₃₄ := w.adj_getVert_succ (i := 3) (by omega)
  have h₄₅ := w.adj_getVert_succ (i := 4) (by omega)
  have h₅₀ : (incidence f).Adj (w.getVert 5) (w.getVert 0) := by
    rw [w.getVert_zero]
    simpa only [show 5 + 1 = w.length from hl.symm, w.getVert_length] using
      w.adj_getVert_succ (i := 5) (by omega)
  have ne {i j : ℕ} (hi : i < 6) (hj : j < 6) (h : i ≠ j) : w.getVert i ≠ w.getVert j :=
    fun he ↦ h (hw.getVert_injOn' (by simp [hl]; omega) (by simp [hl]; omega) he)
  have h₀₂ := ne (i := 0) (j := 2) (by decide) (by decide) (by decide)
  have h₁₅ := ne (i := 1) (j := 5) (by decide) (by decide) (by decide)
  have h₀₄ := ne (i := 0) (j := 4) (by decide) (by decide) (by decide)
  have h₁₃ := ne (i := 1) (j := 3) (by decide) (by decide) (by decide)
  generalize w.getVert 0 = v₀, w.getVert (0 + 1) = v₁ at *
  rcases v₀ with u | a
  · exact no_hexagon f hf h₀₁ h₁₂ h₂₃ h₃₄ h₄₅ h₅₀ h₀₂ h₀₄ h₁₅.symm
  rcases v₁ with u | b
  · exact no_hexagon f hf h₁₂ h₂₃ h₃₄ h₄₅ h₅₀ h₀₁ h₁₃ h₁₅ h₀₂
  · exact h₀₁

end Incidence

section Lines

variable {F : Type} [Field F]

private abbrev Space (F : Type) := F × F × F
private abbrev Block (F : Type) := Space F × F × F

private def line (d i : F) (b : Block F) : Space F :=
  (b.1.1 + i * b.2.1, b.1.2.1 + i * b.2.2,
    b.1.2.2 + i * (b.2.1 ^ 2 - d * b.2.2 ^ 2))

private lemma slopes_eq {d a b x y u v r s : F} (hd : ¬IsSquare d) (ha : a ≠ 0) (hb : b ≠ 0)
    (hx : a * x + b * u = (a + b) * r) (hy : a * y + b * v = (a + b) * s)
    (hz : a * (x ^ 2 - d * y ^ 2) + b * (u ^ 2 - d * v ^ 2) =
      (a + b) * (r ^ 2 - d * s ^ 2)) : x = u ∧ y = v := by
  have h : (x - u) ^ 2 = d * (y - v) ^ 2 := by
    apply mul_left_cancel₀ (mul_ne_zero ha hb)
    linear_combination (a + b) * hz - (a * x + b * u + (a + b) * r) * hx +
      d * (a * y + b * v + (a + b) * s) * hy
  by_cases hv : y = v
  · exact ⟨by simpa [hv, sub_eq_zero] using h, hv⟩
  · apply (hd ⟨(x - u) / (y - v), ?_⟩).elim
    rw [← sq, div_pow, eq_div_iff (pow_ne_zero 2 (sub_ne_zero.mpr hv))]
    exact h.symm

private lemma slope_relation {i j k x y z u v w : F}
    (hi : x + i * u = y + i * v) (hj : y + j * v = z + j * w)
    (hk : z + k * w = x + k * u) :
    (i - k) * u + (j - i) * v = (i - k + (j - i)) * w := by
  linear_combination hi + hj + hk

private lemma line_rigid {d : F} (hd : ¬IsSquare d) : Rigid (line d) := by
  rintro i j k ⟨⟨x, y, z⟩, u, v⟩ ⟨⟨x', y', z'⟩, u', v'⟩ ⟨⟨x'', y'', z''⟩, r, s⟩
    hij hik hi hj hk
  simp only [line, Prod.mk.injEq] at hi hj hk
  obtain ⟨rfl, rfl⟩ := slopes_eq hd (sub_ne_zero.mpr hik) (sub_ne_zero.mpr hij.symm)
    (slope_relation hi.1 hj.1 hk.1) (slope_relation hi.2.1 hj.2.1 hk.2.1)
    (slope_relation hi.2.2 hj.2.2 hk.2.2)
  simpa using hi

private lemma restrict_rigid {I B : Type} {d : F} (hd : ¬IsSquare d)
    (t : I ↪ F) (s : B ↪ Block F) : Rigid (fun i b ↦ line d (t i) (s b)) := by
  intro i j k a b c hij hik hi hj hk
  exact s.injective (line_rigid hd (t.injective.ne hij) (t.injective.ne hik) hi hj hk)

end Lines

private lemma side_size (p : ℕ) : ⌊((p ^ 15 : ℕ) : ℝ) ^ (2 / 3 : ℝ)⌋₊ = p ^ 10 := by
  rw [Nat.cast_pow, ← Real.rpow_natCast_mul (by positivity),
    show (↑(15 : ℕ) * (2 / 3) : ℝ) = ↑(10 : ℕ) by norm_num, Real.rpow_natCast,
    ← Nat.cast_pow, Nat.floor_natCast]

private lemma enough_edges {c : ℝ} {p : ℕ} (hp : 3 ≤ p) (h : 2 * c ≤ p) :
    c * (p ^ 15 : ℕ) ≤ ((p * (p ^ 15 - p ^ 10) : ℕ) : ℝ) := by
  have h₂ : 2 * p ^ 10 ≤ p ^ 15 := by
    rw [show 15 = 5 + 10 by decide, pow_add]
    exact Nat.mul_le_mul_right _ ((show 2 ≤ p by omega).trans (Nat.le_self_pow (by decide) _))
  have hB : ((p ^ 15 : ℕ) : ℝ) ≤ 2 * ((p ^ 15 - p ^ 10 : ℕ) : ℝ) := by
    exact_mod_cast (show p ^ 15 ≤ 2 * (p ^ 15 - p ^ 10) by omega)
  rw [Nat.cast_mul]
  linarith only [mul_le_mul_of_nonneg_right h (Nat.cast_nonneg (α := ℝ) (p ^ 15)),
    mul_le_mul_of_nonneg_left hB (Nat.cast_nonneg (α := ℝ) p)]

/-- For every real $c > 0$ there is a finite simple bipartite graph on $n > 0$ vertices
with one part of size $\lfloor n^{2/3}\rfloor$, at least $cn$ edges and no cycle of length six.

Source: Erdos Problems #1080 (status disproved (Lean)),
`erdosproblems.com/1080`; plby/lean-proofs Erdos1080.lean at 8822f7d,
`8822f7ddef30fadbd92e1c6ab4ed897af356af5e`, `src/v4.24.0/ErdosProblems/Erdos1080.lean`,
`erdos_1080`, `not_erdos_1080`;
D. de Caen and L. A. Szekely, The maximum size of 4- and 6-cycle free bipartite graphs on m,n
vertices (1992) 135-142, MR1218188, `erdosproblems.com/bibs/DeSz92`. Moved from
`OpenConjectures/GraphTheory/ErdosProblem1080`. -/
public theorem mainPositive_refuted : ¬ mainPositive := by
  rintro ⟨c, -, H⟩
  obtain ⟨n, hn⟩ := exists_nat_gt (2 * c)
  obtain ⟨p, hpn, hprime⟩ := Nat.exists_infinite_primes (max 3 n)
  let : Fact p.Prime := ⟨hprime⟩
  have hp : 3 ≤ p := le_trans (le_max_left _ _) hpn
  have h : 2 * c ≤ p := hn.le.trans (by exact_mod_cast le_trans (le_max_right _ _) hpn)
  let F := GaloisField p 3
  let : Fintype F := Fintype.ofFinite _
  have hF : Fintype.card F = p ^ 3 := by
    rw [← Nat.card_eq_fintype_card]
    exact GaloisField.card p 3 (by decide)
  obtain ⟨d, hd⟩ := FiniteField.exists_nonsquare (F := F) (by rw [ringChar.eq F p]; omega)
  let B := Fin (p ^ 15 - p ^ 10)
  obtain ⟨t⟩ : Nonempty (Fin p ↪ F) := Function.Embedding.nonempty_of_card_le (by
    rw [Fintype.card_fin, hF]
    exact Nat.le_self_pow (by decide) p)
  obtain ⟨s⟩ : Nonempty (B ↪ Block F) := Function.Embedding.nonempty_of_card_le (by
    simp only [B, Block, Space, Fintype.card_fin, Fintype.card_prod, hF]
    exact (Nat.sub_le ..).trans_eq (by ring))
  let f := fun i b ↦ line d (t i) (s b)
  let : NeZero p := ⟨by omega⟩
  have hX : Fintype.card (Fin p × Space F) = p ^ 10 := by
    simp only [Space, Fintype.card_prod, Fintype.card_fin, hF]
    ring
  have hV : Fintype.card ((Fin p × Space F) ⊕ B) = p ^ 15 := by
    rw [Fintype.card_sum, hX, Fintype.card_fin]
    exact Nat.add_sub_of_le (Nat.pow_le_pow_right (by omega) (by decide))
  obtain ⟨v, w, hw, hl⟩ := H _ (incidence f) _ _ (partition f) (by
    rw [Set.ncard_range_of_injective Sum.inl_injective, Nat.card_eq_fintype_card, hX, hV,
      side_size]) (by
    rw [hV]
    apply (enough_edges hp h).trans
    have he := count_edges f
    rw [Fintype.card_fin, Fintype.card_fin] at he
    exact_mod_cast he)
  exact no_six_cycle f (restrict_rigid hd t s) w hw hl

end MathlibExt.GraphTheory.ErdosProblem1080Wanted
