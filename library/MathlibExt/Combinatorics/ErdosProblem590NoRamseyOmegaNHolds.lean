/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
/-
Portions of this file are adapted from:

`FormalConjectures/ErdosProblems/590.lean` (google-deepmind/formal-conjectures, commit
691a43d8bdeb9e653ed9f2b9e0f6afd480799d54):
Copyright 2025 The Formal Conjectures Authors.
Licensed under the Apache License, Version 2.0 (https://www.apache.org/licenses/LICENSE-2.0).
Authors: The Formal Conjectures Authors.
-/
module

public import MathlibExt.SetTheory.Cardinal.SimpleGraph
public import Mathlib.SetTheory.Ordinal.Exponential

/-!
# Erdős Problem 590

The negative Ramsey statement for `ω^n`, for `n ≥ 3`, follows from a triangle-free
countercoloring on lexicographically ordered tuples. Full order type forces a blue edge.

Source record `FC-ErdosProblem590`, ported from FormalConjectures
`ErdosProblems/590.lean`'s `ge_three_false` variant and checked against
erdosproblems.com/590. Specker [Sp57] proved that `ω^n` does not satisfy the
relation for `3 ≤ n < ω`. `OrdinalCardinalRamsey` is MathlibExt's (ported from
FC's `FormalConjecturesForMathlib`).
-/

@[expose] public section

open Cardinal Ordinal

universe u

namespace MathlibExt.Combinatorics.ErdosProblem590Wanted

/-- No `ω^n` Ramsey statement for `n ≥ 3` (established negative). -/
def noRamseyOmegaN : Prop :=
  ∀ {n : ℕ}, 3 ≤ n →
    ¬ OrdinalCardinalRamsey (ω ^ (n : Ordinal.{u})) (ω ^ (n : Ordinal.{u})) (3 : Cardinal.{u})

private abbrev Tuple : ℕ → Type
  | 0 => PUnit.{1}
  | n + 1 => ℕ ×ₗ Tuple n

private abbrev tupleLinearOrder (n : ℕ) : LinearOrder (Tuple n) :=
  Nat.rec (motive := fun n => LinearOrder (Tuple n))
    (inferInstanceAs (LinearOrder PUnit.{1}))
    (fun n ih => letI := ih; inferInstanceAs (LinearOrder (ℕ ×ₗ Tuple n))) n

private instance (n : ℕ) : LinearOrder (Tuple n) := tupleLinearOrder n

private abbrev tupleWellFounded (n : ℕ) : WellFoundedLT (Tuple n) :=
  Nat.rec (motive := fun n => WellFoundedLT (Tuple n))
    (inferInstanceAs (WellFoundedLT PUnit.{1}))
    (fun n ih => letI := ih; inferInstanceAs (WellFoundedLT (ℕ ×ₗ Tuple n))) n

private instance (n : ℕ) : WellFoundedLT (Tuple n) := tupleWellFounded n

private theorem tuple_type (n : ℕ) : typeLT (Tuple n) = ω ^ (n : Ordinal) := by
  induction n with
  | zero => simp [Tuple]
  | succ n ih =>
    change typeLT (ℕ ×ₗ Tuple n) = ω ^ ((n + 1 : ℕ) : Ordinal)
    rw [type_lt_prod_lex, type_nat_lt, ih, Nat.cast_add, Nat.cast_one, opow_add_one]

private def tupleZero : (n : ℕ) → Tuple n
  | 0 => PUnit.unit
  | n + 1 => toLex (0, tupleZero n)

private def shiftAbove (n : ℕ) (t : Tuple n) : Tuple n ↪o Tuple n := by
  cases n with
  | zero => exact (OrderIso.refl _).toOrderEmbedding
  | succ n =>
    refine OrderEmbedding.ofStrictMono (fun x => toLex ((ofLex t).1 + 1 + (ofLex x).1,
      (ofLex x).2)) ?_
    intro x y hxy
    rw [Prod.Lex.lt_iff] at hxy
    rw [Prod.Lex.toLex_lt_toLex]
    rcases hxy with hxy | ⟨hxy, htail⟩
    · exact Or.inl (Nat.add_lt_add_left hxy _)
    · exact Or.inr ⟨congrArg (_ + ·) hxy, htail⟩

private theorem le_shiftAbove (n : ℕ) (t x : Tuple n) : t ≤ shiftAbove n t x := by
  cases n with
  | zero => exact le_of_eq (Subsingleton.elim _ _)
  | succ n =>
    apply le_of_lt
    rw [Prod.Lex.lt_iff]
    exact Or.inl (by change (ofLex t).1 < (ofLex t).1 + 1 + (ofLex x).1; omega)

private theorem block_embedding (n bound : ℕ) (f : Tuple (n + 1) ↪o Tuple (n + 1)) :
    ∃ a, bound < a ∧ ∃ g : Tuple n ↪o Tuple n,
      ∀ x, ∃ y, f y = toLex (a, g x) := by
  classical
  let k := bound + 1
  let h : Tuple n → ℕ := fun x => (ofLex (f (toLex (k, x)))).1
  have hbound (x : Tuple n) : h x ≤ (ofLex (f (toLex (k + 1, tupleZero n)))).1 := by
    have hlt : toLex (k, x) < toLex (k + 1, tupleZero n) :=
      Prod.Lex.toLex_lt_toLex.mpr (Or.inl (Nat.lt_succ_self k))
    exact Prod.Lex.monotone_fst _ _ (f.monotone hlt.le)
  have hfinite : (Set.range h).Finite :=
    (Finset.range ((ofLex (f (toLex (k + 1, tupleZero n)))).1 + 1)).finite_toSet.subset
      (by rintro _ ⟨x, rfl⟩; simpa only [Finset.mem_coe, Finset.mem_range] using
        Nat.lt_succ_of_le (hbound x))
  have hne : (Set.range h).Nonempty := ⟨h (tupleZero n), Set.mem_range_self _⟩
  obtain ⟨m, hm⟩ := hfinite.exists_maximal hne
  obtain ⟨t, ht⟩ := hm.1
  let a := h t
  have hmax (x : Tuple n) : h x ≤ a := by
    change h x ≤ h t
    rw [ht]
    exact hm.le (Set.mem_range_self x)
  have hconst (x : Tuple n) : h (shiftAbove n t x) = a := by
    apply le_antisymm (hmax _)
    have hle : toLex (k, t) ≤ toLex (k, shiftAbove n t x) :=
      Prod.Lex.toLex_le_toLex.mpr (Or.inr ⟨rfl, le_shiftAbove n t x⟩)
    exact Prod.Lex.monotone_fst _ _ (f.monotone hle)
  let gfun : Tuple n → Tuple n := fun x =>
    (ofLex (f (toLex (k, shiftAbove n t x)))).2
  have hg : StrictMono gfun := by
    intro x y hxy
    have hlt : toLex (k, shiftAbove n t x) < toLex (k, shiftAbove n t y) :=
      Prod.Lex.toLex_lt_toLex.mpr (Or.inr ⟨rfl, (shiftAbove n t).strictMono hxy⟩)
    have hout := Prod.Lex.lt_iff.mp (f.strictMono hlt)
    rcases hout with hout | ⟨_, hout⟩
    · change h (shiftAbove n t x) < h (shiftAbove n t y) at hout
      rw [hconst x, hconst y] at hout
      exact False.elim (lt_irrefl _ hout)
    · exact hout
  refine ⟨a, ?_, OrderEmbedding.ofStrictMono gfun hg, ?_⟩
  · have hle : k ≤ a := Prod.Lex.monotone_fst _ _ (f.strictMono.le_apply (x := toLex (k, t)))
    exact lt_of_lt_of_le (Nat.lt_succ_self bound) hle
  · intro x
    refine ⟨toLex (k, shiftAbove n t x), ?_⟩
    apply ofLex.injective
    apply Prod.ext
    · exact hconst x
    · rfl

private def Rich : (n : ℕ) → Set (Tuple n) → Prop
  | 0, s => s.Nonempty
  | n + 1, s => ∀ bound : ℕ, ∃ a, bound < a ∧ Rich n {x | toLex (a, x) ∈ s}

private theorem rich_of_embedding (n : ℕ) (s : Set (Tuple n))
    (f : Tuple n ↪o Tuple n) (hf : ∀ x, f x ∈ s) : Rich n s := by
  induction n with
  | zero => exact ⟨f PUnit.unit, hf _⟩
  | succ n ih =>
    intro bound
    obtain ⟨a, ha, g, hg⟩ := block_embedding n bound f
    refine ⟨a, ha, ih _ g ?_⟩
    intro x
    obtain ⟨y, hy⟩ := hg x
    change toLex (a, g x) ∈ s
    rw [← hy]
    exact hf y

private def last : (n : ℕ) → Tuple (n + 1) → ℕ
  | 0, x => (ofLex x).1
  | n + 1, x => last n (ofLex x).2

private theorem rich_last (n : ℕ) (s : Set (Tuple (n + 1))) (hs : Rich (n + 1) s)
    (bound : ℕ) : ∃ x ∈ s, bound < last n x := by
  induction n with
  | zero =>
    obtain ⟨a, ha, x, hx⟩ := hs bound
    exact ⟨toLex (a, x), hx, ha⟩
  | succ n ih =>
    obtain ⟨a, _, ha⟩ := hs 0
    obtain ⟨x, hx, hlast⟩ := ih _ ha
    exact ⟨toLex (a, x), hx, hlast⟩

private def tupleForward (n : ℕ) (x y : Tuple (n + 3)) : Prop :=
  (ofLex x).1 < (ofLex (ofLex x).2).1 ∧
  (ofLex (ofLex x).2).1 < (ofLex y).1 ∧
  (ofLex y).1 < last (n + 2) x ∧
  last (n + 2) x < (ofLex (ofLex y).2).1 ∧
  (ofLex (ofLex y).2).1 < last (n + 2) y

private def tupleBlue (n : ℕ) : SimpleGraph (Tuple (n + 3)) where
  Adj x y := tupleForward n x y ∨ tupleForward n y x
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨by
    intro x h
    rcases h with h | h <;> simp only [tupleForward] at h <;> omega⟩

private theorem tuple_triangle_free (n : ℕ) (x y z : Tuple (n + 3))
    (hxy : (tupleBlue n).Adj x y) (hyz : (tupleBlue n).Adj y z) :
    ¬ (tupleBlue n).Adj x z := by
  intro hxz
  rcases hxy with hxy | hyx <;> rcases hyz with hyz | hzy <;>
    rcases hxz with hxz | hzx <;> simp only [tupleForward] at * <;> omega

private theorem rich_edge (n : ℕ) (s : Set (Tuple (n + 3))) (hs : Rich (n + 3) s) :
    ∃ x ∈ s, ∃ y ∈ s, (tupleBlue n).Adj x y := by
  obtain ⟨a, _, ha⟩ := hs 0
  obtain ⟨b, hab, hb⟩ := ha a
  obtain ⟨d, hbd, hd⟩ := hs b
  obtain ⟨x, hx, hdx⟩ := rich_last n _ hb d
  obtain ⟨e, hxe, he⟩ := hd (last n x)
  obtain ⟨y, hy, hey⟩ := rich_last n _ he e
  exact ⟨toLex (a, toLex (b, x)), hx, toLex (d, toLex (e, y)), hy,
    Or.inl ⟨hab, hbd, hdx, hxe, hey⟩⟩

private theorem lift_omega_natpow (n : ℕ) :
    Ordinal.lift.{u} (ω ^ (n : Ordinal.{0})) = ω ^ (n : Ordinal.{u}) := by
  induction n with
  | zero => simp
  | succ n ih =>
    simp only [Nat.cast_succ, opow_add_one, Ordinal.lift_mul, lift_omega0, ih]

private noncomputable def tupleIso (n : ℕ) :
    Tuple n ≃o (ω ^ (n : Ordinal.{u})).ToType := by
  have htype : Ordinal.lift.{u} (typeLT (Tuple n)) =
      Ordinal.lift.{0} (typeLT (ω ^ (n : Ordinal.{u})).ToType) := by
    simpa [tuple_type] using lift_omega_natpow.{u} n
  exact OrderIso.ofRelIsoLT (Classical.choice (Ordinal.lift_type_eq.mp htype))

private theorem no_ramsey (n : ℕ) :
    ¬ OrdinalCardinalRamsey (ω ^ ((n + 3 : ℕ) : Ordinal.{u}))
      (ω ^ ((n + 3 : ℕ) : Ordinal.{u})) (3 : Cardinal.{u}) := by
  classical
  intro hr
  let e := tupleIso.{u} (n + 3)
  let b := (tupleBlue n).comap e.symm
  obtain ⟨s, hs, ht⟩ | ⟨s, hs, hc⟩ := hr bᶜ b (isCompl_compl.symm)
  · have htype : Ordinal.lift.{u} (typeLT (Tuple (n + 3))) =
        Ordinal.lift.{0} (typeLT s) := by
      rw [tuple_type, ht]
      simpa using lift_omega_natpow.{u} (n + 3)
    let es := OrderIso.ofRelIsoLT (Classical.choice (Ordinal.lift_type_eq.mp htype))
    let f : Tuple (n + 3) ↪o Tuple (n + 3) :=
      OrderEmbedding.ofStrictMono (fun x => e.symm (es x).val)
        (by intro x y hxy; exact e.symm.strictMono (es.strictMono hxy))
    have hf (x : Tuple (n + 3)) : e (f x) ∈ s := by
      change e (e.symm (es x).val) ∈ s
      rw [e.apply_symm_apply]
      exact (es x).property
    obtain ⟨x, hx, y, hy, hxy⟩ := rich_edge n {x | e x ∈ s}
      (rich_of_embedding (n + 3) _ f hf)
    have hbxy : b.Adj (e x) (e y) := by simpa [b] using hxy
    exact (hs hx hy hbxy.ne).2 hbxy
  · obtain ⟨q⟩ := Cardinal.mk_eq_nat_iff.mp hc
    let x := (q.symm (0 : Fin 3)).val
    let y := (q.symm (1 : Fin 3)).val
    let z := (q.symm (2 : Fin 3)).val
    have hne (i j : Fin 3) (hij : i ≠ j) : (q.symm i).val ≠ (q.symm j).val := by
      intro heq
      exact hij (q.symm.injective (Subtype.ext heq))
    have hxy : b.Adj x y := hs (q.symm 0).property (q.symm 1).property (hne 0 1 (by decide))
    have hyz : b.Adj y z := hs (q.symm 1).property (q.symm 2).property (hne 1 2 (by decide))
    have hxz : b.Adj x z := hs (q.symm 0).property (q.symm 2).property (hne 0 2 (by decide))
    exact tuple_triangle_free n (e.symm x) (e.symm y) (e.symm z) hxy hyz hxz

/-- **Specker's negative partition relation for finite powers of omega.**
For every natural number $n\ge 3$, the unordered pairs of $\omega^n$ admit a red/blue colouring
with neither a red subset of order type $\omega^n$ nor a blue triangle.

Source: Specker (1957), as stated in E. C. Milner, *Partition Relations for Ordinal Numbers*,
§1, (1.9), p. 319, https://doi.org/10.4153/CJM-1969-034-2. -/
public theorem noRamseyOmegaN_holds : noRamseyOmegaN := by
  intro n hn
  have hn' : n = (n - 3) + 3 := by omega
  rw [hn']
  exact no_ramsey (n - 3)

end MathlibExt.Combinatorics.ErdosProblem590Wanted
