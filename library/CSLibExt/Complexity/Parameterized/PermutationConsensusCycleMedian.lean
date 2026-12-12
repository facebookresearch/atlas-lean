/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.Parameterized.PermutationConsensus
public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Classes
public import Mathlib.GroupTheory.Perm.List
import CSLibExt.Complexity.Parameterized.PermutationConsensus.Internal.Semantics.BlockMetricIdentity
import CSLibExt.Complexity.Parameterized.PermutationConsensus.Internal.Semantics.ClosestBlockMetricTransport
import CSLibExt.Computability.Complexity.Basic
import Mathlib.Dynamics.PeriodicPts.Lemmas
import Mathlib.GroupTheory.Perm.Cycle.Type

/-!
# Block-interchange median from reality and desire cycles

Cunha, Sau and Souza show that BLOCK-INTERCHANGE MEDIAN is NP-hard on three input permutations
by reducing the cycle median problem to it through Christie's formula for the block-interchange
distance. This module proves the part of that argument which the source carries out, and states
what the rest of the chain would need.

For permutations `x` and `y` of `1, …, n` in one-line form, `realityDesireCycles x y` is the
number `c(G(x, y))` of cycles of their reality and desire diagram, with reality edges from `x`
and desire edges from `y`. The cycle median problem on three rows (`cycleMedianThreeLanguage`)
asks, for permutations `π¹, π², π³` of `1, …, n` and a number `k`, whether some permutation `σ`
of `1, …, n` has `c(G(σ, π¹)) + c(G(σ, π²)) + c(G(σ, π³)) ≥ k`.

## Main results

* `within_blockInterchange_iff_realityDesireCycles` (Christie's formula): `x` is within `d`
  block interchanges of `y` if and only if `n + 1 - c(G(x, y)) ≤ 2 * d`, and
  `even_sub_realityDesireCycles`: `n + 1 - c(G(x, y))` is even. So the block-interchange
  distance is `(n + 1 - c(G(x, y))) / 2`.
* `accepts_blockInterchange_median_iff`: for any list of rows, BLOCK-INTERCHANGE MEDIAN accepts
  the rows with budget `t` if and only if the rows are well formed and some permutation `σ` has
  `∑ (n + 1 - c(G(σ, x))) ≤ 2 * t` over the rows `x`.
* `cycleMedianThreeLanguage_eq`: the threshold map `cycleMedianToBlockMedian` uses the budget
  `(3 (n + 1) - k) / 2` on in-range triples, sends above-maximum thresholds to the empty instance
  and leaves undecodable words unchanged. On every word it turns membership in the three-row cycle
  median language into membership in the three-row BLOCK-INTERCHANGE MEDIAN language.
* `sat_to_blockMedianThree_of_cycleMedian`: if SAT reduces to the three-row cycle median in
  polynomial time and the threshold map runs in polynomial time, then SAT reduces to
  BLOCK-INTERCHANGE MEDIAN on three rows, the statement of `sat_to_blockMedianThree`.

## What is not proved here

The two hypotheses of `sat_to_blockMedianThree_of_cycleMedian` are not proved, so
`sat_to_blockMedianThree` itself remains a wanted statement.

* The source attributes the NP-hardness of the cycle median to Caprara (*The reversal median
  problem*, INFORMS J. Comput. 15 (2003)), through Holyer's NP-hardness of Eulerian cycle
  decomposition. Neither reduction exists in this repository. Caprara's cycle median is stated
  for signed permutations, as M. Bader, *On reversal and transposition medians* (2009),
  Section IV, describes it, while the median here, as in block-interchange median, is an
  unsigned permutation; the source gives no argument that the hardness carries over.
* The polynomial-time bound for `cycleMedianToBlockMedian` needs a machine that parses the
  instance encoding and does binary arithmetic. As for `tripleMap` in the same family, no such
  machine has been built.

## References

* L. Cunha, I. Sau and U. Souza, *On the complexity of the median and closest permutation
  problems*, arXiv:2311.17224 v1, Appendix B (the reality and desire diagram, and Christie's
  formula as Theorem 8) and Theorem 2 with its proof in Appendix C; published as *On the
  parameterized complexity of the median and closest problems under some permutation metrics*,
  Algorithms for Molecular Biology (2024), doi:10.1186/s13015-024-00269-z, Theorem 2.1 and
  Theorem 4.1.
* D. A. Christie, *Sorting permutations by block-interchanges*, Information Processing Letters
  60 (1996), 165–169.
-/

@[expose] public section

set_option autoImplicit false

namespace Cslib.Complexity.PermutationConsensus

open Equiv Equiv.Perm MetaMathlibExt.BitstringEncoding

/-- **Reality and desire step.** For interior words `x` and `y`, the permutation of the natural
numbers that sends `a` to the predecessor, in the cyclic word `0 :: y`, of the successor of `a`
in the cyclic word `0 :: x`. It fixes every number outside these words.

Source: derived here, from the reality and desire diagram of L. Cunha, I. Sau and U. Souza,
arXiv:2311.17224 v1, Appendix B (Section 2.1 of the published version). -/
def realityDesireStep (x y : List ℕ) : Perm ℕ := (0 :: y).formPerm⁻¹ * (0 :: x).formPerm

/-- **Cycles of the reality and desire diagram.** Let `x` and `y` be permutations of `1, …, n`
in one-line form, framed as `0, x₁, …, xₙ, n + 1` and `0, y₁, …, yₙ, n + 1`. Their reality and
desire diagram `G(x, y)` has the vertices `+0, -1, +1, …, -n, +n, -(n + 1)`, a reality edge
`(+xᵢ, -xᵢ₊₁)` and a desire edge `(+yᵢ, -yᵢ₊₁)` for each `0 ≤ i ≤ n`. Every vertex lies on one
edge of each kind, so `G(x, y)` splits into alternating cycles. From `+a`, the reality edge and
then the desire edge lead to `+b`, where `b` is the predecessor in `y` of the successor of `a`
in `x` (`realityDesireStep`, reading `n + 1` as `0`). So the cycles of `G(x, y)` are the orbits
of that map `f` on `0, …, n`, and `realityDesireCycles x y` counts them by their least elements:
the `a ≤ n` with `a ≤ fᵏ(a)` for every `k ≤ n`.

Source: L. Cunha, I. Sau and U. Souza, arXiv:2311.17224 v1, Appendix B, the reality and desire
diagram `G(π, σ)` and its number of cycles `c(G(π, σ))` (Section 2.1 of the published version);
the count by the orbits of `f` is derived here. -/
def realityDesireCycles (x y : List ℕ) : ℕ :=
  ((Finset.range (x.length + 1)).filter fun a =>
    ∀ k < x.length + 1, a ≤ (realityDesireStep x y ^ k) a).card

section Bridge

open ClosestSearch MetaMathlibExt

variable {n : ℕ}

private lemma formPerm_map_apply {α β : Type*} [DecidableEq α] [DecidableEq β] (f : α → β)
    (hf : Function.Injective f) (l : List α) (hl : l.Nodup) (a : α) :
    (l.map f).formPerm (f a) = f (l.formPerm a) := by
  by_cases ha : a ∈ l
  · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ha
    have hl' : (l.map f).Nodup := hl.map hf
    have hi' : i < (l.map f).length := by simpa using hi
    have h := List.formPerm_apply_getElem (l.map f) hl' i hi'
    rw [List.getElem_map] at h
    rw [h, List.formPerm_apply_getElem l hl i hi]
    simp only [List.getElem_map, List.length_map]
  · have hfa : f a ∉ l.map f := by
      simpa only [List.mem_map, hf.eq_iff, exists_eq_right] using ha
    rw [List.formPerm_apply_of_notMem hfa, List.formPerm_apply_of_notMem ha]

private lemma formPerm_permWord_val (p : Perm (Fin n)) (a : Fin (n + 1)) :
    (0 :: permWord p).formPerm a.val = (successor p a).val := by
  rw [← anchoredWord_values p,
    formPerm_map_apply Fin.val Fin.val_injective _ (List.nodup_ofFn.mpr (anchored p).injective),
    formPerm_ofFn_equiv]
  rfl

private lemma formPerm_permWord_inv_val (p : Perm (Fin n)) (a : Fin (n + 1)) :
    (0 :: permWord p).formPerm⁻¹ a.val = ((successor p)⁻¹ a).val := by
  rw [Perm.inv_eq_iff_eq, formPerm_permWord_val]
  exact congrArg Fin.val ((successor p).apply_symm_apply a).symm

private lemma realityDesireStep_val (p q : Perm (Fin n)) (a : Fin (n + 1)) :
    realityDesireStep (permWord p) (permWord q) a.val =
      (((successor q)⁻¹ * successor p) a).val := by
  rw [realityDesireStep, Perm.mul_apply, formPerm_permWord_val, formPerm_permWord_inv_val,
    Perm.mul_apply]

private lemma realityDesireStep_pow_val (p q : Perm (Fin n)) (k : ℕ) (a : Fin (n + 1)) :
    (realityDesireStep (permWord p) (permWord q) ^ k) a.val =
      ((((successor q)⁻¹ * successor p) ^ k) a).val := by
  induction k generalizing a with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ, pow_succ, Perm.mul_apply, Perm.mul_apply, realityDesireStep_val, ih]

/- Two elements of one cycle are joined by fewer than `N` steps. -/
private lemma exists_pow_lt_of_sameCycle {N : ℕ} {G : Perm (Fin N)} {a b : Fin N}
    (h : G.SameCycle a b) : ∃ k < N, (G ^ k) a = b := by
  obtain ⟨i, -, hi⟩ := h.exists_pow_eq'
  have hper : Function.IsPeriodicPt G (orderOf G) a := by
    change (G ^ orderOf G) a = a
    rw [pow_orderOf_eq_one, Perm.one_apply]
  have hpos := hper.minimalPeriod_pos (orderOf_pos G)
  refine ⟨i % Function.minimalPeriod G a, ?_, ?_⟩
  · calc i % Function.minimalPeriod G a < Function.minimalPeriod G a := Nat.mod_lt _ hpos
      _ ≤ Fintype.card (Fin N) := Function.minimalPeriod_le_card
      _ = N := Fintype.card_fin N
  · change G^[i % Function.minimalPeriod G a] a = b
    rw [Function.iterate_mod_minimalPeriod_eq]
    exact hi

/- The least elements of the cycles of a permutation of `Fin N` count its cycles. -/
private lemma card_filter_cycleMin {N : ℕ} (G : Perm (Fin N)) :
    (Finset.univ.filter fun a : Fin N => ∀ k < N, a ≤ (G ^ k) a).card =
      cycleQuotientCount G := by
  classical
  let S := Finset.univ.filter fun a : Fin N => ∀ k < N, a ≤ (G ^ k) a
  have hmin {a b : Fin N} (ha : a ∈ S) (h : G.SameCycle a b) : a ≤ b := by
    obtain ⟨k, hk, rfl⟩ := exists_pow_lt_of_sameCycle h
    exact (Finset.mem_filter.mp ha).2 k hk
  let e : S → Quotient (SameCycle.setoid G) := fun a => Quotient.mk _ a.1
  have he : Function.Bijective e := by
    refine ⟨fun a b hab => ?_, fun c => ?_⟩
    · have h : G.SameCycle a.1 b.1 := Quotient.exact hab
      exact Subtype.ext (le_antisymm (hmin a.2 h) (hmin b.2 h.symm))
    · induction c using Quotient.inductionOn with
      | h x =>
        let T := Finset.univ.filter fun b => G.SameCycle x b
        have hT : T.Nonempty := ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, SameCycle.refl _ _⟩⟩
        have hm : G.SameCycle x (T.min' hT) := (Finset.mem_filter.mp (T.min'_mem hT)).2
        refine ⟨⟨T.min' hT, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun k _ => ?_⟩⟩, ?_⟩
        · exact T.min'_le _ (Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, hm.trans (SameCycle.refl _ _ |>.trans ⟨k, rfl⟩)⟩)
        · exact Quotient.sound hm.symm
  rw [cycleQuotientCount, ← Nat.card_congr (Equiv.ofBijective e he), Nat.card_eq_fintype_card,
    Fintype.card_coe]

private lemma realityDesireCycles_permWord (p q : Perm (Fin n)) :
    realityDesireCycles (permWord p) (permWord q) =
      cycleQuotientCount ((successor q)⁻¹ * successor p) := by
  rw [← card_filter_cycleMin, realityDesireCycles, length_permWord]
  symm
  refine Finset.card_bij (fun a _ => a.val) (fun a ha => ?_) (fun a _ b _ h => Fin.ext h)
    (fun b hb => ?_)
  · obtain ⟨-, ha⟩ := Finset.mem_filter.mp ha
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr a.isLt, fun k hk => ?_⟩
    rw [realityDesireStep_pow_val]
    exact ha k hk
  · obtain ⟨hb, hb'⟩ := Finset.mem_filter.mp hb
    refine ⟨⟨b, Finset.mem_range.mp hb⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩
    intro k hk
    have h := hb' k hk
    rw [show b = (⟨b, Finset.mem_range.mp hb⟩ : Fin (n + 1)).val from rfl,
      realityDesireStep_pow_val] at h
    exact h

private lemma moveCount_conj' {α : Type*} [Fintype α] (g σ : Perm α) :
    moveCount (g⁻¹ * σ * g) = moveCount σ := by
  classical
  have h := cycleType_conj (σ := σ) (τ := g⁻¹)
  rw [inv_inv] at h
  rw [moveCount_eq_cycleType, moveCount_eq_cycleType, h]

private lemma moveCount_inv' {α : Type*} [Fintype α] (σ : Perm α) :
    moveCount σ⁻¹ = moveCount σ := by
  classical
  rw [moveCount_eq_cycleType, moveCount_eq_cycleType, cycleType_inv]

private lemma moveCount_relabel (p q : Perm (Fin n)) :
    moveCount ((successor (q⁻¹ * p))⁻¹ * referenceCycle n) =
      moveCount ((successor q)⁻¹ * successor p) := by
  have h : (successor (q⁻¹ * p))⁻¹ * referenceCycle n =
      (anchored q)⁻¹ * ((successor p)⁻¹ * successor q) * anchored q := by
    simp only [successor_eq_mul, anchored_mul, anchored_inv, referenceCycle]
    group
  rw [h, moveCount_conj', ← moveCount_inv', mul_inv_rev, inv_inv]

private lemma moveCount_successor (p q : Perm (Fin n)) :
    moveCount ((successor q)⁻¹ * successor p) =
      n + 1 - realityDesireCycles (permWord p) (permWord q) := by
  rw [realityDesireCycles_permWord, moveCount, Fintype.card_fin]

private lemma within_permWord_iff (p q : Perm (Fin n)) (d : ℕ) :
    within (.moves .blockInterchange) (permWord p) (permWord q) d = true ↔
      n + 1 - realityDesireCycles (permWord p) (permWord q) ≤ 2 * d := by
  have h := within_permWord_relabel .blockInterchange q (q⁻¹ * p) 1 d
  rw [mul_inv_cancel_left, mul_one] at h
  rw [h, within_blockInterchange_identity_iff, moveCount_relabel, moveCount_successor]

private lemma sign_successor (p : Perm (Fin n)) :
    sign (successor p) = sign (finRotate (n + 1)) := by
  rw [successor_eq_mul, Perm.sign_mul, Perm.sign_mul, Perm.sign_inv, mul_comm, ← mul_assoc,
    Int.units_mul_self, one_mul]

private lemma even_moveCount_successor (p q : Perm (Fin n)) :
    Even (moveCount ((successor q)⁻¹ * successor p)) := by
  set G := (successor q)⁻¹ * successor p
  have hs : sign G = 1 := by
    rw [Perm.sign_mul, Perm.sign_inv, sign_successor, sign_successor, Int.units_mul_self]
  have hle : Multiset.card G.cycleType ≤ G.cycleType.sum := by
    have := Multiset.card_nsmul_le_sum (s := G.cycleType) (a := 1)
      (fun x hx => (two_le_of_mem_cycleType hx).trans' (by norm_num))
    simpa using this
  rw [sign_of_cycleType, neg_one_pow_eq_one_iff_even (by decide)] at hs
  rw [moveCount_eq_cycleType]
  obtain ⟨r, hr⟩ := hs
  exact ⟨r - Multiset.card G.cycleType, by omega⟩

end Bridge

open ClosestSearch in
/-- **Christie's formula for the block-interchange distance.** Let `x` and `y` be permutations
of `1, …, n` in one-line form. Then `x` is within `d` block interchanges of `y` if and only if
`n + 1 - c(G(x, y)) ≤ 2 * d`, where `c(G(x, y))` is the number of cycles of their reality and
desire diagram (`realityDesireCycles`).

Source: L. Cunha, I. Sau and U. Souza, arXiv:2311.17224 v1, Appendix B, Theorem 8 (Christie's
formula `d_BI(π) = ((n + 1) - c(G(π))) / 2`, Theorem 2.1 of the published version, from D. A.
Christie, *Sorting permutations by block-interchanges*, Information Processing Letters 60
(1996)), for two arbitrary permutations as in the proof of Theorem 2 (Appendix C). -/
theorem within_blockInterchange_iff_realityDesireCycles {n : ℕ} {x y : List ℕ}
    (hx : x.Perm (List.range' 1 n)) (hy : y.Perm (List.range' 1 n)) (d : ℕ) :
    within (.moves .blockInterchange) x y d = true ↔ n + 1 - realityDesireCycles x y ≤ 2 * d := by
  obtain ⟨p, rfl⟩ := exists_permWord hx
  obtain ⟨q, rfl⟩ := exists_permWord hy
  exact within_permWord_iff p q d

open ClosestSearch in
/-- **The cycle deficiency is even.** Let `x` and `y` be permutations of `1, …, n` in one-line
form. Then `n + 1 - c(G(x, y))` is even, where `c(G(x, y))` is the number of cycles of their
reality and desire diagram (`realityDesireCycles`).

Source: derived here, from the definition of the reality and desire diagram in L. Cunha, I. Sau
and U. Souza, arXiv:2311.17224 v1, Appendix B. -/
theorem even_sub_realityDesireCycles {n : ℕ} {x y : List ℕ}
    (hx : x.Perm (List.range' 1 n)) (hy : y.Perm (List.range' 1 n)) :
    Even (n + 1 - realityDesireCycles x y) := by
  obtain ⟨p, rfl⟩ := exists_permWord hx
  obtain ⟨q, rfl⟩ := exists_permWord hy
  rw [← moveCount_successor]
  exact even_moveCount_successor p q

-- Any word of length `n` has at most `n + 1` reality and desire cycles.
private lemma realityDesireCycles_le (x y : List ℕ) : realityDesireCycles x y ≤ x.length + 1 :=
  (Finset.card_filter_le _ _).trans (Finset.card_range _).le

private lemma wellFormed_perm {rows : List (List ℕ)} (h : wellFormed rows = true) :
    ∀ x ∈ rows, x.Perm (List.range' 1 (rows.headD []).length) := by
  cases rows with
  | nil => simp [wellFormed] at h
  | cons a as =>
    intro x hx
    have := List.all_eq_true.mp h x hx
    simpa using this

private lemma fits_median_iff {n : ℕ} {s : List ℕ} (hs : s.Perm (List.range' 1 n)) :
    ∀ (rows : List (List ℕ)), (∀ x ∈ rows, x.Perm (List.range' 1 n)) → ∀ t,
      fits (.moves .blockInterchange) .median s rows t = true ↔
        (rows.map fun x => n + 1 - realityDesireCycles s x).sum ≤ 2 * t
  | [], _, t => by simp [fits]
  | x :: xs, hrows, t => by
    have hx := hrows x (List.mem_cons_self ..)
    have ih := fits_median_iff hs xs (fun y hy => hrows y (List.mem_cons_of_mem _ hy))
    obtain ⟨e, he⟩ := even_sub_realityDesireCycles hs hx
    simp only [fits, List.any_eq_true, List.mem_range, Bool.and_eq_true,
      within_blockInterchange_iff_realityDesireCycles hs hx, ih, List.map_cons, List.sum_cons]
    constructor
    · rintro ⟨b, hb, h₁, h₂⟩
      omega
    · intro h
      exact ⟨e, by omega, by omega, by omega⟩

/-- **Block-interchange median as a cycle median.** For a list of rows and a budget `t`,
BLOCK-INTERCHANGE MEDIAN (with no restriction on the number of rows) accepts `(rows, t)` if and
only if the list of rows is nonempty, every row is a permutation of `1, …, n`, where `n` is the
length of the first row (`wellFormed`), and some permutation `σ` of `1, …, n` has
`∑ (n + 1 - c(G(σ, x))) ≤ 2 * t`, summed over the rows `x` with repetitions, where `c(G(σ, x))`
is the number of cycles of the reality and desire diagram (`realityDesireCycles`).

Source: L. Cunha, I. Sau and U. Souza, arXiv:2311.17224 v1, proof of Theorem 2 (Appendix C),
the step from the cycle median to block-interchange median through Christie's formula, there for
three rows; for any number of rows it is derived here. -/
theorem accepts_blockInterchange_median_iff (rows : List (List ℕ)) (t : ℕ) :
    accepts (.moves .blockInterchange) .median none (rows, t) = true ↔
      wellFormed rows = true ∧ ∃ s : List ℕ, s.Perm (List.range' 1 (rows.headD []).length) ∧
        (rows.map fun x => (rows.headD []).length + 1 - realityDesireCycles s x).sum ≤ 2 * t := by
  simp only [accepts, Bool.and_true, Bool.and_eq_true, List.any_eq_true, List.mem_permutations]
  constructor
  · rintro ⟨hw, s, hs, hf⟩
    exact ⟨hw, s, hs, (fits_median_iff hs rows (wellFormed_perm hw) t).mp hf⟩
  · rintro ⟨hw, s, hs, h⟩
    exact ⟨hw, s, hs, (fits_median_iff hs rows (wellFormed_perm hw) t).mpr h⟩

/-- **Cycle median on three rows.** The language of binary instance codes `(rows, k)`, for a
natural number `k` and three rows `π¹, π², π³` that are permutations of one `1, …, n`
(`wellFormed`), for which some permutation `σ` of `1, …, n` has
`c(G(σ, π¹)) + c(G(σ, π²)) + c(G(σ, π³)) ≥ k`, where `c(G(σ, π))` is the number of cycles of the
reality and desire diagram (`realityDesireCycles`). The median `σ` is an unsigned permutation.
Failed decoding and ill-formed instances are rejected.

Source: L. Cunha, I. Sau and U. Souza, arXiv:2311.17224 v1, proof of Theorem 2 (Appendix C),
the problem CM, whose NP-hardness the source attributes to A. Caprara, *The reversal median
problem*, INFORMS J. Comput. 15 (2003). -/
def cycleMedianThreeLanguage : MetaMathlibExt.ComplexityTheory.DecisionProblem := fun w =>
  match bitDecode (α := Instance) w with
  | none => false
  | some (rows, k) =>
    wellFormed rows && rows.length == 3 &&
      (List.range' 1 (rows.headD []).length).permutations.any fun s =>
        decide (k ≤ (rows.map (realityDesireCycles s)).sum)

/-- **Threshold map from the cycle median to block-interchange median.** Let `r` be the number
of rows and `n` the length of the first row. A word decoding to `(rows, k)` with
`k ≤ r (n + 1)` maps to the code of `(rows, ⌊(r (n + 1) - k) / 2⌋)`. A word decoding to a larger
`k` maps to the code of the instance with no rows and budget zero. A word that does not decode is
left unchanged.

Source: derived here, for the reduction `CM ≤p BIM` in the proof of Theorem 2 (Appendix C) of
L. Cunha, I. Sau and U. Souza, arXiv:2311.17224 v1. -/
def cycleMedianToBlockMedian (w : List Bool) : List Bool :=
  match bitDecode (α := Instance) w with
  | none => w
  | some (rows, k) =>
    if k ≤ rows.length * ((rows.headD []).length + 1) then
      bitEncode ((rows, (rows.length * ((rows.headD []).length + 1) - k) / 2) : Instance)
    else bitEncode (([], 0) : Instance)

private lemma sum_sub_add_sum {n : ℕ} (c : List ℕ → ℕ) (hc : ∀ x, c x ≤ n + 1) :
    ∀ rows : List (List ℕ),
      (rows.map fun x => n + 1 - c x).sum + (rows.map c).sum = rows.length * (n + 1)
  | [] => by simp
  | x :: xs => by
    have := sum_sub_add_sum c hc xs
    have := hc x
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    rw [Nat.succ_mul]
    omega

private lemma even_sum_sub {n : ℕ} {s : List ℕ} (hs : s.Perm (List.range' 1 n)) :
    ∀ rows : List (List ℕ), (∀ x ∈ rows, x.Perm (List.range' 1 n)) →
      Even (rows.map fun x => n + 1 - realityDesireCycles s x).sum
  | [], _ => by simp
  | x :: xs, h => by
    simp only [List.map_cons, List.sum_cons]
    exact (even_sub_realityDesireCycles hs (h x (List.mem_cons_self ..))).add
      (even_sum_sub hs xs fun y hy => h y (List.mem_cons_of_mem _ hy))

/-- **The threshold map preserves answers.** For every binary word `w`, the three-row cycle
median language accepts `w` exactly when the three-row BLOCK-INTERCHANGE MEDIAN language accepts
its image under `cycleMedianToBlockMedian`.

Source: L. Cunha, I. Sau and U. Souza, arXiv:2311.17224 v1, proof of Theorem 2 (Appendix C):
`CM ≤p BIM` because `d_BI(σ, πⁱ) = (n + 1 - c(G(σ, πⁱ))) / 2`. -/
theorem cycleMedianThreeLanguage_eq (w : List Bool) :
    cycleMedianThreeLanguage w =
      language (.moves .blockInterchange) .median (some 3) (cycleMedianToBlockMedian w) := by
  unfold cycleMedianThreeLanguage cycleMedianToBlockMedian
  rcases hw : bitDecode (α := Instance) w with _ | ⟨rows, k⟩
  · simp [language, hw]
  · simp only
    set n := (rows.headD []).length
    have hmain : ∀ t, accepts (.moves .blockInterchange) .median (some 3) (rows, t) = true ↔
        wellFormed rows = true ∧ rows.length = 3 ∧ ∃ s : List ℕ, s.Perm (List.range' 1 n) ∧
          (rows.map fun x => n + 1 - realityDesireCycles s x).sum ≤ 2 * t := by
      intro t
      have h := accepts_blockInterchange_median_iff rows t
      simp only [accepts, Bool.and_true, Bool.and_eq_true, beq_iff_eq] at h ⊢
      constructor
      · rintro ⟨⟨hwf, hl⟩, hs⟩
        exact ⟨hwf, hl, (h.mp ⟨hwf, hs⟩).2⟩
      · rintro ⟨hwf, hl, hs⟩
        exact ⟨⟨hwf, hl⟩, (h.mpr ⟨hwf, hs⟩).2⟩
    have hcm : (wellFormed rows && rows.length == 3 &&
        (List.range' 1 n).permutations.any fun s =>
          decide (k ≤ (rows.map (realityDesireCycles s)).sum)) = true ↔
        wellFormed rows = true ∧ rows.length = 3 ∧ ∃ s : List ℕ, s.Perm (List.range' 1 n) ∧
          k ≤ (rows.map (realityDesireCycles s)).sum := by
      simp only [Bool.and_eq_true, beq_iff_eq, List.any_eq_true, List.mem_permutations,
        decide_eq_true_eq, and_assoc]
    have hs_len {s : List ℕ} (hs : s.Perm (List.range' 1 n)) : s.length = n := by
      rw [hs.length_eq, List.length_range']
    split_ifs with hk
    · rw [language_encode, Bool.eq_iff_iff, hcm, hmain]
      refine and_congr_right fun hwf => and_congr_right fun _ => exists_congr fun s =>
        and_congr_right fun hs => ?_
      have hsum := sum_sub_add_sum (n := n) (realityDesireCycles s)
        (fun x => (hs_len hs) ▸ realityDesireCycles_le s x) rows
      obtain ⟨e, he⟩ := even_sum_sub hs rows (wellFormed_perm hwf)
      omega
    · rw [language_encode, Bool.eq_iff_iff, hcm]
      simp only [accepts, wellFormed, Bool.false_and, Bool.false_eq_true, iff_false, not_and,
        not_exists]
      intro hwf _ s hs h
      have hsum := sum_sub_add_sum (n := n) (realityDesireCycles s)
        (fun x => (hs_len hs) ▸ realityDesireCycles_le s x) rows
      omega

/-- **SAT reduces to three-row block-interchange median, given the cycle median.** If SAT
reduces in polynomial time to the cycle median on three rows (`cycleMedianThreeLanguage`), and
the threshold map `cycleMedianToBlockMedian` runs in polynomial time, then SAT reduces in
polynomial time to BLOCK-INTERCHANGE MEDIAN on three rows, the statement of
`sat_to_blockMedianThree`.

Source: L. Cunha, I. Sau and U. Souza, arXiv:2311.17224 v1, Theorem 2 and its proof in Appendix
C, the step `CM ≤p BIM`. -/
theorem sat_to_blockMedianThree_of_cycleMedian
    (hcm : PolyManyOneRed Cslib.CookLevin.satDec cycleMedianThreeLanguage)
    (hpoly : IsPolyTime cycleMedianToBlockMedian) :
    PolyManyOneRed Cslib.CookLevin.satDec
      (language (.moves .blockInterchange) .median (some 3)) :=
  PolyManyOneRed.trans hcm ⟨cycleMedianToBlockMedian, hpoly, cycleMedianThreeLanguage_eq⟩

end Cslib.Complexity.PermutationConsensus
