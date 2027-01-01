/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.FourFiveColouring.SquareCodegrees
public import MathlibExt.Combinatorics.FourFiveColouring.SquareBlockerExcess
public import MathlibExt.Combinatorics.FourFiveColouring.HistoricalEnvelope
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.Ring

/-! Instantiate the all-round duplicate estimate with the initial square codegrees and an
independent label-by-round probability table. -/

@[expose] public section

namespace FourFiveColouring

namespace NibbleSquareEnvelope

open Finset FiniteNibble MarkedTriangleIncidence AlternatingSquare
open HistoricalEnvelope DuplicateDiagrams

private theorem leaves {V C : Type*} [DecidableEq V] (e : Label V C) :
    ∃ u v : V, u ≠ v ∧ e.triangle.erase e.mark = {u,v} :=
  card_eq_two.mp (by rw [card_erase_of_mem e.inside,e.three])

private noncomputable def key {V C : Type*} [DecidableEq V] (e : Label V C) :
    (V × V × V) × (C × C) :=
  ((e.mark,(leaves e).choose,(leaves e).choose_spec.choose),(e.primary,e.secondary))

private theorem injective {V C : Type*} [DecidableEq V] :
    Function.Injective (key (V := V) (C := C)) := by
  classical
  intro e f h
  have hm := congrArg (fun p : (V × V × V) × (C × C) => p.1.1) h
  have hL := congrArg (fun p : (V × V × V) × (C × C) => ({p.1.2.1,p.1.2.2} : Finset V)) h
  have hh : e.triangle.erase e.mark = f.triangle.erase f.mark :=
    (leaves e).choose_spec.choose_spec.2.trans (hL.trans (leaves f).choose_spec.choose_spec.2.symm)
  have ht : e.triangle = f.triangle := by
    rw [← insert_erase e.inside, ← insert_erase f.inside,hh,(show e.mark = f.mark from hm)]
  have hi : e.primary = f.primary := congrArg (fun p => p.2.1) h
  have hj : e.secondary = f.secondary := congrArg (fun p => p.2.2) h
  apply encode_injective
  simp only [encode,ht,hi,hj,(show e.mark = f.mark from hm)]

/-- **Enumerating marked triangle labels.** For finite $V,C$, enumerate all labels by their
injective encoding into marked vertex and colour carriers. Labels outside the retained catalogue
are included, so the product law uses the entire label set.

Source: [F. Joos and D. Mubayi, *Ramsey theory constructions from hypergraph matchings*
(§4, proof of Theorem 4.2)][joosMubayi2024] for the label model. -/
@[instance_reducible] noncomputable def enumeration (V C : Type*) [Fintype V] [Fintype C]
    [DecidableEq C] : Fintype (Label V C) := Fintype.ofInjective encode encode_injective

/-- **Size of a finite marked-triangle catalogue.** With at most $n$ colours on $n$ vertices, any
catalogue of distinct marked triangles has cardinality at most $n^5$.

Source: [F. Joos and D. Mubayi, *Ramsey theory constructions from hypergraph matchings*
(§2, conflict systems and Theorem 2.1)][joosMubayi2024] for the application; the formulation here is
derived. -/
theorem catalogue_bound {V C : Type*} [Fintype V] [Fintype C] (B : Finset (Label V C))
    (hk : Fintype.card C ≤ Fintype.card V) : B.card ≤ Fintype.card V ^ 5 := by
  classical
  have h := (card_image_of_injective B injective).symm.le.trans (card_le_univ (B.image key))
  simp only [Fintype.card_prod] at h
  calc
    _ ≤ _ := h
    _ ≤ _ := (Nat.mul_le_mul_left _ (Nat.mul_le_mul hk hk)).trans_eq (by ring)

/-- **Duplicate-witness excess throughout the nibble.** For $n>0$, at most $n$ colours, rates in
$[0,1]$ and $n^3\sum_tq_t\leq Q$ with $Q\geq1$, allow arbitrary table-dependent dummy deletions.
The probability that direct blockers plus original witnesses exceed single blockers by more than
$2C(L_0,Q)n^3/\sqrt n$ at any root or time is at most $2n^{-5}$.

Source: [F. Joos and D. Mubayi, *Ramsey theory constructions from hypergraph matchings*
(§2, conflict systems and Theorem 2.1)][joosMubayi2024] for the application; the formulation here is
derived. -/
theorem duplicate_bound {V C : Type*} [Fintype V] [Fintype C] [DecidableEq V] [DecidableEq C]
    [Fintype (Label V C)] (B : Finset (Label V C)) (hk : Fintype.card C ≤ Fintype.card V)
    (hn : 0 < Fintype.card V) {T : ℕ} (q : Fin T → ℝ) (h₀ : ∀ t, 0 ≤ q t) (h₁ : ∀ t, q t ≤ 1)
    {Q : ℝ} (hQ : 1 ≤ Q) (hs : (∑ t, q t) * (Fintype.card V : ℝ) ^ 3 ≤ Q)
    (Z : (Label V C → Fin T → Bool) → ℕ → Finset (Label V C)) :
    let n := Fintype.card V
    let st := fun ω => state (chart V C).support (system B) B (Z ω) ω
    HistoryUnion.mass (weight q) (fun ω => ∃ e ∈ B, ∃ i : ℕ,
      ((killers (chart V C).support (system B) ((st ω i).1) ((st ω i).2) e).card : ℝ) +
      2 * (cost SquareCodegrees.constant Q * (n : ℝ) ^ 3 / Real.sqrt n) <
      ((JointOverlap.direct ((st ω i).2) e).card : ℝ) +
        (RootedPairs.originals (system B) ((st ω i).1) ((st ω i).2) e).card) ≤ 2 / (n : ℝ) ^ 5 := by
  let n := Fintype.card V
  let st := fun ω => state (chart V C).support (system B) B (Z ω) ω
  have hp : rate q * ((n ^ 3 : ℕ) : ℝ) ≤ Q := by
    rw [Nat.cast_pow]
    exact (mul_le_mul_of_nonneg_right (rate_le_sum q h₀ h₁) (by positivity)).trans hs
  have bound := square_blocker_excess B B (L := SquareCodegrees.constant) (d := n ^ 3)
    (by decide) (pow_pos hn _) hn (catalogue_bound B hk) (SquareCodegrees.linkProfile n)
    (fun e _ P => SquareCodegrees.rooted_profile B hk hn e P) (SquareCodegrees.profile_bound hn)
    (SquareCodegrees.profile_saving n) (fun i ω => (st ω i).1) (fun i ω => (st ω i).2)
    envelope (fun i ω => history_subset _ _ _ _ _ i) (weight q) (weight_nonneg q h₀ h₁)
    (rate_nonneg q h₀ h₁) hQ hp (joint q)
  simpa only [Nat.cast_pow] using bound

end NibbleSquareEnvelope

end FourFiveColouring
