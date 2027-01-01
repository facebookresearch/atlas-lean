/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.FourFiveColouring.SharedRowCharge
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A simultaneous probability bound on common single-blocker rows at support-disjoint roots.
The historical sample controls every old matching inside it, without conditioning new flags
on actual survival. -/

@[expose] public section

namespace FourFiveColouring

namespace DisjointPairEnvelope

open Finset FiniteNibble HistoryUnion HistoricalEnvelope MarkedTriangleIncidence AlternatingSquare
open SharedRowCharge TwinSquareRows

/-- **Cutoff for common blockers of disjoint roots.** For $n>0$ vertices and twin-diagram
coefficient $F(Q)$, take $24576n^2+3F(Q)n^3/\sqrt n$. At $n=0$, the quotient by $\sqrt n$ is
zero by the convention for real division, so the cutoff is zero.

Source: [F. Joos and D. Mubayi, *Ramsey theory constructions from hypergraph matchings*
(§2, conflict systems and Theorem 2.1)][joosMubayi2024] for the application; the formulation here is
derived. -/
noncomputable def threshold (n : ℕ) (Q : ℝ) := 24576 * (n : ℝ) ^ 2 +
  3 * (factor Q * (n : ℝ) ^ 3 / Real.sqrt n)

/-- **Finite union bound with a covering event.** In a nonnegatively weighted finite space,
suppose an event implies that some test indexed by $i\in S$ fails, and each such failure has mass
at most $p$. The mass of the event is at most $|S|p$.

Source: [F. Joos and D. Mubayi, *Ramsey theory constructions from hypergraph matchings*
(§2, conflict systems and Theorem 2.1)][joosMubayi2024] for the application; the formulation here is
derived. -/
theorem union_mass {Ω ι : Type*} [Fintype Ω] (S : Finset ι) (A : Ω → Prop)
    (bad : ι → Ω → Prop) (w : Ω → ℝ) (hw : ∀ ω, 0 ≤ w ω) (p : ℝ)
    (hit : ∀ ω, A ω → ∃ i ∈ S, bad i ω) (tail : ∀ i ∈ S, mass w (bad i) ≤ p) :
    mass w A ≤ S.card * p := by
  classical
  calc
    _ ≤ ∑ ω, ∑ i ∈ S, if bad i ω then w ω else 0 := by
      unfold mass
      apply sum_le_sum
      intro ω _
      have pos (i : ι) : 0 ≤ (if bad i ω then w ω else 0) := by
        split <;> first | exact hw ω | rfl
      split
      · rename_i ha
        obtain ⟨i,hi,hb⟩ := hit ω ha
        exact (ite_eq_left (t := w ω) (e := 0) hb).symm.le.trans
          (single_le_sum (fun j _ => pos j) hi)
      · exact sum_nonneg fun i _ => pos i
    _ = ∑ i ∈ S, mass w (bad i) := sum_comm
    _ ≤ ∑ _i ∈ S, p := sum_le_sum tail
    _ = _ := by simp

/- Except with mass $3/n^6$, every pair of support-disjoint roots in the initial catalogue
has small common blocker row for every matching contained in a Bernoulli historical envelope
and every choice of live set. -/
private theorem pair_bound {V C Ω : Type*} [Fintype V] [Fintype C] [Fintype Ω] [DecidableEq V]
    [DecidableEq C] (B : Finset (Label V C)) (hk : Fintype.card C ≤ Fintype.card V)
    (hn : 0 < Fintype.card V)
    (X : Ω → Finset (Label V C)) (w : Ω → ℝ) (hw : ∀ ω, 0 ≤ w ω) {p Q : ℝ}
    (hp : 0 ≤ p) (hQ : 1 ≤ Q) (hprob : p * (Fintype.card V : ℝ) ^ 3 ≤ Q)
    (hlaw : ∀ S : Finset (Label V C), (∑ ω, if S ⊆ X ω then w ω else 0) = p ^ S.card) :
    let n := Fintype.card V
    let s := (chart V C).support
    mass w (fun ω => ∃ e ∈ B, ∃ a ∈ B, Disjoint (s e) (s a) ∧ ∃ M H,
      Matching s M ∧ M ⊆ X ω ∧ threshold n Q <
        ((killers s (system B) M H e ∩ killers s (system B) M H a).card : ℝ)) ≤
      3 / (n : ℝ) ^ 6 := by
  classical
  let n := Fintype.card V
  let s := (chart V C).support
  let P := (B ×ˢ B).filter fun t => Disjoint (s t.1) (s t.2)
  let grades : Finset ℕ := {2,3,4}
  let U := P ×ˢ grades
  let θ := factor Q * (n : ℝ) ^ 3 / Real.sqrt n
  let bad (i : (Label V C × Label V C) × ℕ) (ω : Ω) := θ ≤ tally B (X ω) i.1.1 i.1.2 i.2
  have bh (i : (Label V C × Label V C) × ℕ) (hi : i ∈ U) : mass w (bad i) ≤ 1 / (n : ℝ) ^ 16 := by
    obtain ⟨hp',hg⟩ := mem_product.mp hi
    have hd := (mem_filter.mp hp').2
    simp only [grades,mem_insert,mem_singleton] at hg
    exact tail B hk hn hd i.2 (by omega) (by omega) X w hw hp hQ hprob hlaw
  have count : U.card ≤ 3 * n ^ 10 := by
    have hg : grades.card = 3 := by decide
    have hB := NibbleSquareEnvelope.catalogue_bound B hk
    have hP := (card_filter_le .. : P.card ≤ (B ×ˢ B).card).trans_eq (card_product ..)
    rw [show U.card = P.card * grades.card from card_product ..,hg]
    exact (Nat.mul_le_mul_right _ (hP.trans (Nat.mul_le_mul hB hB))).trans_eq (by dsimp [n]; ring)
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  apply le_trans (union_mass U _ bad w hw (1 / (n : ℝ) ^ 16) ?_ bh)
  · calc
      _ ≤ (3 * (n : ℝ) ^ 10) * (1 / (n : ℝ) ^ 16) := mul_le_mul_of_nonneg_right
        (by exact_mod_cast count) (by positivity)
      _ = _ := by field_simp; ring
  · rintro ω ⟨e,he,a,ha,hd,M,H,hm,hX,hbad⟩
    have h := bound B M H (X ω) hm hX hk hd
    have h' : ((killers s (system B) M H e ∩ killers s (system B) M H a).card : ℝ) ≤
        24576 * (n : ℝ) ^ 2 + tally B (X ω) e a 2 + tally B (X ω) e a 3 + tally B (X ω) e a 4 :=
      by exact_mod_cast h
    have incl (k : ℕ) (hkg : k ∈ grades) (hv : θ ≤ tally B (X ω) e a k) :
        ∃ i ∈ U, bad i ω := ⟨((e,a),k),mem_product.mpr
          ⟨mem_filter.mpr ⟨mem_product.mpr ⟨he,ha⟩,hd⟩,hkg⟩,hv⟩
    by_cases h2 : θ ≤ tally B (X ω) e a 2
    · exact incl 2 (by decide) h2
    by_cases h3 : θ ≤ tally B (X ω) e a 3
    · exact incl 3 (by decide) h3
    apply incl 4 (by decide)
    change 24576 * (n : ℝ) ^ 2 + 3 * θ < _ at hbad
    linarith

private theorem invariant {E V : Type*} [DecidableEq E] (s : E → Finset V)
    (C : Finset (Finset E)) (hC : ∀ U ∈ C, U.card = 4) (B : Finset E) {T : ℕ}
    (ω : E → Fin T → Bool) (Z : ℕ → Finset E) (i : ℕ) :
    let p := state s C B Z ω i
    Matching s p.1 ∧ Eligible s C p.1 p.2 := by
  induction i with
  | zero =>
    constructor
    · intro e he; exact (notMem_empty e he).elim
    · intro e _
      refine ⟨notMem_empty _,fun f hf => (notMem_empty f hf).elim,?_⟩
      intro U hu he hsub
      have h := card_le_card hsub
      have h₄ := hC U hu
      have pos : (U.erase e).card = 3 := by rw [card_erase_of_mem he,h₄]
      simp only [state,card_empty,pos] at h
      omega
  | succ i ih =>
    apply matching_step _ _ _ _ _ _ ih.1 ih.2
    unfold activate
    split
    · exact filter_subset ..
    · exact empty_subset _

/-- **Simultaneous bound for common blockers.** Let $n>0$, with at most $n$ colours, deterministic
rates $0\leq q_t\leq1$ and $n^3\sum_tq_t\leq Q$, $Q\geq1$. For arbitrary table-dependent dummy
deletions, the probability that any support-disjoint pair of catalogue roots in any round has more
than the common-blocker cutoff is at most $3/n^6$.

Source: [F. Joos and D. Mubayi, *Ramsey theory constructions from hypergraph matchings*
(§2, conflict systems and Theorem 2.1)][joosMubayi2024] for the application; the formulation here is
derived. -/
theorem process {V C : Type*} [Fintype V] [Fintype C] [DecidableEq V] [DecidableEq C]
    [Fintype (Label V C)] (B : Finset (Label V C)) (hk : Fintype.card C ≤ Fintype.card V)
    (hn : 0 < Fintype.card V) {T : ℕ} (q : Fin T → ℝ) (h₀ : ∀ t, 0 ≤ q t) (h₁ : ∀ t, q t ≤ 1)
    {Q : ℝ} (hQ : 1 ≤ Q) (hsum : (∑ t, q t) * (Fintype.card V : ℝ) ^ 3 ≤ Q)
    (Z : (Label V C → Fin T → Bool) → ℕ → Finset (Label V C)) :
    let n := Fintype.card V
    let s := (chart V C).support
    let st := fun ω => state s (system B) B (Z ω) ω
    mass (weight q) (fun ω => ∃ e ∈ B, ∃ a ∈ B, Disjoint (s e) (s a) ∧ ∃ i : ℕ,
      threshold n Q < ((killers s (system B) (st ω i).1 (st ω i).2 e ∩
        killers s (system B) (st ω i).1 (st ω i).2 a).card : ℝ)) ≤ 3 / (n : ℝ) ^ 6 := by
  classical
  let s := (chart V C).support
  let st := fun ω => state s (system B) B (Z ω) ω
  have hp := (mul_le_mul_of_nonneg_right (rate_le_sum q h₀ h₁)
    (by positivity : 0 ≤ (Fintype.card V : ℝ) ^ 3)).trans hsum
  have pb := pair_bound B hk hn envelope (weight q) (weight_nonneg q h₀ h₁) (rate_nonneg q h₀ h₁)
    hQ hp (joint q)
  unfold mass at pb ⊢
  refine (sum_le_sum fun ω _ => ?_).trans pb
  split
  · rename_i h
    obtain ⟨e,he,a,ha,hd,i,hi⟩ := h
    have hm := invariant s (system B) (fun _ h => uniform B h) B ω (Z ω) i
    split
    · exact le_rfl
    · rename_i nope
      exact (nope ⟨e,he,a,ha,hd,(st ω i).1,(st ω i).2,hm.1,history_subset _ _ _ _ _ i,hi⟩).elim
  · split <;> first | exact weight_nonneg q h₀ h₁ _ | rfl

end DisjointPairEnvelope

end FourFiveColouring
