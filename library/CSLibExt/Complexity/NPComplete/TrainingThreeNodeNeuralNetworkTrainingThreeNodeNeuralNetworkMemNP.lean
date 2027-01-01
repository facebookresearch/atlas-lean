/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.TrainingThreeNodeNeuralNetworkDefs
public import CSLibExt.Computability.CookLevin
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLists
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier
import MathlibExt.Analysis.Convex.RationalLinearFeasibilityBound
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Nat.Cast.Field
import Mathlib.Data.Rat.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# TRAINING A 3-NODE NEURAL NETWORK belongs to NP

This module proves `trainingThreeNodeNeuralNetwork_mem_NP`.

The typed verifier reads two hidden nodes and a four-bit output table. Each hidden weight and
threshold is the difference of two naturals. The verifier pairs input bits with weights, ignores
unmatched entries and sums the two parts separately for the bits set to `true`. It checks that
each example has `n` inputs, that the table is neither XOR nor XNOR and that the table applied to
the two hidden outputs gives the label on every example.

Every table other than XOR and XNOR is a threshold function on `±1` inputs. Conversely, given a
well-formed training set fitted by a real network, shifting and scaling gives each hidden node
margin at least one on the examples. For a nonempty set,
`MathlibExt.Analysis.Convex.LPBasic.exists_rat_nonneg_mulVec_eq_size_le` supplies rational
solutions, clearing denominators gives integer weights and thresholds, and one example bounds `n`
by the encoded instance length. For an empty set we use empty weight lists instead. In both cases
`complete` constructs an accepted witness of encoded length at most `10000 * (L + 1) ^ 4`, where
`L` is the canonical instance encoding length.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.TrainingThreeNodeNeuralNetwork

open Cslib.MachineLearning.Perceptron (sign)

open BitstringEncoding
open Cslib.Complexity.PolynomialEncoding FrameLoop

section Helpers

private abbrev Z := ℕ × ℕ
private abbrev Row := List Bool × Bool
private abbrev Inst := TrainingThreeNodeNeuralNetworkInstance
private abbrev Node := List Z × Z
private abbrev Table := Bool × Bool × Bool × Bool
private abbrev Cert := Node × Node × Table

/-- The integer `a - b` represented by a pair `(a, b)` of naturals. -/
private def intOf (p : Z) : ℤ := (p.1 : ℤ) - p.2

/-! ### Dot products with a bit vector -/

private def dotW (sel : Z → ℕ) (bs : List Bool) (N : List Z) : ℕ :=
  ((bs.zip N).map fun p => if p.1 then sel p.2 else 0).sum

private lemma dot_int (bs : List Bool) (N : List Z) :
    (dotW Prod.fst bs N : ℤ) - dotW Prod.snd bs N =
      ∑ j : Fin bs.length, if bs.getD j false then intOf (N.getD j (0, 0)) else 0 := by
  induction bs generalizing N with
  | nil => simp [dotW]
  | cons b bs ih =>
    have h1 : ∀ j : ℕ, N.getD (j + 1) (0, 0) = N.tail.getD j (0, 0) := by
      intro j
      cases N <;> simp
    have h2 : N.getD 0 (0, 0) = N.headD (0, 0) := by cases N <;> simp
    have hs := Fin.sum_univ_succ (n := bs.length) fun j : Fin (bs.length + 1) =>
      if (b :: bs).getD j false then intOf (N.getD j (0, 0)) else 0
    rw [show (∑ j : Fin (b :: bs).length,
      if (b :: bs).getD j false then intOf (N.getD j (0, 0)) else 0) = _ from hs]
    simp only [Fin.val_zero, Fin.val_succ, List.getD_cons_zero, List.getD_cons_succ, h1, h2]
    rw [← ih N.tail]
    cases N <;> cases b <;> simp [dotW, intOf]
    ring

private lemma dot_int' (n : ℕ) (bs : List Bool) (N : List Z) (hl : bs.length = n) :
    (dotW Prod.fst bs N : ℤ) - dotW Prod.snd bs N =
      ∑ j : Fin n, if bs.getD j false then intOf (N.getD j (0, 0)) else 0 := by
  subst hl
  exact dot_int bs N

/-- The hidden output of a node with integer weights `N` and threshold `T` on the bits `bs`. -/
private def hidSem (N : List Z) (T : Z) (bs : List Bool) : Bool :=
  decide (T.1 + dotW Prod.snd bs N < T.2 + dotW Prod.fst bs N)

private lemma hidSem_int (n : ℕ) (N : List Z) (T : Z) (bs : List Bool) (hl : bs.length = n) :
    hidSem N T bs = decide (intOf T <
      ∑ j : Fin n, if bs.getD j false then intOf (N.getD j (0, 0)) else 0) := by
  rw [← dot_int' n bs N hl]
  unfold hidSem intOf
  apply decide_eq_decide.mpr
  omega

private lemma hidSem_real (n : ℕ) (N : List Z) (T : Z) (bs : List Bool) (hl : bs.length = n) :
    hidSem N T bs = decide ((intOf T : ℝ) <
      (fun j : Fin n => (intOf (N.getD j (0, 0)) : ℝ)) ⬝ᵥ inputs n bs) := by
  rw [hidSem_int n N T bs hl]
  have e : (fun j : Fin n => (intOf (N.getD j (0, 0)) : ℝ)) ⬝ᵥ inputs n bs =
      ((∑ j : Fin n, if bs.getD j false then intOf (N.getD j (0, 0)) else 0 : ℤ) : ℝ) := by
    simp only [dotProduct, inputs]
    push_cast
    refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs <;> simp
  rw [e]
  exact decide_eq_decide.mpr Int.cast_lt.symm

private lemma threshold_eq {m : ℕ} (a : Fin m → ℝ) (t : ℝ) (z : Fin m → ℝ) :
    threshold a t z = (sign (decide (t < a ⬝ᵥ z)) : ℝ) := by
  unfold threshold sign
  by_cases h : t < a ⬝ᵥ z <;> simp [h]

private lemma sign_inj {u v : Bool} (h : (sign u : ℝ) = sign v) : u = v := by
  cases u <;> cases v <;> first | rfl | (norm_num [sign] at h)

/-! ### The output node -/

/-- The truth table of XOR or of XNOR. -/
private abbrev XorLike (g : Bool → Bool → Bool) : Prop :=
  g true true = g false false ∧ g true false = g false true ∧ g true true ≠ g true false

/-- Every truth table other than XOR and XNOR is computed by a threshold node on `±1` inputs. -/
private lemma realize (g : Bool → Bool → Bool) (hg : ¬ XorLike g) :
    ∃ c : Fin 2 → ℝ, ∃ c₀ : ℝ, ∀ u v : Bool,
      threshold c c₀ ![sign u, sign v] = (sign (g u v) : ℝ) := by
  refine ⟨![((sign (g true true) : ℝ) + sign (g true false) - sign (g false true) -
      sign (g false false)) / 4,
    ((sign (g true true) : ℝ) - sign (g true false) + sign (g false true) -
      sign (g false false)) / 4],
    -((sign (g true true) : ℝ) + sign (g true false) + sign (g false true) +
      sign (g false false)) / 4, fun u v => ?_⟩
  rw [threshold_eq]
  congr 1
  revert hg
  unfold XorLike
  cases u <;> cases v
  all_goals
    generalize g true true = p
    generalize g true false = q
    generalize g false true = r
    generalize g false false = s
    cases p <;> cases q <;> cases r <;> cases s <;> norm_num [sign, dotProduct, Fin.sum_univ_two]

/-- The truth table of a real threshold node on `±1` inputs. -/
private noncomputable def gOf (c : Fin 2 → ℝ) (c₀ : ℝ) (u v : Bool) : Bool :=
  decide (c₀ < c ⬝ᵥ ![sign u, sign v])

private lemma gOf_not_xor (c : Fin 2 → ℝ) (c₀ : ℝ) : ¬ XorLike (gOf c c₀) := by
  have k : ∀ u v : Bool, gOf c c₀ u v = true ↔
      c₀ < c 0 * (if u then 1 else -1) + c 1 * (if v then 1 else -1) := by
    intro u v
    simp [gOf, dotProduct, Fin.sum_univ_two, sign]
  have s11 := k true true
  have s10 := k true false
  have s01 := k false true
  have s00 := k false false
  rintro ⟨h1, h2, h3⟩
  rw [← h1] at s00
  rw [← h2] at s01
  cases hb : gOf c c₀ true true <;> cases hb' : gOf c c₀ true false <;>
    simp only [hb, hb'] at s11 s00 s10 s01 h3 <;> simp at s11 s00 s10 s01 h3 <;> linarith

/-! ### Short integer weights -/

private def featZ (n : ℕ) (bs : List Bool) (o : Option (Fin n)) : ℤ :=
  o.elim (-1) fun j => if bs.getD j false then 1 else 0

private lemma featZ_abs (n : ℕ) (bs : List Bool) (o : Option (Fin n)) :
    |featZ n bs o| ≤ 1 := by
  cases o with
  | none => simp [featZ]
  | some j =>
    simp only [featZ, Option.elim]
    split_ifs <;> simp

private lemma sum_feat_real (n : ℕ) (bs : List Bool) (v : Option (Fin n) → ℝ) :
    ∑ o, v o * (featZ n bs o : ℝ) = (fun j => v (some j)) ⬝ᵥ inputs n bs - v none := by
  rw [Fintype.sum_option]
  simp only [featZ, Option.elim, dotProduct, inputs]
  push_cast
  ring

private lemma sum_feat_int (n : ℕ) (bs : List Bool) (V : Option (Fin n) → ℤ) :
    ∑ o, V o * featZ n bs o =
      (∑ j : Fin n, if bs.getD j false then V (some j) else 0) - V none := by
  rw [Fintype.sum_option]
  simp only [featZ, Option.elim, mul_ite, mul_one, mul_zero, mul_neg]
  ring

private lemma exists_margin (rows : List Row) (f : Row → ℝ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ e ∈ rows, 0 < f e → δ ≤ f e := by
  induction rows with
  | nil => exact ⟨1, one_pos, by simp⟩
  | cons e rows ih =>
    obtain ⟨δ, hδ, h⟩ := ih
    by_cases he : 0 < f e
    · refine ⟨min δ (f e), lt_min hδ he, fun e' he' hp => ?_⟩
      rcases List.mem_cons.1 he' with rfl | he'
      · exact min_le_right _ _
      · exact (min_le_left _ _).trans (h e' he' hp)
    · refine ⟨δ, hδ, fun e' he' hp => ?_⟩
      rcases List.mem_cons.1 he' with rfl | he'
      · exact absurd hp he
      · exact h e' he' hp

private lemma exists_real (n : ℕ) (rows : List Row) (a : Fin n → ℝ) (t : ℝ) :
    ∃ v : Option (Fin n) → ℝ, ∀ e ∈ rows,
      (t < a ⬝ᵥ inputs n e.1 → 1 ≤ ∑ o, v o * (featZ n e.1 o : ℝ)) ∧
      (¬ t < a ⬝ᵥ inputs n e.1 → ∑ o, v o * (featZ n e.1 o : ℝ) ≤ -1) := by
  obtain ⟨δ, hδ, hm⟩ := exists_margin rows fun e => a ⬝ᵥ inputs n e.1 - t
  refine ⟨fun o => o.elim (2 / δ * t + 1) fun j => 2 / δ * a j, fun e he => ?_⟩
  rw [sum_feat_real]
  simp only [Option.elim]
  have hsc : (fun j => 2 / δ * a j) ⬝ᵥ inputs n e.1 = 2 / δ * (a ⬝ᵥ inputs n e.1) := by
    simp only [dotProduct, Finset.mul_sum, mul_assoc]
  rw [hsc]
  have key : 2 / δ * (a ⬝ᵥ inputs n e.1) - (2 / δ * t + 1) =
      2 / δ * (a ⬝ᵥ inputs n e.1 - t) - 1 := by ring
  rw [key]
  constructor
  · intro h
    have h1 := hm e he (by linarith)
    have h2 : 2 ≤ 2 / δ * (a ⬝ᵥ inputs n e.1 - t) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hδ]
      linarith
    linarith
  · intro h
    have h2 : 2 / δ * (a ⬝ᵥ inputs n e.1 - t) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith [not_lt.mp h])
    linarith

private def sgZ (b : Bool) : ℤ := if b then 1 else -1

private abbrev Idx (n m : ℕ) := (Option (Fin n) ⊕ Option (Fin n)) ⊕ Fin m

private theorem exists_rat (n : ℕ) (rows : List Row) (σ : Row → Bool)
    (v : Option (Fin n) → ℝ)
    (hv : ∀ e ∈ rows, (σ e = true → 1 ≤ ∑ o, v o * (featZ n e.1 o : ℝ)) ∧
      (σ e = false → ∑ o, v o * (featZ n e.1 o : ℝ) ≤ -1)) :
    ∃ q : Idx n rows.length → ℚ, (∀ e ∈ rows,
      (σ e = true →
        1 ≤ ∑ o, (q (.inl (.inl o)) - q (.inl (.inr o))) * (featZ n e.1 o : ℚ)) ∧
      (σ e = false →
        ∑ o, (q (.inl (.inl o)) - q (.inl (.inr o))) * (featZ n e.1 o : ℚ) ≤ -1)) ∧
      ∀ k, (q k).num.natAbs.size ≤ (2 * n + 2 * rows.length + 4) ^ 2 ∧
        (q k).den.size ≤ (2 * n + 2 * rows.length + 4) ^ 2 := by
  classical
  let A : Matrix (Fin rows.length) (Idx n rows.length) ℤ := fun k i =>
    Sum.elim (Sum.elim (fun o => featZ n (rows[k.1]'k.2).1 o)
      (fun o => -featZ n (rows[k.1]'k.2).1 o))
      (fun k' => if k' = k then -sgZ (σ (rows[k.1]'k.2)) else 0) i
  let b : Fin rows.length → ℤ := fun k => sgZ (σ (rows[k.1]'k.2))
  have hsg : ∀ c, |sgZ c| ≤ 1 := by intro c; cases c <;> simp [sgZ]
  have hA : ∀ k i, |A k i| ≤ 2 ^ 0 := by
    intro k i
    rcases i with (o | o) | k'
    · simpa [A] using featZ_abs n (rows[k.1]'k.2).1 o
    · simpa [A] using featZ_abs n (rows[k.1]'k.2).1 o
    · simp only [A, Sum.elim_inr]
      split_ifs
      · simpa using hsg (σ (rows[k.1]'k.2))
      · simp
  have hb : ∀ k, |b k| ≤ 2 ^ 0 := fun k => by simpa using hsg (σ (rows[k.1]'k.2))
  let xR : Idx n rows.length → ℝ :=
    Sum.elim (Sum.elim (fun o => max (v o) 0) (fun o => max (-v o) 0))
      (fun k => (sgZ (σ (rows[k.1]'k.2)) : ℝ) *
        ∑ o, v o * (featZ n (rows[k.1]'k.2).1 o : ℝ) - 1)
  have hx : 0 ≤ xR := by
    rintro ((o | o) | k)
    · exact le_max_right _ _
    · exact le_max_right _ _
    · change 0 ≤ (sgZ (σ (rows[k.1]'k.2)) : ℝ) *
        ∑ o, v o * (featZ n (rows[k.1]'k.2).1 o : ℝ) - 1
      have h := hv (rows[k.1]'k.2) (List.getElem_mem _)
      cases hc : σ (rows[k.1]'k.2)
      · have h2 := h.2 hc
        simp only [sgZ, Bool.false_eq_true, ↓reduceIte]
        push_cast
        linarith
      · have h2 := h.1 hc
        simp only [sgZ, ↓reduceIte]
        push_cast
        linarith
  have hAx : (A.map (Int.cast : ℤ → ℝ)).mulVec xR = fun k => (b k : ℝ) := by
    funext k
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply]
    simp only [Fintype.sum_sum_type, A, xR, b, Sum.elim_inl, Sum.elim_inr]
    rw [Fintype.sum_eq_single k (fun k' hk' => by simp [hk'])]
    have key : ∀ o, ((featZ n (rows[k.1]'k.2).1 o : ℤ) : ℝ) * max (v o) 0 +
        ((-featZ n (rows[k.1]'k.2).1 o : ℤ) : ℝ) * max (-v o) 0 =
        v o * featZ n (rows[k.1]'k.2).1 o := by
      intro o
      rcases le_total (v o) 0 with h | h
      · rw [max_eq_right h, max_eq_left (neg_nonneg.mpr h)]
        push_cast
        ring
      · rw [max_eq_left h, max_eq_right (neg_nonpos.mpr h)]
        push_cast
        ring
    rw [← Finset.sum_add_distrib, Finset.sum_congr rfl fun o _ => key o]
    cases σ (rows[k.1]'k.2) <;>
      simp only [sgZ, Bool.false_eq_true, ↓reduceIte] <;>
      push_cast <;> ring
  obtain ⟨q, hq0, hq, hqs⟩ :=
    MathlibExt.Analysis.Convex.LPBasic.exists_rat_nonneg_mulVec_eq_size_le A b 0 hA hb hx hAx
  have hcard : Fintype.card (Idx n rows.length) + Fintype.card (Fin rows.length) + 0 + 2 =
      2 * n + 2 * rows.length + 4 := by
    simp only [Fintype.card_sum, Fintype.card_option, Fintype.card_fin]
    ring
  refine ⟨q, fun e he => ?_, fun k => by rw [← hcard]; exact hqs k⟩
  obtain ⟨r, hr, rfl⟩ := List.getElem_of_mem he
  have hq' := congrFun hq ⟨r, hr⟩
  simp only [Matrix.mulVec, dotProduct, Matrix.map_apply] at hq'
  simp only [Fintype.sum_sum_type, A, b, Sum.elim_inl, Sum.elim_inr] at hq'
  rw [Fintype.sum_eq_single (⟨r, hr⟩ : Fin rows.length) (fun k' hk' => by simp [hk'])] at hq'
  have hslack : 0 ≤ q (.inr ⟨r, hr⟩) := hq0 _
  have hsum : ∑ o, (q (.inl (.inl o)) - q (.inl (.inr o))) * (featZ n rows[r].1 o : ℚ) =
      ∑ o, ((featZ n rows[r].1 o : ℤ) : ℚ) * q (.inl (.inl o)) +
        ∑ o, -((featZ n rows[r].1 o : ℤ) : ℚ) * q (.inl (.inr o)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun o _ => ?_
    ring
  rw [hsum]
  cases hc : σ rows[r]
  · rw [hc] at hq'
    simp only [sgZ, Bool.false_eq_true, ↓reduceIte] at hq'
    push_cast at hq'
    exact ⟨fun h => absurd h (by simp), fun _ => by linarith⟩
  · rw [hc] at hq'
    simp only [sgZ, ↓reduceIte] at hq'
    push_cast at hq'
    exact ⟨fun _ => by linarith, fun h => absurd h (by simp)⟩

private theorem exists_int {ι : Type} [Fintype ι] (q : ι → ℚ) (L : ℕ)
    (hq : ∀ k, (q k).num.natAbs.size ≤ L ∧ (q k).den.size ≤ L) :
    ∃ D : ℕ, 0 < D ∧ ∃ z : ι → ℤ, ∀ k, (z k : ℚ) = q k * D ∧
      (z k).natAbs < 2 ^ (Fintype.card ι * L + L) := by
  let D : ℕ := ∏ k, (q k).den
  have hD : 0 < D := Finset.prod_pos fun k _ => (q k).den_pos
  have hdvd : ∀ k, (q k).den ∣ D := fun k => Finset.dvd_prod_of_mem _ (Finset.mem_univ k)
  have hden : ∀ k, (q k).den < 2 ^ L := fun k => Nat.size_le.mp (hq k).2
  have hnum : ∀ k, (q k).num.natAbs < 2 ^ L := fun k => Nat.size_le.mp (hq k).1
  have hDle : D ≤ 2 ^ (Fintype.card ι * L) := by
    calc D ≤ (2 ^ L) ^ (Finset.univ : Finset ι).card :=
          Finset.prod_le_pow_card _ _ _ fun k _ => (hden k).le
      _ = 2 ^ (Fintype.card ι * L) := by rw [Finset.card_univ, ← pow_mul, mul_comm]
  refine ⟨D, hD, fun k => (q k).num * ((D / (q k).den : ℕ) : ℤ), fun k => ⟨?_, ?_⟩⟩
  · have hd : ((q k).den : ℚ) ≠ 0 := by exact_mod_cast (q k).den_ne_zero
    rw [Int.cast_mul, Int.cast_natCast, Nat.cast_div (hdvd k) hd]
    conv_rhs => rw [← Rat.num_div_den (q k)]
    ring
  · rw [Int.natAbs_mul, Int.natAbs_natCast, pow_add, mul_comm (2 ^ (Fintype.card ι * L))]
    have h2 : (q k).num.natAbs * (D / (q k).den) ≤
        (q k).num.natAbs * 2 ^ (Fintype.card ι * L) :=
      Nat.mul_le_mul_left _ ((Nat.div_le_self D (q k).den).trans hDle)
    have h3 : (q k).num.natAbs * 2 ^ (Fintype.card ι * L) < 2 ^ L * 2 ^ (Fintype.card ι * L) :=
      Nat.mul_lt_mul_of_pos_right (hnum k) (by positivity)
    exact lt_of_le_of_lt h2 h3

private def toZ (z : ℤ) : Z := (z.toNat, (-z).toNat)

private lemma intOf_toZ (z : ℤ) : intOf (toZ z) = z := Int.toNat_sub_toNat_neg z

private lemma toZ_size (z : ℤ) (K : ℕ) (h : z.natAbs < 2 ^ K) :
    (toZ z).1.size ≤ K ∧ (toZ z).2.size ≤ K := by
  have t1 : z.toNat ≤ z.natAbs := by omega
  have t2 : (-z).toNat ≤ z.natAbs := by omega
  exact ⟨Nat.size_le.mpr (t1.trans_lt h), Nat.size_le.mpr (t2.trans_lt h)⟩

/-- The bit-size bound on the integers of a short node certificate. -/
private abbrev nodeBound (n m : ℕ) : ℕ :=
  (2 * n + 2 + m) * (2 * n + 2 * m + 4) ^ 2 + (2 * n + 2 * m + 4) ^ 2 + 1

private theorem exists_node (n : ℕ) (rows : List Row) (hlen : ∀ e ∈ rows, e.1.length = n)
    (a : Fin n → ℝ) (t : ℝ) :
    ∃ N : List Z, ∃ T : Z, N.length = n ∧
      (∀ z ∈ T :: N, z.1.size ≤ nodeBound n rows.length ∧ z.2.size ≤ nodeBound n rows.length) ∧
      ∀ e ∈ rows, hidSem N T e.1 = decide (t < a ⬝ᵥ inputs n e.1) := by
  obtain ⟨v, hv⟩ := exists_real n rows a t
  obtain ⟨q, hq, hqs⟩ := exists_rat n rows (fun e => decide (t < a ⬝ᵥ inputs n e.1)) v
    (fun e he => ⟨fun h => (hv e he).1 (of_decide_eq_true h),
      fun h => (hv e he).2 (of_decide_eq_false h)⟩)
  obtain ⟨D, hD, z, hz⟩ := exists_int q _ hqs
  have hcard : Fintype.card (Idx n rows.length) = 2 * n + 2 + rows.length := by
    simp only [Fintype.card_sum, Fintype.card_option, Fintype.card_fin]
    ring
  let V : Option (Fin n) → ℤ := fun o => z (.inl (.inl o)) - z (.inl (.inr o))
  have hV : ∀ o, (V o : ℚ) = (q (.inl (.inl o)) - q (.inl (.inr o))) * D := by
    intro o
    simp only [V]
    push_cast
    rw [(hz _).1, (hz _).1]
    ring
  have hVabs : ∀ o, (V o).natAbs < 2 ^ (nodeBound n rows.length) := by
    intro o
    have h1 := Int.natAbs_sub_le (z (.inl (.inl o))) (z (.inl (.inr o)))
    have h2 := (hz (.inl (.inl o))).2
    have h3 := (hz (.inl (.inr o))).2
    rw [hcard] at h2 h3
    have hK : 2 ^ (nodeBound n rows.length) = 2 ^ ((2 * n + 2 + rows.length) *
        (2 * n + 2 * rows.length + 4) ^ 2 + (2 * n + 2 * rows.length + 4) ^ 2) * 2 :=
      pow_succ _ _
    rw [hK]
    simp only [V]
    omega
  refine ⟨List.ofFn fun j => toZ (V (some j)), toZ (V none), by simp, ?_, fun e he => ?_⟩
  · intro w hw
    rcases List.mem_cons.1 hw with rfl | hw
    · exact toZ_size _ _ (hVabs none)
    · obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hw
      exact toZ_size _ _ (hVabs (some j))
  · have hl := hlen e he
    rw [hidSem_int n _ _ e.1 hl, intOf_toZ]
    have hget : ∀ j : Fin n,
        intOf ((List.ofFn fun j => toZ (V (some j))).getD j (0, 0)) = V (some j) := by
      intro j
      rw [List.getD_eq_getElem _ _ (by simp)]
      simp [intOf_toZ]
    simp only [hget]
    have hsum := sum_feat_int n e.1 V
    have hq' := hq e he
    have hcast : ((∑ o, V o * featZ n e.1 o : ℤ) : ℚ) =
        D * ∑ o, (q (.inl (.inl o)) - q (.inl (.inr o))) * (featZ n e.1 o : ℚ) := by
      push_cast
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun o _ => ?_
      rw [hV]
      ring
    have hDq : (0 : ℚ) < D := by exact_mod_cast hD
    by_cases ht : t < a ⬝ᵥ inputs n e.1
    · have h1 := hq'.1 (decide_eq_true ht)
      have h4 : (0 : ℚ) < ((∑ o, V o * featZ n e.1 o : ℤ) : ℚ) := by
        rw [hcast]
        nlinarith
      have h5 : 0 < ∑ o, V o * featZ n e.1 o := by exact_mod_cast h4
      rw [decide_eq_true ht]
      apply decide_eq_true
      linarith
    · have h1 := hq'.2 (decide_eq_false ht)
      have h4 : ((∑ o, V o * featZ n e.1 o : ℤ) : ℚ) < 0 := by
        rw [hcast]
        nlinarith
      have h5 : ∑ o, V o * featZ n e.1 o < 0 := by exact_mod_cast h4
      rw [decide_eq_false ht]
      apply decide_eq_false
      linarith

/-! ### The verifier -/

/-- Look up the output bit for the pair of hidden outputs `(u, v)` in the table `k`. -/
private def gSem (k : Table) (u v : Bool) : Bool :=
  if u then (if v then k.1 else k.2.1) else (if v then k.2.2.1 else k.2.2.2)

private def check (p : Inst × Cert) : Bool :=
  let rows := p.1.2
  let left := p.2.1
  let right := p.2.2.1
  let table := gSem p.2.2.2
  (rows.all fun e => decide (e.1.length = p.1.1)) && !decide (XorLike table) &&
    rows.all fun e => decide (table (hidSem left.1 left.2 e.1) (hidSem right.1 right.2 e.1) = e.2)

attribute [local fun_prop] PolyRaw.listSum PolyRaw.zip

private lemma polyCheck : PolyRaw check := by
  unfold check
  simp only [XorLike, gSem, hidSem, dotW, ne_eq, Bool.decide_and, decide_not,
    Bool.false_eq_true, ↓reduceIte]
  fun_prop

private lemma check_iff (n : ℕ) (rows : List Row) (N1 N2 : List Z) (T1 T2 : Z) (k : Table) :
    check ((n, rows), (N1, T1), (N2, T2), k) = true ↔
      ((∀ e ∈ rows, e.1.length = n) ∧ ¬ XorLike (gSem k)) ∧
      ∀ e ∈ rows, gSem k (hidSem N1 T1 e.1) (hidSem N2 T2 e.1) = e.2 := by
  simp only [check, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
    List.all_eq_true, decide_eq_true_eq]

/-! ### Soundness -/

private lemma sound (i : Inst) (w : Cert) (h : check (i, w) = true) :
    WellFormed i ∧ TrainingThreeNodeNeuralNetworkFeasible i := by
  obtain ⟨n, rows⟩ := i
  obtain ⟨⟨N1, T1⟩, ⟨N2, T2⟩, k⟩ := w
  obtain ⟨⟨hlen, hx⟩, hrow⟩ := (check_iff ..).mp h
  obtain ⟨c, c₀, hcc⟩ := realize (gSem k) hx
  refine ⟨hlen, fun j => (intOf (N1.getD j (0, 0)) : ℝ), fun j => (intOf (N2.getD j (0, 0)) : ℝ),
    (intOf T1 : ℝ), (intOf T2 : ℝ), c, c₀, fun e he => ?_⟩
  dsimp only at he ⊢
  have e1 := threshold_eq (fun j : Fin n => (intOf (N1.getD j (0, 0)) : ℝ)) (intOf T1 : ℝ)
    (inputs n e.1)
  have e2 := threshold_eq (fun j : Fin n => (intOf (N2.getD j (0, 0)) : ℝ)) (intOf T2 : ℝ)
    (inputs n e.1)
  rw [← hidSem_real n N1 T1 e.1 (hlen e he)] at e1
  rw [← hidSem_real n N2 T2 e.1 (hlen e he)] at e2
  unfold output
  rw [e1, e2, hcc, hrow e he]

/-! ### Completeness -/

private lemma nodeLen (N : List Z) (T : Z) (S : ℕ)
    (h : ∀ z ∈ T :: N, z.1.size ≤ S ∧ z.2.size ≤ S) :
    (bitEncode ((N, T) : Node)).length ≤ 2 * (N.length * (6 * S + 3)) + 3 * S + 2 := by
  have hpair (z : Z) (hz : z ∈ T :: N) : (bitEncode z).length ≤ 3 * S + 1 := by
    rw [BinaryNatEncoding.bitEncode_pair_nat_length]
    have := h z hz
    omega
  have hN := PolyRaw.length_encode_list_le N (3 * S + 1) fun z hz =>
    hpair z (List.mem_cons_of_mem _ hz)
  rw [show 2 * (3 * S + 1) + 1 = 6 * S + 3 by ring] at hN
  have hT := hpair T List.mem_cons_self
  rw [PolyRaw.length_encode_prod]
  dsimp only
  omega

private lemma certLen (N1 N2 : List Z) (T1 T2 : Z) (k : Table) (S : ℕ)
    (h1 : ∀ z ∈ T1 :: N1, z.1.size ≤ S ∧ z.2.size ≤ S)
    (h2 : ∀ z ∈ T2 :: N2, z.1.size ≤ S ∧ z.2.size ≤ S) :
    (bitEncode (((N1, T1), (N2, T2), k) : Cert)).length ≤
      4 * (N1.length * (6 * S + 3)) + 4 * (N2.length * (6 * S + 3)) + 12 * S + 20 := by
  have hk : (bitEncode k).length = 10 := by
    simp only [PolyRaw.length_encode_prod, PolyRaw.encode_bool, List.length_singleton]
  rw [PolyRaw.length_encode_prod, PolyRaw.length_encode_prod ((N2, T2), k)]
  dsimp only
  have := nodeLen N1 T1 S h1
  have := nodeLen N2 T2 S h2
  omega

private lemma complete (i : Inst) (h : WellFormed i ∧ TrainingThreeNodeNeuralNetworkFeasible i) :
    ∃ w : Cert, check (i, w) = true ∧
      (bitEncode w).length ≤ 10000 * ((bitEncode i).length + 1) ^ 4 := by
  obtain ⟨n, rows⟩ := i
  obtain ⟨hlen, a₁, a₂, t₁, t₂, c, c₀, hout⟩ := h
  have hlen' : ∀ e ∈ rows, e.1.length = n := hlen
  set X := (bitEncode (n, rows)).length
  by_cases hr : rows = []
  · subst rows
    refine ⟨(([], (0, 0)), ([], (0, 0)), true, true, true, true),
      (check_iff ..).2 ⟨⟨hlen', fun h => h.2.2 rfl⟩, by simp⟩, ?_⟩
    have := certLen [] [] (0, 0) (0, 0) (true, true, true, true) 0 (by simp) (by simp)
    have hT1 : 1 ≤ (X + 1) ^ 4 := Nat.one_le_pow _ _ (by omega)
    simp only [List.length_nil, Nat.zero_mul, Nat.mul_zero, Nat.add_zero, Nat.zero_add] at this
    omega
  have hrows : (bitEncode rows).length ≤ X := PolyRaw.length_encode_snd_le (n, rows)
  have hm := (PolyRaw.length_le_encode_list rows).trans hrows
  obtain ⟨e₀, he₀⟩ := List.exists_mem_of_ne_nil rows hr
  have hnX : n ≤ X := by
    rw [← hlen' e₀ he₀]
    exact (PolyRaw.length_le_encode_list e₀.1).trans ((PolyRaw.length_encode_fst_le e₀).trans
      ((PolyRaw.length_encode_mem_le he₀).trans hrows))
  obtain ⟨N1, T1, hN1l, hN1s, hN1⟩ := exists_node n rows hlen' a₁ t₁
  obtain ⟨N2, T2, hN2l, hN2s, hN2⟩ := exists_node n rows hlen' a₂ t₂
  let g := gOf c c₀
  let k : Table := (g true true, g true false, g false true, g false false)
  have hgk : gSem k = g := by
    funext u v
    cases u <;> cases v <;> rfl
  have hx : ¬ XorLike (gSem k) := by
    rw [hgk]
    exact gOf_not_xor c c₀
  have hrow : ∀ e ∈ rows, gSem k (hidSem N1 T1 e.1) (hidSem N2 T2 e.1) = e.2 := by
    intro e he
    rw [hgk, hN1 e he, hN2 e he]
    have h := hout e he
    unfold output at h
    rw [threshold_eq a₁ t₁, threshold_eq a₂ t₂, threshold_eq c c₀] at h
    exact sign_inj h
  refine ⟨((N1, T1), (N2, T2), k), (check_iff ..).2 ⟨⟨hlen', hx⟩, hrow⟩, ?_⟩
  have hc := certLen N1 N2 T1 T2 k (nodeBound n rows.length) hN1s hN2s
  rw [hN1l, hN2l] at hc
  set S := nodeBound n rows.length with hS
  set T := X + 1 with hT
  have hT1' : 1 ≤ T := by omega
  have hL : (2 * n + 2 * rows.length + 4) ^ 2 ≤ 16 * T ^ 2 := by
    calc (2 * n + 2 * rows.length + 4) ^ 2 ≤ (4 * T) ^ 2 := Nat.pow_le_pow_left (by omega) 2
      _ = 16 * T ^ 2 := by ring
  have hA : (2 * n + 2 + rows.length) * (2 * n + 2 * rows.length + 4) ^ 2 ≤
      (3 * T) * (16 * T ^ 2) := Nat.mul_le_mul (by omega) hL
  have hT2 : T ^ 2 ≤ T ^ 3 := Nat.pow_le_pow_right hT1' (by omega)
  have hT3 : T ^ 3 ≤ T ^ 4 := Nat.pow_le_pow_right hT1' (by omega)
  have hT4 : 1 ≤ T ^ 3 := Nat.one_le_pow _ _ hT1'
  have hSb : S ≤ 65 * T ^ 3 := by
    rw [hS]
    simp only [nodeBound]
    have : 3 * T * (16 * T ^ 2) = 48 * T ^ 3 := by ring
    linarith
  have hnS : n * (6 * S + 3) ≤ T * (6 * (65 * T ^ 3) + 3) :=
    Nat.mul_le_mul (by omega) (by omega)
  have : T * (6 * (65 * T ^ 3) + 3) = 390 * T ^ 4 + 3 * T := by ring
  have hT5 : T ≤ T ^ 4 := by
    calc T = T ^ 1 := (pow_one T).symm
      _ ≤ T ^ 4 := Nat.pow_le_pow_right hT1' (by omega)
  linarith

end Helpers

/-- **TRAINING A 3-NODE NEURAL NETWORK belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem trainingThreeNodeNeuralNetwork_mem_NP :
    trainingThreeNodeNeuralNetworkDec ∈ Cslib.Complexity.NP := by
  have cZ := polyCanonical_prod polyCanonical_nat polyCanonical_nat
  have cNode := polyCanonical_prod (polyCanonical_list cZ) cZ
  have cTable := polyCanonical_prod polyCanonical_bool (polyCanonical_prod polyCanonical_bool
    (polyCanonical_prod polyCanonical_bool polyCanonical_bool))
  have dZ := polyDecodable_prod polyDecodable_nat polyDecodable_nat
  have dNode := polyDecodable_prod (polyDecodable_list dZ) dZ
  have dTable := polyDecodable_prod polyDecodable_bool (polyDecodable_prod polyDecodable_bool
    (polyDecodable_prod polyDecodable_bool polyDecodable_bool))
  refine mem_NP_of_polyRaw (P := fun i => WellFormed i ∧ TrainingThreeNodeNeuralNetworkFeasible i)
    (polyCanonical_prod polyCanonical_nat (polyCanonical_list
      (polyCanonical_prod (polyCanonical_list polyCanonical_bool) polyCanonical_bool)))
    (polyDecodable_prod polyDecodable_nat (polyDecodable_list
      (polyDecodable_prod (polyDecodable_list polyDecodable_bool) polyDecodable_bool)))
    (polyCanonical_prod cNode (polyCanonical_prod cNode cTable))
    (polyDecodable_prod dNode (polyDecodable_prod dNode dTable))
    ?_ polyCheck sound (Polynomial.C 10000 * (Polynomial.X + 1) ^ 4) ?_
  · intro x
    unfold trainingThreeNodeNeuralNetworkDec
    cases bitDecode (α := Inst) x <;> simp
  · intro i hi
    simpa only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_C,
      Polynomial.eval_X, Polynomial.eval_one] using complete i hi

end MetaMathlibExt.Complexity.NPComplete.TrainingThreeNodeNeuralNetwork
