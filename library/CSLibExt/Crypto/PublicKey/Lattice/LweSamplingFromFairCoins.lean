/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Crypto.PublicKey.Assumptions.LWE
public import CSLibExt.Crypto.PublicKey.Lattice.CenteredBinomial
public import Cslib.Probability.StatisticalDistance
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import Mathlib.Data.Nat.Log

import Mathlib.Data.Int.CardIntervalMod

/-!
# Exact sampling of LWE key-generation inputs from fair coins
-/

@[expose] public section

namespace Cslib.Crypto.PublicKey.Lattice

open Cslib.Probability.PMF (uniformOfFintype)
open Cslib.Crypto.PublicKey.Assumptions (lweErrors lweReal)
open scoped Matrix Cslib.Probability.PMF

/-- The integer represented by a fixed-width binary expansion, least significant bit first. -/
def binaryFromCoins (w : ℕ) (bits : Fin w → Fin 2) : ℕ :=
  (finFunctionFinEquiv bits).val

/-- Reduction of a binary expansion into the residue ring. -/
def residueFromCoins (q w : ℕ) (bits : Fin w → Fin 2) : ZMod q :=
  (binaryFromCoins w bits : ZMod q)

/-- The signed difference of the numbers of ones in two disjoint blocks. -/
def errorFromCoins (η : ℕ+) (bits : Fin 2 × Fin (η : ℕ) → Fin 2) : ℤ :=
  (∑ i, ((bits (0, i)).val : ℤ)) - ∑ i, ((bits (1, i)).val : ℤ)

/-- Positions of the secret, matrix, and error bits of one finite tape. -/
abbrev LweCoinPositions (n m w : ℕ) (η : ℕ+) :=
  (Fin n × Fin w) ⊕ ((Fin m × Fin n) × Fin w) ⊕ (Fin m × (Fin 2 × Fin (η : ℕ)))

open Cslib.Probability.PMF (uniformOfFintype_map_equiv uniformOfFintype_prod uniformOfFintype_apply)
open scoped ENNReal

private def residueEquiv (w : ℕ) : (Fin w → Fin 2) ≃ ZMod (2 ^ w) :=
  finFunctionFinEquiv.trans
    { toFun := fun i => (i.val : ZMod (2 ^ w))
      invFun := fun a => ⟨a.val, a.val_lt⟩
      left_inv := fun i => Fin.ext (ZMod.val_natCast_of_lt i.isLt)
      right_inv := ZMod.natCast_zmod_val }

-- Reindex only the uniform draw; the decoder need not be injective.
private theorem decodeUniform {A B X : Type*} [Fintype A] [Nonempty A] [Fintype B] [Nonempty B]
    (e : A ≃ B) (f : B → X) :
    (uniformOfFintype A).map (fun a => f (e a)) = (uniformOfFintype B).map f := by
  rw [← uniformOfFintype_map_equiv e, PMF.map_comp]
  rfl

private def onesEquiv (k : ℕ) : (Fin k → Fin 2) ≃ Finset (Fin k) where
  toFun b := Finset.univ.filter (fun i => b i = 1)
  invFun s i := if i ∈ s then 1 else 0
  left_inv b := by
    funext i
    by_cases h : b i = 1
    · simp [h]
    · have hz : b i = 0 := Fin.ext (by have := (b i).isLt; omega)
      simp [hz]
  right_inv s := by ext i; simp

private theorem card_ones (k : ℕ) (b : Fin k → Fin 2) :
    (((onesEquiv k b).card : ℕ) : ℤ) = ∑ i, ((b i).val : ℤ) := by
  change (((Finset.univ.filter fun i => b i = 1).card : ℕ) : ℤ) = _
  rw [Finset.natCast_card_filter]
  apply Finset.sum_congr rfl
  intro i _
  have := (b i).isLt
  split_ifs with h
  · simp [h]
  · have hz : b i = 0 := Fin.ext (by omega)
    simp [hz]

private abbrev Blocks (η : ℕ+) := Finset (Fin (η : ℕ)) × Finset (Fin (η : ℕ))

private def blockEquiv (η : ℕ+) : (Fin 2 × Fin (η : ℕ) → Fin 2) ≃ Blocks η :=
  (Equiv.curry _ _ _).trans ((finTwoArrowEquiv _).trans ((onesEquiv _).prodCongr (onesEquiv _)))

private def blockValue {η : ℕ+} (b : Blocks η) : ℤ := (b.1.card : ℤ) - b.2.card

private theorem blockValue_eq (η : ℕ+) (b : Fin 2 × Fin (η : ℕ) → Fin 2) :
    blockValue (blockEquiv η b) = errorFromCoins η b := by
  change ((onesEquiv _ (fun i => b (0, i))).card : ℤ) -
    ((onesEquiv _ (fun i => b (1, i))).card : ℤ) = _
  rw [card_ones, card_ones]
  rfl

private abbrev Secret (n w : ℕ) := Fin n → ZMod (2 ^ w)
private abbrev Public (m n w : ℕ) := Matrix (Fin m) (Fin n) (ZMod (2 ^ w))
private abbrev NoiseTape (m : ℕ) (η : ℕ+) := Fin m → Fin 2 × Fin (η : ℕ) → Fin 2

-- Disjoint positions give a bijection before the lossy error decoder is applied.
private def tapeEquiv (n m w : ℕ) (η : ℕ+) : (LweCoinPositions n m w η → Fin 2) ≃
    (Public m n w × Secret n w) × NoiseTape m η :=
  let s := (Equiv.curry _ _ _).trans ((Equiv.refl (Fin n)).arrowCongr (residueEquiv w))
  let b := (Equiv.curry _ _ _).trans
    (((Equiv.refl (Fin m × Fin n)).arrowCongr (residueEquiv w)).trans (Equiv.curry _ _ _))
  let e := Equiv.curry (Fin m) (Fin 2 × Fin (η : ℕ)) (Fin 2)
  (Equiv.sumArrowEquivProdArrow _ _ _).trans <|
    (s.prodCongr ((Equiv.sumArrowEquivProdArrow _ _ _).trans (b.prodCongr e))).trans <|
    (Equiv.prodAssoc _ _ _).symm.trans ((Equiv.prodComm _ _).prodCongr (Equiv.refl _))

private theorem decodeNoise (m w : ℕ) (η : ℕ+) :
    (uniformOfFintype (NoiseTape m η)).map
        (fun b i => (errorFromCoins η (b i) : ZMod (2 ^ w))) =
      lweErrors ((centeredBinomial η).map (fun z : ℤ => (z : ZMod (2 ^ w)))) m := by
  simp_rw [← blockValue_eq]
  refine (decodeUniform ((Equiv.refl (Fin m)).arrowCongr (blockEquiv η))
    (fun b i => (blockValue (b i) : ZMod (2 ^ w)))).trans ?_
  ext x
  exact centeredBinomial_coefficients_apply η (2 ^ w) x

private theorem sampleIndependent {T A B E X : Type*} [Fintype T] [Nonempty T]
    [Fintype A] [Nonempty A] [Fintype B] [Nonempty B] (s : T ≃ A × B)
    (f : B → E) (law : PMF E) (hf : (uniformOfFintype B).map f = law) (g : A → E → X) :
    (uniformOfFintype T).map (fun ω => g (s ω).1 (f (s ω).2)) =
      (uniformOfFintype A).bind fun a => law.map (g a) := by
  rw [decodeUniform s (fun b => g b.1 (f b.2)), ← uniformOfFintype_prod A B, PMF.map_bind, ← hf]
  simp only [PMF.map_comp, Function.comp_def]

-- Count the fibers of reduction in the interval [0,N), before taking real probabilities.
private theorem residueMass (N q : ℕ) [NeZero N] [NeZero q] (a : ZMod q) :
    (((uniformOfFintype (Fin N)).map (fun i => (i.val : ZMod q))) a).toReal =
      (N.count (· ≡ a.val [MOD q]) : ℝ) / N := by
  classical
  have hcast (k : ℕ) : a = (k : ZMod q) ↔ k ≡ a.val [MOD q] := by
    conv_lhs => lhs; rw [← ZMod.natCast_zmod_val a]
    rw [eq_comm, ZMod.natCast_eq_natCast_iff]
  rw [PMF.map_apply, tsum_fintype]
  simp only [hcast, uniformOfFintype_apply, Fintype.card_fin]
  rw [Fin.sum_univ_eq_sum_range (fun k => if k ≡ a.val [MOD q] then (N : ℝ≥0∞)⁻¹ else 0),
    ← Finset.sum_filter, Finset.sum_const, ← Nat.count_eq_card_filter_range, nsmul_eq_mul]
  simp [div_eq_mul_inv]

private theorem residueDeviation (N q : ℕ) [NeZero N] [NeZero q] (a : ZMod q) :
    |(N.count (· ≡ a.val [MOD q]) : ℝ) / N - (q : ℝ)⁻¹| ≤ 1 / N := by
  have hq : (0 : ℝ) < q := by exact_mod_cast NeZero.pos q
  have hN : (0 : ℝ) < N := by exact_mod_cast NeZero.pos N
  have hd : (q : ℝ) * (N / q : ℕ) + (N % q : ℕ) = N := by exact_mod_cast Nat.div_add_mod N q
  have hr : ((N % q : ℕ) : ℝ) < q := by exact_mod_cast Nat.mod_lt N (NeZero.pos q)
  have hr₀ : (0 : ℝ) ≤ (N % q : ℕ) := by positivity
  let c := N.count (· ≡ a.val [MOD q])
  have hc : |(c : ℝ) * q - N| ≤ q := by
    dsimp only [c]
    rw [Nat.count_modEq_card N (NeZero.pos q)]
    split_ifs <;> push_cast <;> rw [abs_le] <;> constructor <;> nlinarith
  change |(c : ℝ) / N - (q : ℝ)⁻¹| ≤ _
  rw [show (c : ℝ) / N - (q : ℝ)⁻¹ = ((c : ℝ) * q - N) / (N * q) by field_simp,
    abs_div, abs_of_pos (mul_pos hN hq)]
  apply (div_le_div_iff₀ (mul_pos hN hq) hN).2
  nlinarith [mul_le_mul_of_nonneg_right hc hN.le]

private theorem reduceDist (N q : ℕ) [NeZero N] [NeZero q] :
    dist ((uniformOfFintype (Fin N)).map (fun i => (i.val : ZMod q)))
      (uniformOfFintype (ZMod q)) ≤ (q : ℝ) / N := by
  rw [Cslib.Probability.PMF.dist_eq]
  simp only [residueMass N q, uniformOfFintype_apply, ZMod.card, ENNReal.toReal_inv,
    ENNReal.toReal_natCast]
  have hsum := Finset.sum_le_sum fun a (_ : a ∈ (Finset.univ : Finset (ZMod q))) =>
    residueDeviation N q a
  simp only [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul] at hsum
  calc
    _ ≤ ((q : ℝ) * (1 / N)) / 2 := div_le_div_of_nonneg_right hsum (by norm_num)
    _ ≤ (q : ℝ) / N := by rw [mul_one_div]; exact div_le_self (by positivity) (by norm_num)

private theorem residueBias (q p : ℕ) [NeZero q] :
    dist ((uniformOfFintype (Fin (Nat.clog 2 q + p) → Fin 2)).map
      (residueFromCoins q (Nat.clog 2 q + p))) (uniformOfFintype (ZMod q)) ≤ (2 : ℝ)⁻¹ ^ p := by
  let w := Nat.clog 2 q + p
  change dist ((uniformOfFintype (Fin w → Fin 2)).map (fun b => ((finFunctionFinEquiv b).val :
    ZMod q))) _ ≤ _
  rw [decodeUniform finFunctionFinEquiv (fun i : Fin (2 ^ w) => (i.val : ZMod q))]
  refine (reduceDist (2 ^ w) q).trans ?_
  have h : (q : ℝ) ≤ 2 ^ Nat.clog 2 q := by exact_mod_cast Nat.le_pow_clog (by decide : 1 < 2) q
  dsimp only [w]
  rw [Nat.cast_pow, Nat.cast_ofNat, pow_add, inv_pow, ← one_div]
  apply (div_le_div_iff₀ (by positivity) (by positivity)).2
  simpa only [one_mul] using mul_le_mul_of_nonneg_right h (by positivity : (0 : ℝ) ≤ 2 ^ p)

private theorem jointMass {A B E : Type*} (u : PMF (A × B)) (d : PMF E) (a : A) (b : B) (e : E) :
    (u.bind fun s => d.map fun z => (s.1, s.2, z)) (a, b, e) = u (a, b) * d e := by
  classical
  rw [PMF.bind_apply, tsum_eq_single (a, b)]
  · rw [PMF.map_apply, tsum_eq_single e, ite_eq_left rfl]
    intro e' he'
    exact ite_eq_right (fun h => he' (congrArg (fun x => x.2.2) h).symm)
  · rintro ⟨a', b'⟩ h
    have hn (z : E) : (a, b, e) ≠ (a', b', z) :=
      fun he => h (congrArg (fun x => (x.1, x.2.1)) he).symm
    simp [PMF.map_apply, hn]

private theorem augmented_mulVec {m n w : ℕ} (B : Public m n w) (s : Secret n w) (e : Secret m w) :
    Matrix.fromCols (fun i (_ : Unit) => (B *ᵥ s + e) i) B *ᵥ
      Sum.elim (fun _ => 1) (fun j => -s j) = e := by
  let col : Matrix (Fin m) Unit (ZMod (2 ^ w)) := Matrix.of fun i _ => (B *ᵥ s + e) i
  refine (Matrix.fromCols_mulVec_sumElim col B (fun _ => 1) (-s)).trans ?_
  have hcol : col *ᵥ (fun _ => 1) = B *ᵥ s + e := by
    funext i
    simp [col, Matrix.mulVec, dotProduct]
  rw [hcol, Matrix.mulVec_neg]
  abel

/-- **Exact sampling of LWE key-generation inputs from fair coins.** At modulus `2^w`,
binary expansion of `w` independent fair bits gives an exact uniform residue; disjoint blocks
give uniform vectors and matrices. Two blocks of `η` bits give the existing integer law
`centeredBinomial η`. The maps `secret`, `matrix`, and `errors` use disjoint positions of one
uniform tape, and their joint masses factor into all coordinate masses. The error marginal is
the existing `lweErrors` law after reduction modulo `2^w`.

The public matrix `[B t + e | B]` annihilates `(1, -t)` up to the error `e`. Its ordinary
observation `(B, B t + e)` has exactly the real decision-LWE experiment `lweReal`, for every
deterministic distinguisher. The augmented secret has a fixed first coordinate, so the
homogeneous representation is not a uniform secret in dimension `n + 1` and does not assert
the hardness assumption `Cslib.Crypto.PublicKey.Assumptions.DecisionLWE`.

For any positive modulus `q`, reduction of `Nat.clog 2 q + p` fair bits has statistical
distance at most `2⁻ᵖ` from uniform, per coefficient. Dimensions and `w` may be zero, including
the trivial modulus `2^0 = 1`; positive `η` matches the centered-binomial API.

Sources: ATLAS, "Exact sampling of LWE key-generation inputs from fair coins";
O. Regev, "On Lattices, Learning with Errors, Random Linear Codes, and Cryptography",
J. ACM 56(6) (2009), Sections 1–2; C. Peikert, "A Decade of Lattice Cryptography",
Found. Trends Theor. Comput. Sci. 10(4) (2016), Section 4.2.1. -/
theorem lweSamplingFromFairCoins (n m w : ℕ) (η : ℕ+) (q p : ℕ) [NeZero q] :
    let χ := (centeredBinomial η).map (fun z : ℤ => (z : ZMod (2 ^ w)))
    let tape := uniformOfFintype (LweCoinPositions n m w η → Fin 2)
    let secret := fun ω : LweCoinPositions n m w η → Fin 2 =>
      fun j : Fin n => residueFromCoins (2 ^ w) w (fun k => ω (Sum.inl (j, k)))
    let matrix := fun ω : LweCoinPositions n m w η → Fin 2 =>
      fun i : Fin m => fun j : Fin n => residueFromCoins (2 ^ w) w
        (fun k => ω (Sum.inr (Sum.inl ((i, j), k))))
    let errors := fun ω : LweCoinPositions n m w η → Fin 2 =>
      fun i : Fin m => (errorFromCoins η
        (fun k => ω (Sum.inr (Sum.inr (i, k)))) : ZMod (2 ^ w))
    ((uniformOfFintype (Fin w → Fin 2)).map (residueFromCoins (2 ^ w) w) =
      uniformOfFintype (ZMod (2 ^ w))) ∧
    ((uniformOfFintype (Fin n → Fin w → Fin 2)).map
      (fun b j => residueFromCoins (2 ^ w) w (b j)) =
      uniformOfFintype (Fin n → ZMod (2 ^ w))) ∧
    ((uniformOfFintype (Fin m → Fin n → Fin w → Fin 2)).map
      (fun b i j => residueFromCoins (2 ^ w) w (b i j)) =
      uniformOfFintype (Matrix (Fin m) (Fin n) (ZMod (2 ^ w)))) ∧
    ((uniformOfFintype (Fin 2 × Fin (η : ℕ) → Fin 2)).map (errorFromCoins η) =
      centeredBinomial η) ∧
    (tape.map errors = lweErrors χ m) ∧
    (∀ (B : Matrix (Fin m) (Fin n) (ZMod (2 ^ w))) (t : Fin n → ZMod (2 ^ w))
        (e : Fin m → ZMod (2 ^ w)),
      (tape.map (fun ω => (matrix ω, secret ω, errors ω))) (B, t, e) =
        (∏ i, ∏ j, (uniformOfFintype (ZMod (2 ^ w))) (B i j)) *
          (∏ j, (uniformOfFintype (ZMod (2 ^ w))) (t j)) * ∏ i, χ (e i)) ∧
    (∀ ω : LweCoinPositions n m w η → Fin 2,
      Matrix.fromCols (fun i (_ : Unit) => (matrix ω *ᵥ secret ω + errors ω) i)
        (matrix ω) *ᵥ Sum.elim (fun _ => 1) (fun j => -secret ω j) = errors ω) ∧
    (∀ D : Matrix (Fin m) (Fin n) (ZMod (2 ^ w)) → (Fin m → ZMod (2 ^ w)) → Unit → Bool,
      tape.map (fun ω => D (matrix ω) (matrix ω *ᵥ secret ω + errors ω) ()) =
        lweReal χ D) ∧
    dist ((uniformOfFintype (Fin (Nat.clog 2 q + p) → Fin 2)).map
      (residueFromCoins q (Nat.clog 2 q + p))) (uniformOfFintype (ZMod q)) ≤
        (2 : ℝ)⁻¹ ^ p := by
  classical
  intro χ tape secret matrix errors
  have sampled {X : Type} (g : (Public m n w × Secret n w) → Secret m w → X) :
      tape.map (fun ω => g (matrix ω, secret ω) (errors ω)) =
        (uniformOfFintype (Public m n w × Secret n w)).bind
          fun a => (lweErrors χ m).map (g a) :=
    sampleIndependent (tapeEquiv n m w η) _ _ (decodeNoise m w η) g
  refine ⟨uniformOfFintype_map_equiv (residueEquiv w),
    uniformOfFintype_map_equiv ((Equiv.refl (Fin n)).arrowCongr (residueEquiv w)),
    uniformOfFintype_map_equiv ((Equiv.refl (Fin m)).arrowCongr
      ((Equiv.refl (Fin n)).arrowCongr (residueEquiv w))), ?_, ?_, ?_, ?_, ?_, residueBias q p⟩
  · rw [show errorFromCoins η = fun b => blockValue (blockEquiv η b) from
      funext fun b => (blockValue_eq η b).symm]
    exact decodeUniform (blockEquiv η) blockValue
  · exact (sampled (fun _ => id)).trans (by simp only [PMF.map_id, PMF.bind_const])
  · intro B t e
    have h := congrArg (fun law : PMF (Public m n w × Secret n w × Secret m w) => law (B, t, e))
      (sampled (fun a z => (a.1, a.2, z)))
    refine h.trans ((jointMass _ _ B t e).trans ?_)
    change uniformOfFintype ((Fin m → Fin n → ZMod (2 ^ w)) × (Fin n → ZMod (2 ^ w)))
        (B, t) * (∏ i, χ (e i)) = _
    simp [uniformOfFintype_apply, Fintype.card_prod, ENNReal.inv_pow, ENNReal.mul_inv]
  · exact fun ω => augmented_mulVec (matrix ω) (secret ω) (errors ω)
  · intro D
    let withUnit := (Equiv.refl (Public m n w)).prodCongr (Equiv.prodUnique (Secret n w) Unit).symm
    rw [sampled (fun a e => D a.1 (a.1 *ᵥ a.2 + e) ()), lweReal,
      ← uniformOfFintype_map_equiv withUnit, PMF.bind_map]
    rfl

end Cslib.Crypto.PublicKey.Lattice

end
