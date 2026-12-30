/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Decidability.ArithmeticalHierarchy
public import CSLibExt.Computability.Decidability.Basic
public import CSLibExt.Computability.Kolmogorov.Solomonoff.Approximations

/-!
# Arithmetical classes of real functions on words

A query pairs a word code with a code for a triple of natural numbers. The triple represents
a signed rational, with a positive denominator. Rational representations need not be reduced.
Decoding has total defaults, so the hierarchy predicates apply on all natural numbers.
-/

@[expose] public section

namespace Cslib.Solomonoff

open Decidability Computability Encodable Filter Topology

variable {X : Type} [Primcodable X]

/-- Strict lower cut on encoded pairs of a word and a signed rational `(u-v)/(d+1)`.
A malformed word defaults to the empty word and a malformed triple to zero. -/
def strictCut (f : List X → ℝ) (z : ℕ) : Prop :=
  let (u, v, d) := (decode (α := ℕ × ℕ × ℕ) z.unpair.2).getD (0, 0, 0)
  ((u : ℝ) - v) / (d + 1 : ℝ) < f ((decode (α := List X) z.unpair.1).getD [])

/-- The strict upper cut, with the query rational negated, is the lower cut of `-f`. -/
def upperCut (f : List X → ℝ) : ℕ → Prop := strictCut (fun x => -f x)

/-- On a valid query the strict cut compares the specified signed fraction with the
function at the specified word. -/
theorem strictCut_pair (f : List X → ℝ) (x : List X) (u v d : ℕ) :
    strictCut f (Nat.pair (encode x) (encode (u, v, d))) ↔
      ((u : ℝ) - v) / (d + 1 : ℝ) < f x := by
  simp [strictCut]

/-- Every word and rational threshold admit a single query code working uniformly for
all real-valued functions on the numbered alphabet. -/
theorem exists_cut_query (x : List X) (q : ℚ) :
    ∃ z, ∀ f : List X → ℝ, strictCut f z ↔ (q : ℝ) < f x := by
  refine ⟨Nat.pair (encode x) (encode (q.num.toNat, (-q.num).toNat, q.den - 1)), fun f => ?_⟩
  have hn : (q.num.toNat : ℝ) - (-q.num).toNat = q.num := by
    exact_mod_cast Int.toNat_sub_toNat_neg q.num
  have hd : ((q.den - 1 : ℕ) : ℝ) + 1 = q.den := by
    rw [Nat.cast_sub q.den_pos, Nat.cast_one, sub_add_cancel]
  rw [strictCut_pair, hn, hd, Rat.cast_def]

/-- A real function on words is Σₙ-computable when its strict lower cut belongs to
`Cslib.Decidability.IsSigma n`. -/
def SigmaComputable (n : ℕ) (f : List X → ℝ) : Prop := IsSigma n (strictCut f)

/-- A real function on words is Πₙ-computable when its strict lower cut belongs to
`Cslib.Decidability.IsPi n`. -/
def PiComputable (n : ℕ) (f : List X → ℝ) : Prop := IsPi n (strictCut f)

/-- A real function on words is Δₙ-computable when its strict lower cut belongs to
`Cslib.Decidability.IsDelta n`. -/
def DeltaComputable (n : ℕ) (f : List X → ℝ) : Prop := IsDelta n (strictCut f)

/-- Lower semicomputability is Σ₁-computability of the function. -/
def LowerSemicomputable (f : List X → ℝ) : Prop := SigmaComputable 1 f

/-- Limit computability is Δ₂-computability of the function. -/
def LimitComputable (f : List X → ℝ) : Prop := DeltaComputable 2 f

/-- A computable real function on words has a uniformly computable signed rational name
with absolute error at most `2⁻ⁿ` on each word at precision `n`. -/
def UniformlyComputable (f : List X → ℝ) : Prop :=
  ∃ r : List X → ℕ → ℕ × ℕ × ℕ, Computable₂ r ∧ ∀ x n,
    |((r x n).1 - (r x n).2.1 : ℝ) / ((r x n).2.2 + 1 : ℝ) - f x| ≤ ((2 : ℝ)⁻¹) ^ n

private theorem signed_lt (u v d a b c : ℕ) (hc : 0 < c) :
    ((u : ℝ) - v) / (d + 1 : ℝ) < ((a : ℝ) - b) / c ↔
      u * c + b * (d + 1) < a * (d + 1) + v * c := by
  rw [div_lt_div_iff₀ (by positivity) (by positivity), sub_mul, sub_mul,
    lt_sub_iff_add_lt, sub_add_eq_add_sub, sub_lt_iff_lt_add]
  norm_cast

private theorem sigma_of_approximation (f : List X → ℝ) (a b c : List X → ℕ → ℕ)
    (ha : Computable₂ a) (hb : Computable₂ b) (hc : Computable₂ c)
    (hpos : ∀ x n, 0 < c x n)
    (h : ∀ x, (∀ n, ((a x n : ℝ) - b x n) / c x n ≤ f x) ∧
      Tendsto (fun n => ((a x n : ℝ) - b x n) / c x n) atTop (𝓝 (f x))) :
    IsSigma 1 (strictCut f) := by
  let word (z : ℕ) := (decode (α := List X) z.unpair.1).getD []
  let rat (z : ℕ) := (decode (α := ℕ × ℕ × ℕ) z.unpair.2).getD (0, 0, 0)
  let test (z n : ℕ) := (rat z).1 * c (word z) n + b (word z) n * ((rat z).2.2 + 1) <
    a (word z) n * ((rat z).2.2 + 1) + (rat z).2.1 * c (word z) n
  refine ⟨fun w => test w.unpair.1 w.unpair.2, ?_, fun z => ?_⟩
  · have w : Computable word :=
      (Computable.decode.comp computable_unpair_fst).option_getD (.const [])
    have r : Computable rat :=
      (Computable.decode.comp computable_unpair_snd).option_getD (.const _)
    have x := w.comp computable_unpair_fst
    have num := r.comp computable_unpair_fst
    have u := Computable.fst.comp num
    have v := Computable.fst.comp (Computable.snd.comp num)
    have d := Computable.succ.comp (Computable.snd.comp (Computable.snd.comp num))
    have ca := ha.comp x computable_unpair_snd
    have cb := hb.comp x computable_unpair_snd
    have cc := hc.comp x computable_unpair_snd
    have add := Primrec.nat_add.to_comp
    have mul := Primrec.nat_mul.to_comp
    change ComputablePred _
    exact ⟨inferInstance, Primrec.nat_lt.decide.to_comp.comp
      (add.comp (mul.comp u cc) (mul.comp cb d))
      (add.comp (mul.comp ca d) (mul.comp v cc))⟩
  · simp only [Nat.unpair_pair]
    change (((rat z).1 : ℝ) - (rat z).2.1) / ((rat z).2.2 + 1 : ℝ) < f (word z) ↔
      ∃ n, test z n
    have htest (n : ℕ) := signed_lt (rat z).1 (rat z).2.1 (rat z).2.2
      (a (word z) n) (b (word z) n) (c (word z) n) (hpos _ _)
    constructor
    · intro hlt
      obtain ⟨n, hn⟩ := ((h (word z)).2.eventually_const_lt hlt).exists
      exact ⟨n, (htest n).mp hn⟩
    · rintro ⟨n, hn⟩
      exact ((htest n).mpr hn).trans_le ((h _).1 n)

/-- For any fixed monotone machine on a numbered alphabet the prior is lower
semicomputable, via the bounded counts in `exists_prior_approximation`. -/
theorem prior_sigma (U : Machine X) : IsSigma 1 (strictCut (prior U)) := by
  obtain ⟨count, hc, h⟩ := exists_prior_approximation U
  have pow : Primrec₂ ((· ^ ·) : ℕ → ℕ → ℕ) := Primrec₂.unpaired'.mp Nat.Primrec.pow
  refine sigma_of_approximation _ count (fun _ _ => 0) (fun _ n => 2 ^ n)
    hc (Computable.const 0).to₂ (pow.to_comp.comp (.const 2) .snd).to₂
    (fun _ _ => by positivity) (fun x => ?_)
  simpa using h x

/-- A computable rational name with uniform error bound `2⁻ⁿ` yields a multi-stack
recognizer for the strict upper cut. Subtracting the error from the negated name gives
lower bounds for the negated function. -/
theorem upperCut_recognizable {f : List X → ℝ} (hf : UniformlyComputable f) :
    TM2Recognizable (upperCut f) := by
  obtain ⟨r, hr, he⟩ := hf
  let a (x : List X) (n : ℕ) := (r x n).2.1 * 2 ^ n
  let b (x : List X) (n : ℕ) := (r x n).1 * 2 ^ n + ((r x n).2.2 + 1)
  let c (x : List X) (n : ℕ) := ((r x n).2.2 + 1) * 2 ^ n
  have pow : Primrec₂ ((· ^ ·) : ℕ → ℕ → ℕ) := Primrec₂.unpaired'.mp Nat.Primrec.pow
  have factor := pow.to_comp.comp (.const 2) (Computable.snd (α := List X))
  have data := hr.comp Computable.fst Computable.snd
  have den := Computable.succ.comp (Computable.snd.comp (Computable.snd.comp data))
  have mul := Primrec.nat_mul.to_comp
  have ha : Computable₂ a :=
    (mul.comp (Computable.fst.comp (Computable.snd.comp data)) factor).to₂
  have hb : Computable₂ b :=
    (Primrec.nat_add.to_comp.comp (mul.comp (Computable.fst.comp data) factor) den).to₂
  have hc : Computable₂ c := (mul.comp den factor).to₂
  apply tm2Recognizable_iff_rePred.mpr
  apply sigma_one_eq_re.mp
  refine sigma_of_approximation (fun x => -f x) a b c ha hb hc
    (fun x n => by unfold c; positivity) (fun x => ?_)
  let name (n : ℕ) := ((r x n).1 - (r x n).2.1 : ℝ) / ((r x n).2.2 + 1 : ℝ)
  have eq (n : ℕ) : ((a x n : ℝ) - b x n) / c x n = -name n - ((2 : ℝ)⁻¹) ^ n := by
    simp only [a, b, c, name, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_add,
      Nat.cast_one, inv_pow]
    field_simp
    ring
  simp only [eq]
  have bound (n : ℕ) : |name n - f x| ≤ ((2 : ℝ)⁻¹) ^ n := he x n
  have decay : Tendsto (fun n : ℕ => ((2 : ℝ)⁻¹) ^ n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have hn : Tendsto name atTop (𝓝 (f x)) := by
    rw [tendsto_iff_dist_tendsto_zero]
    simp only [Real.dist_eq]
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds decay
      (fun n => abs_nonneg _) bound
  refine ⟨fun n => ?_, by simpa using hn.neg.sub decay⟩
  linarith [(abs_le.mp (bound n)).1]

end Cslib.Solomonoff
