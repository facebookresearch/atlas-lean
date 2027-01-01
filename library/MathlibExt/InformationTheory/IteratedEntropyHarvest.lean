/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.InformationTheory.CollisionSeedObstruction
public import MathlibExt.Probability.FiniteStatisticalDistance
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Repeated output extension with independent seeds on one source

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.3.4, Corollaries 6.39 and 6.40, pp. 198–199. Vadhan constructs efficient extractor families
with logarithmic seed length for a fixed recovered fraction and an extra logarithmic factor for
near-total output. The finite iteration here assumes the component guarantees and seed widths; it
does not construct those components.
-/

set_option linter.style.whitespace true
set_option linter.unusedFintypeInType true

@[expose] public section

namespace MathlibExt.InformationTheory.IteratedEntropyHarvest

open Finset Real MathlibExt.Probability.MarkovMixing
open MathlibExt.Probability.FiniteStatisticalDistance

variable {X S T Y Z : Type*}

/-- **Output mass for a supplied seeded map.** Sample the input with law $p$ and the seed
independently and uniformly from a nonempty finite type. Count repeated endpoints separately.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.3.4, Lemma 6.38, p. 196; finite mass formula used here. -/
noncomputable abbrev mass [Fintype X] [Fintype S] [DecidableEq Y] (E : X → S → Y) (p : X → ℝ)
    (y : Y) := MathlibExt.InformationTheory.CollisionSeedObstruction.output E p y

/-- Group the output mass by input, counting the seeds in each output fiber. -/
lemma mass_eq_sum [Fintype X] [Fintype S] [DecidableEq Y] (E : X → S → Y) (p : X → ℝ) (y : Y) :
    mass E p y = ∑ x, p x * ((#{s | E x s = y} : ℝ) / Fintype.card S) := by
  rw [mass, MathlibExt.InformationTheory.CollisionSeedObstruction.output, sum_filter,
    Fintype.sum_prod_type, sum_div]
  apply sum_congr rfl
  intro x _
  change (∑ a : S, if E x a = y then p x else 0) / (Fintype.card S : ℝ) = _
  rw [← sum_filter, sum_const, nsmul_eq_mul, mul_comm, mul_div_assoc]

/-- **Single-stage certificate.**
For each nonnegative normalized input with atoms at most $2^{-j}$, require the output to be
within statistical distance $e$ of uniform. The seed is independent but not revealed; this
certifies an ordinary, not necessarily strong, extractor. The input, seed and output sets are
finite. The probability interpretation requires a nonempty seed set; with an empty seed set
the output masses are all zero by the division convention.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.3.4, Lemma 6.38, p. 196; here stage maps are hypotheses. -/
def Extracts [Fintype X] [Fintype S] [Fintype Y] [DecidableEq Y] (E : X → S → Y) (j : ℕ)
    (e : ℝ) : Prop := ∀ p : X → ℝ, (∀ x, 0 ≤ p x ∧ p x ≤ 1 / (2:ℝ)^j) → ∑ x, p x = 1 →
      tvDist (mass E p) (fun _ ↦ 1 / (Fintype.card Y : ℝ)) ≤ e

private noncomputable def row [Fintype S] [DecidableEq Y] (E : X → S → Y) (x : X) (y : Y) : ℝ :=
  (#{s | E x s = y} : ℝ) / Fintype.card S

private lemma row_props [Fintype S] [Nonempty S] [Fintype Y] [DecidableEq Y] (E : X → S → Y)
    (x : X) : (∀ y, 0 ≤ row E x y ∧ row E x y ≤ 1) ∧ ∑ y, row E x y = 1 := by
  have h : (0:ℝ) < Fintype.card S := Nat.cast_pos.mpr Fintype.card_pos
  refine ⟨fun y ↦ ⟨by unfold row; positivity, ?_⟩, ?_⟩
  · exact (div_le_one h).mpr (by exact_mod_cast card_le_univ _)
  · simp only [row, ← sum_div, ← Nat.cast_sum, sum_card_fiberwise_eq_card_filter]
    simp [h.ne']

private lemma mass_sum [Fintype X] [Fintype S] [Nonempty S] [Fintype Y] [DecidableEq Y]
    (E : X → S → Y) (p : X → ℝ) (hs : ∑ x, p x = 1) : ∑ y, mass E p y = 1 := by
  simp_rw [mass_eq_sum]
  change ∑ y, ∑ x, p x * row E x y = 1
  rw [sum_comm]; simpa only [← mul_sum, fun x ↦ (row_props E x).2, mul_one] using hs

private lemma row_pair [Fintype S] [Fintype T] [DecidableEq Y] [DecidableEq Z]
    (E : X → S → Y) (F : X → T → Z) (x : X) (y : Y) (z : Z) :
    row (fun x (s : S × T) ↦ (E x s.1, F x s.2)) x (y,z) = row E x y * row F x z := by
  have H : (univ.filter fun s : S × T ↦ (E x s.1, F x s.2) = (y,z)) =
      (univ.filter (fun s ↦ E x s = y)) ×ˢ (univ.filter (fun t ↦ F x t = z)) := by
    ext a; simp
  simp only [row, H, card_product, Fintype.card_prod, Nat.cast_mul, div_mul_div_comm]

private lemma triangle {A : Type*} [Fintype A] (p q r : A → ℝ) :
    tvDist p r ≤ tvDist p q + tvDist q r := by
  simp only [tvDist_eq_sum_abs_sub_div_two, ← add_div, ← sum_add_distrib]
  exact div_le_div_of_nonneg_right (sum_le_sum fun x _ ↦ abs_sub_le ..) (by norm_num)

private lemma append_bound [Fintype X] [Fintype S] [Nonempty S] [Fintype T] [Nonempty T]
    [Fintype Y] [DecidableEq Y] [Nonempty Y] [Fintype Z] [DecidableEq Z] [Nonempty Z]
    (E : X → S → Y) (F : X → T → Z) {k j : ℕ} {e : ℝ} (he : 0 ≤ e) (hF : Extracts F j e)
    (p : X → ℝ) (hp : ∀ x, 0 ≤ p x ∧ p x ≤ 1 / (2 : ℝ) ^ k) (hs : ∑ x, p x = 1) :
    tvDist (mass (fun x (s : S × T) ↦ (E x s.1, F x s.2)) p)
        (fun _ ↦ 1/(Fintype.card (Y × Z) : ℝ)) ≤
      tvDist (mass E p) (fun _ ↦ 1/(Fintype.card Y : ℝ)) + e + Fintype.card Y * ((2:ℝ)^j/2^k) := by
  let m := mass E p
  let a y x := p x * row E x y
  let c y x := if m y = 0 then p x else a y x / m y
  let U := (1/(Fintype.card Z : ℝ))
  have ha y x : 0 ≤ a y x := mul_nonneg (hp x).1 ((row_props E x).1 y).1
  have hsum y : ∑ x, a y x = m y := (mass_eq_sum E p y).symm
  have hm y : 0 ≤ m y := by rw [← hsum]; exact sum_nonneg fun x _ ↦ ha y x
  have hc y x : 0 ≤ c y x := by
    dsimp [c]; split <;> first | exact (hp x).1 | exact div_nonneg (ha ..) (hm _)
  have hcs y : ∑ x, c y x = 1 := by by_cases h : m y = 0 <;> simp [c, h, hs, ← sum_div, hsum]
  have hscale y x : m y * c y x = a y x := by
    by_cases h : m y = 0
    · have H := single_le_sum (s := univ) (fun x _ ↦ ha y x) (mem_univ x)
      rw [hsum, h] at H; simp [h, le_antisymm H (ha y x)]
    · simp [c,h, mul_comm (m y)]
  have hpair : mass (fun x (s : S × T) ↦ (E x s.1,F x s.2)) p =
      sharedMass m (fun y ↦ mass F (c y)) := by
    funext ⟨y,z⟩
    let pair := fun x (s : S × T) ↦ (E x s.1, F x s.2)
    change mass pair p (y,z) = m y * mass F (c y) z
    rw [mass_eq_sum, mass_eq_sum]
    change ∑ x, p x * row pair x (y,z) = m y * ∑ x, c y x * row F x z
    dsimp only [pair]
    simp_rw [row_pair, mul_sum]; apply sum_congr rfl; intro x _
    change p x * (row E x y * row F x z) = m y * (c y x * row F x z)
    rw [← mul_assoc, ← mul_assoc, hscale]
  have hU : ∑ _z : Z, U = 1 := by simp [U, Fintype.card_ne_zero]
  have hb y : m y * tvDist (mass F (c y)) (fun _ ↦ U) ≤ m y * e + (2:ℝ)^j/2^k := by
    by_cases h : (2:ℝ)^j/2^k ≤ m y
    · have hpos : 0 < m y := lt_of_lt_of_le (by positivity) h
      have hcap x : c y x ≤ 1/(2:ℝ)^j := by
        dsimp only [c]; rw [ite_eq_right hpos.ne', div_le_iff₀ hpos]
        have H : a y x ≤ 1/(2:ℝ)^k :=
          (mul_le_of_le_one_right (hp x).1 ((row_props E x).1 y).2).trans (hp x).2
        exact H.trans (by rw [one_div_mul_eq_div, le_div_iff₀ (by positivity)]
                          simpa [div_eq_mul_inv, mul_comm] using h)
      exact (mul_le_mul_of_nonneg_left (hF _ (fun x ↦ ⟨hc y x, hcap x⟩) (hcs y)) (hm y)).trans
        (le_add_of_nonneg_right (by positivity))
    · have H := sum_min_eq_one_sub_tvDist (mass_sum F _ (hcs y)) hU
      have H' : 0 ≤ ∑ z, min (mass F (c y) z) U := sum_nonneg fun z _ ↦ le_min
        (by rw [mass_eq_sum]; exact sum_nonneg fun x _ ↦
          mul_nonneg (hc y x) ((row_props F x).1 z).1)
        (by dsimp [U]; positivity)
      have hh : tvDist (mass F (c y)) (fun _ ↦ U) ≤ 1 := by linarith
      nlinarith [mul_le_mul_of_nonneg_left hh (hm y), mul_nonneg (hm y) he]
  let mid : Y × Z → ℝ := sharedMass m (fun _ _ ↦ U)
  have hmid : tvDist mid (fun _ : Y × Z ↦ 1 / (Fintype.card (Y × Z) : ℝ)) =
      tvDist m (fun _ ↦ 1/(Fintype.card Y : ℝ)) := by
    simp only [tvDist_eq_sum_abs_sub_div_two, Fintype.sum_prod_type, mid, sharedMass,
      Fintype.card_prod, Nat.cast_mul, one_div, mul_inv, U, ← sub_mul, abs_mul, abs_inv,
      abs_of_nonneg (Nat.cast_nonneg (α := ℝ) (Fintype.card Z)), sum_const, card_univ, nsmul_eq_mul]
    congr 1; apply sum_congr rfl; intro y _; field_simp
  rw [hpair]; apply (triangle _ mid _).trans; rw [hmid, tvDist_sharedMass hm]
  have H := sum_le_sum (s := univ) (fun y _ ↦ hb y)
  rw [sum_add_distrib, ← sum_mul, show ∑ y, m y = 1 from mass_sum E _ hs, one_mul, sum_const,
    card_univ, nsmul_eq_mul] at H
  linarith

/-- **Blocks of fresh bits.** For widths $a_i$, a tape of $r$ blocks contains independent
uniform bits when sampled uniformly. The same tuple shape records the concatenated outputs.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.3.4, Lemma 6.38, p. 196; here the number of blocks is arbitrary. -/
def Tape (a : ℕ → ℕ) : ℕ → Type
  | 0 => Unit
  | i+1 => Tape a i × (Fin (a i) → Bool)

instance (a : ℕ → ℕ) : (i : ℕ) → Fintype (Tape a i)
  | 0 => inferInstanceAs (Fintype Unit)
  | i+1 => @instFintypeProd _ _ (instFintypeTape a i) inferInstance

instance (a : ℕ → ℕ) : (i : ℕ) → DecidableEq (Tape a i)
  | 0 => inferInstanceAs (DecidableEq Unit)
  | i+1 => @instDecidableEqProd _ _ (instDecidableEqTape a i) inferInstance

instance (a : ℕ → ℕ) : (i : ℕ) → Nonempty (Tape a i)
  | 0 => ⟨()⟩
  | i+1 => ⟨⟨(instNonemptyTape a i).some, fun _ ↦ false⟩⟩

/-- **Exact bit budget.** The first $r$ blocks of widths $a_i$ have exactly $2^{\sum_{i<r}a_i}$
possible tapes, so their uniform law costs exactly that sum in fair bits, by bijection.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.3.4, pp. 196, 198–199; here bit counts are exact for supplied widths. -/
theorem tape_card (a : ℕ → ℕ) (r : ℕ) : Fintype.card (Tape a r) = 2^(∑ i ∈ range r, a i) := by
  induction r with
  | zero => rfl
  | succ r ih => change Fintype.card (_ × _) = _; simp [ih, sum_range_succ, pow_add]

/-- **Packing the independent blocks into a single binary string.** For any finite sequence
of widths, a uniform string of their total length represents the uniform product seed by
bijection. The representation makes no claim about the time needed to convert between types.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.3.4, Lemma 6.38, p. 196; the book concatenates two seeds, and this representation covers $r$
blocks of possibly different sizes. -/
noncomputable def pack (a : ℕ → ℕ) (r : ℕ) :
    (Fin (∑ i ∈ range r, a i) → Bool) ≃ Tape a r := Fintype.equivOfCardEq (by simp [tape_card])

/-- **Same-source multi-round map.** The $i$th supplied map reads the original $x$ and its
own fresh seed block; return all outputs in chronological order. The revealed prefix contains
only output blocks, not previous or future seeds.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.3.4, Lemma 6.38, p. 196 and Corollaries 6.39–6.40, pp. 198–199; the iteration below uses
supplied components rather than constructing explicit extractors. -/
def harvest {d m : ℕ → ℕ} (E : (i : ℕ) → X → (Fin (d i) → Bool) → Fin (m i) → Bool) :
    (r : ℕ) → X → Tape d r → Tape m r
  | 0, _, _ => ()
  | r+1, x, s => (harvest E r x s.1, E r x s.2)

/-- **Error of any finite stage schedule.** For $r$ supplied stages extracting $m_i$ bits
with error $e_i\ge0$ at min-entropy $j_i$, the combined map works on every $k$-source. Each
stage costs $e_i$ plus $2^{b_i+j_i-k}$, where $b_i$ is the total number of earlier output bits.
This bounds all low-probability prefixes via their marginal masses, not their count alone.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.3.4, Lemma 6.38 and Corollaries 6.39–6.40, pp. 196, 198–199; the explicit sum below is derived
here by conditioning on whole prefixes. -/
theorem iterate [Fintype X] {d m : ℕ → ℕ} (E : (i : ℕ) → X → (Fin (d i) → Bool) → Fin (m i) → Bool)
    (k r : ℕ) (j : ℕ → ℕ) (e : ℕ → ℝ) (H : ∀ i < r, 0 ≤ e i ∧ Extracts (E i) (j i) (e i)) :
    Extracts (harvest E r) k (∑ i ∈ range r, (e i + (2:ℝ)^((∑ l ∈ range i, m l)+j i)/2^k)) := by
  intro p hp hs
  induction r with
  | zero =>
    let : Subsingleton (Tape m 0) := inferInstanceAs (Subsingleton Unit)
    let : Unique (Tape m 0) := ⟨⟨()⟩, fun y ↦ Subsingleton.elim y _⟩
    have hh := mass_sum (harvest E 0) p hs
    have hpoint (y : Tape m 0) : mass (harvest E 0) p y = 1 := by
      simpa only [Fintype.sum_unique, Subsingleton.elim (default : Tape m 0) y] using hh
    simp only [tvDist, hpoint, tape_card, range_zero, sum_empty, pow_zero, Nat.cast_one,
      div_one, sub_self, abs_zero, sum_const_zero, mul_zero, le_refl]
  | succ r ih =>
    obtain ⟨he,hF⟩ := H r (by omega)
    have h := append_bound (harvest E r) (E r) he hF p hp hs
    rw [sum_range_succ]; apply h.trans
    rw [tape_card, Nat.cast_pow, Nat.cast_ofNat, pow_add, ← mul_div_assoc]
    have hi := ih (fun i hi ↦ H i (by omega))
    rw [tape_card, Nat.cast_pow, Nat.cast_ofNat] at hi; linarith

/-- **Available min-entropy schedule.** With $b$ initially available bits, subtract each
stage's output width and release one bit of conditioning reserve for the next stage. The
performance theorem requires that a stage never outputs more than its available budget.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.3.4, pp. 198–199; this decreasing reserve schedule is derived here. -/
def available (b : ℕ) (m : ℕ → ℕ) : ℕ → ℕ
  | 0 => b
  | i+1 => available b m i - m i + 1

/-- **Output extension with geometric error splitting.** Start at $k=b+\ell+r$ bits of
min-entropy; round $i<r$ uses threshold $j_i$ from the available schedule and fresh $d_i$ bits.
Assume $m_i\le j_i$, $m_i\ge\beta j_i-1$ for $0<\beta\le1$, and stage error at most
$2^{i-r-\ell}$. Assume also $d_i\le D$. Then total error is at most $2^{1-\ell}$, and at most
$(1-\beta)^r b+\ell+2/\beta$ bits of the initial entropy remain unextracted. The one-bit
rounding allowance is per stage. Seed cost is exactly $\sum d_i$, at most $rD$.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.3.4, Corollaries 6.39–6.40, pp. 198–199; the text gives explicit families with logarithmic or
polylogarithmic seeds. This finite bound assumes the stages. -/
theorem extend [Fintype X] {d m : ℕ → ℕ} (E : (i : ℕ) → X → (Fin (d i) → Bool) → Fin (m i) → Bool)
    (b ℓ r D : ℕ) {β : ℝ} (hβ : 0 < β) (h₁ : β ≤ 1) : let j := available b m
    (∀ i < r, m i ≤ j i ∧ β*j i ≤ m i + (1:ℝ) ∧ d i ≤ D ∧
      Extracts (E i) (j i) ((2:ℝ)^i/2^(r+ℓ))) →
    Extracts (harvest E r) (b+ℓ+r) (2/(2:ℝ)^ℓ) ∧
      (b:ℝ)+ℓ+r - (∑ i ∈ range r, (m i : ℝ)) ≤ (1-β)^r*b+ℓ+2/β ∧
      (∑ i ∈ range r, d i) ≤ r*D := by
  intro j H
  have bal (i : ℕ) (hi : i ≤ r) : (∑ l ∈ range i, m l) + j i = b+i := by
    induction i with
    | zero => simp [j,available]
    | succ i ih =>
      have hh := (H i (by omega)).1; specialize ih (by omega)
      rw [sum_range_succ]; change _ + (j i - m i + 1) = _; omega
  have rem (i : ℕ) (hi : i ≤ r) : (j i : ℝ) ≤ (1-β)^i*b + 2/β := by
    induction i with
    | zero => change (b:ℝ) ≤ _; simp only [pow_zero, one_mul, le_add_iff_nonneg_right]; positivity
    | succ i ih =>
      obtain ⟨hm,hr,_,_⟩ := H i (by omega); specialize ih (by omega)
      change ((j i - m i + 1 : ℕ) : ℝ) ≤ _; push_cast [Nat.cast_sub hm]
      have hh := mul_le_mul_of_nonneg_left ih (sub_nonneg.mpr h₁)
      rw [pow_succ]; have he : β*(2/β) = 2 := by field_simp
      nlinarith
  refine ⟨?_, ?_, ?_⟩
  · intro p hp hs
    apply (iterate E (b+ℓ+r) r j _ (fun i hi ↦ ⟨by positivity, (H i hi).2.2.2⟩) p hp hs).trans
    have he i (hi : i ∈ range r) : (2:ℝ)^((∑ l ∈ range i,m l)+j i)/2^(b+ℓ+r) =
        2^i/2^(r+ℓ) := by rw [bal i (mem_range.mp hi).le]; simp only [pow_add]; field_simp
    calc
      _ = (2/(2:ℝ)^(r+ℓ)) * ∑ i ∈ range r, (2:ℝ)^i := by
        rw [mul_sum]; apply sum_congr rfl; intro i hi; rw [he i hi]; ring
      _ ≤ (2/(2:ℝ)^(r+ℓ)) * 2^r := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        suffices ∀ t : ℕ, (∑ i ∈ range t, (2:ℝ)^i) ≤ 2^t from this r
        intro t; induction t with
        | zero => norm_num
        | succ n ih => rw [sum_range_succ, pow_succ]; linarith
      _ = _ := by rw [pow_add]; field_simp
  · have hb := bal r le_rfl
    have hb' : (∑ i ∈ range r, (m i : ℝ)) + j r = (b:ℝ)+r := by exact_mod_cast hb
    linarith [rem r le_rfl]
  · simpa using sum_le_sum (s := range r) (fun i hi ↦ (H i (mem_range.mp hi)).2.2.1)

/-- **Choosing rounds for a target residual.** For $0<\beta\le1$, tolerance $\varepsilon>0$
and target $u>0$, take $\ell=\lceil\ln(2/\varepsilon)/\ln 2\rceil_+$ and
$r=\lceil\ln(k/u)/\beta\rceil_+$ (natural ceilings). If $k>0$ and $k\ge\ell+r$, the
geometric schedule $j=$ `available` $(k-\ell-r)\,m$, whose stages satisfy $m_i\le j_i$,
$\beta j_i\le m_i+1$, $d_i\le D$ and are certified with error at most $2^{i-r-\ell}$ at
threshold $j_i$ for every $i<r$, has error at most $\varepsilon$,
outputs at least $k-u-\ell-2/\beta$ bits, and uses at most $rD$ independent seed bits.
For a constant fraction choose $u=\alpha k$; choosing $u=1$ costs logarithmically many rounds.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.3.4, Corollaries 6.39–6.40, pp. 198–199; the book constructs explicit families with seed
$O(\log(n/\varepsilon))$ for fixed output fraction and $O(\log k\log(n/\varepsilon))$ for
$k-O(\log(1/\varepsilon))$ output bits. This finite parameter choice bounds the seed via supplied
component widths, not their construction time. -/
theorem target [Fintype X] {d m : ℕ → ℕ}
    (E : (i : ℕ) → X → (Fin (d i) → Bool) → Fin (m i) → Bool) (k D : ℕ) (hk : 0 < k)
    {β ε u : ℝ} (hβ : 0 < β) (h₁ : β ≤ 1) (hε : 0 < ε) (hu : 0 < u) :
    let ℓ := ⌈log (2/ε) / log 2⌉₊
    let r := ⌈log (k/u) / β⌉₊
    let j := available (k-ℓ-r) m
    ℓ+r ≤ k → (∀ i < r, m i ≤ j i ∧ β*j i ≤ m i + (1:ℝ) ∧ d i ≤ D ∧
      Extracts (E i) (j i) ((2:ℝ)^i/2^(r+ℓ))) → Extracts (harvest E r) k ε ∧
      (k:ℝ) - u - ℓ - 2/β ≤ ∑ i ∈ range r, (m i : ℝ) ∧ (∑ i ∈ range r, d i) ≤ r*D := by
  intro ℓ r j hbudget H
  let b := k-ℓ-r
  have hbal : b+ℓ+r = k := by dsimp [b]; omega
  obtain ⟨hE,hs,hD⟩ := extend E b ℓ r D hβ h₁ H
  rw [hbal] at hE
  have hℓ : log (2/ε) ≤ ℓ * log 2 := (div_le_iff₀ (log_pos (by norm_num))).mp (Nat.le_ceil _)
  have he : 2/(2:ℝ)^ℓ ≤ ε := by
    rw [div_le_iff₀ (by positivity), mul_comm]
    apply (div_le_iff₀ hε).mp
    apply (log_le_log_iff (by positivity) (by positivity)).mp; rwa [log_pow]
  have hr : log ((k:ℝ)/u) ≤ r*β := (div_le_iff₀ hβ).mp (Nat.le_ceil _)
  have hk' : (0:ℝ) < k := by exact_mod_cast hk
  have hp : (1-β)^r ≤ exp (r*(-β)) := by
    rw [exp_nat_mul]; apply pow_le_pow_left₀ (sub_nonneg.mpr h₁)
    linarith [add_one_le_exp (-β)]
  have hprod : (1-β)^r*b ≤ u := by
    calc
      _ ≤ exp (r*(-β)) * k := mul_le_mul hp (by exact_mod_cast (show b ≤ k by omega))
        (Nat.cast_nonneg _) (exp_pos _).le
      _ ≤ _ := by
        rw [← le_div_iff₀ hk', ← exp_log (div_pos hu hk'), exp_le_exp, log_div hu.ne' hk'.ne']
        rw [log_div hk'.ne' hu.ne'] at hr; linarith
  have hb' : (b:ℝ)+ℓ+r = k := by exact_mod_cast hbal
  exact ⟨fun p h₀ h₁ ↦ (hE p h₀ h₁).trans he, by linarith, hD⟩

end MathlibExt.InformationTheory.IteratedEntropyHarvest
