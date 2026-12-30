/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.MarkovMixing
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Algebra.Order.Chebyshev
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Deterministic walks for symbol-fixing sources

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.4, Problem 6.11, pp. 208–209; asks for an explicit ternary extractor with m = Ω(k) and ε =
2^{−Ω(k)}, hinting at a consistently labeled 3-regular expander. The seedless walk analysis here
assumes a supplied graph family; it does not construct one. -/

set_option linter.style.whitespace true
set_option linter.unusedFintypeInType true

@[expose] public section

namespace MathlibExt.InformationTheory.SymbolFixingWalk

open Finset Real MathlibExt.Probability.MarkovMixing

variable {V A : Type*}

/-- **Endpoint determined by the input word.** Given a permutation of the vertex set for each
alphabet symbol, apply the input symbols from first to last, starting at a specified vertex.
There is no independent random seed.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.4, Problem 6.11, pp. 208–209; the walk hint motivates this endpoint definition. Composing the
input-selected permutations is a supporting construction defined here. -/
def endpoint (P : A → Equiv.Perm V) (x : V) : {n : ℕ} → (Fin n → A) → V
  | 0, _ => x
  | n+1, w => P (w (Fin.last n)) (endpoint P x (Fin.init w))

/-- **Free or forced symbol law.** For a finite nonempty alphabet, `none` gives a uniform
symbol, and `some a` gives the point mass at the fixed symbol $a$.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.4, Problem 6.11, pp. 208–209; the problem describes fixed or independently uniform symbols;
the point-mass/uniform atom function is supporting notation defined here. -/
noncomputable def atom [Fintype A] [DecidableEq A] : Option A → A → ℝ
  | none, _ => 1 / (Fintype.card A : ℝ)
  | some b, a => if a = b then 1 else 0

private lemma atom_sum [Fintype A] [Nonempty A] [DecidableEq A] (z : Option A) :
    ∑ a, atom z a = 1 := by cases z <;> simp [atom, Fintype.card_ne_zero]

/-- **Exact source law.** On length-$n$ words, a pattern prescribes which coordinates are
forced and their values. Multiply the corresponding atom masses across all positions, so the
remaining coordinates really are independent uniform draws from the finite nonempty alphabet.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.4, Problem 6.11, pp. 208–209; the problem specifies independent uniform free symbols; their
product with fixed point masses is the finite word law defined here. -/
noncomputable def source [Fintype A] [DecidableEq A] {n : ℕ} (s : Fin n → Option A)
    (w : Fin n → A) :=
  ∏ i, atom (s i) (w i)

/-- **Number of free positions.** Count the occurrences of `none` in the pattern, without
any assumption that these positions are consecutive.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.4, Problem 6.11, pp. 208–209; the problem uses min-entropy in bits; this supporting count
records free positions instead, which need not be consecutive. -/
def freeCount {n : ℕ} (s : Fin n → Option A) : ℕ := ∑ i, if (s i).isNone then 1 else 0

/-- **Exact masses of compatible words.** For a nonempty alphabet of size $D$ and pattern
with $r$ free positions, every compatible word has mass $D^{-r}$ and all other words have
mass zero. The masses sum to one. In particular, the ternary support has min-entropy
$r\log_2 3$ bits, not merely $r$ bits.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.4, Problem 6.11, pp. 208–209; the problem specifies the source, not an atom formula.
Normalization and mass D⁻ʳ for each compatible word are proved here. -/
theorem source_law [Fintype A] [Nonempty A] [DecidableEq A] {n : ℕ} (s : Fin n → Option A) :
    (∑ w, source s w) = 1 ∧ ∀ w, source s w =
      if ∀ i, s i = none ∨ s i = some (w i) then (1/(Fintype.card A : ℝ))^(freeCount s) else 0 := by
  constructor
  · simpa [source, atom_sum] using (Fintype.prod_sum (fun i a ↦ atom (s i) a)).symm
  · intro w
    have he i : atom (s i) (w i) = if s i = none ∨ s i = some (w i) then
        (1/(Fintype.card A : ℝ))^(if (s i).isNone then 1 else 0 : ℕ) else 0 := by
      cases h : s i with
      | none => simp [atom]
      | some a => simp [atom, eq_comm]
    simp only [source, he, Fintype.prod_ite_zero, prod_pow_eq_pow_sum, freeCount]

/-- **Endpoint law.** Sum the symbol-fixing input masses over exactly those words whose walk
from the fixed starting vertex ends at the prescribed output vertex.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.4, Problem 6.11, pp. 208–209; the problem suggests a walk; its endpoint distribution is
defined here by summing source masses over each fiber. -/
noncomputable def output [Fintype A] [DecidableEq A] [DecidableEq V] (P : A → Equiv.Perm V)
    (x : V) {n : ℕ} (s : Fin n → Option A) (y : V) :=
  ∑ w, if endpoint P x w = y then source s w else 0

/-- **Forward transition.** For a pattern cell and a vertex mass vector, average the masses
at inverse-permutation images using the cell's label law. A fixed cell thus permutes the law.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.4, Problem 6.11, pp. 208–209; the consistently labeled walk is the hint; the forward mass
update using inverse permutations is defined here, not stated in the problem. -/
noncomputable def advance [Fintype A] [DecidableEq A] (P : A → Equiv.Perm V) (z : Option A)
    (p : V → ℝ) (y : V) := ∑ a, atom z a * p ((P a).symm y)

private lemma fixed [Fintype A] [DecidableEq A] (P : A → Equiv.Perm V) (a : A) (p : V → ℝ) (y : V) :
    advance P (some a) p y = p ((P a).symm y) := by simp [advance, atom, ite_mul]

/-- **Appending a symbol to the source pattern.** For a finite alphabet and any pattern of
positive length, the true endpoint masses arise by applying the final cell's transition to
the prefix law. The initial vertex is fixed, regardless of where the free symbols occur.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.4, Problem 6.11, pp. 208–209; the problem hints at a walk but gives no recurrence; the
prefix-to-endpoint-law identity is proved here. -/
theorem output_succ [Fintype A] [DecidableEq A] [DecidableEq V] (P : A → Equiv.Perm V) (x : V)
    {n : ℕ} (s : Fin (n + 1) → Option A) :
    output P x s = advance P (s (Fin.last n)) (output P x (Fin.init s)) := by
  funext y
  rw [output, ← (Fin.snocEquiv (fun _ : Fin (n + 1) ↦ A)).sum_comp
    (fun w ↦ if endpoint P x w = y then source s w else 0), Fintype.sum_prod_type]
  refine sum_congr rfl fun a _ ↦ ?_
  rw [output, mul_sum]; apply sum_congr rfl; intro w _
  simp only [Fin.snocEquiv_apply, endpoint, Fin.snoc_last, Fin.init_snoc, ← Equiv.eq_symm_apply]
  split
  · unfold source; rw [Fin.prod_univ_castSucc, mul_comm]; simp [Fin.init]
  · simp

/-- **Squared expansion hypothesis on uniformly random labels.** On a finite vertex set, a
consistently labeled graph has parameter $\lambda\ge0$ here if its averaged forward transition
contracts squared Euclidean norm by at least the factor $\lambda^2$ on every zero-sum vector
(that is, the resulting square is at most $\lambda^2$ times the old square).

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.4, Problem 6.11, pp. 208–209; the hint calls for an expander; squared ℓ₂ contraction on
zero-sum vectors is the hypothesis used here, not a graph construction. -/
def Spectral [Fintype V] [Fintype A] [DecidableEq A] (P : A → Equiv.Perm V) (lam : ℝ) : Prop :=
  0 ≤ lam ∧ ∀ f : V → ℝ, ∑ v, f v = 0 → ∑ v, (advance P none f v)^2 ≤ lam^2 * ∑ v, (f v)^2

private lemma output_sum [Fintype V] [Fintype A] [Nonempty A] [DecidableEq A] [DecidableEq V]
    (P : A → Equiv.Perm V) (x : V) {n : ℕ} (s : Fin n → Option A) : ∑ y, output P x s y = 1 := by
  simp only [output, source]; rw [sum_comm]; simp only [sum_ite_eq, mem_univ, ite_true]
  rw [← Fintype.prod_sum (fun i a ↦ atom (s i) a)]; simp [atom_sum]

private lemma shift [Fintype A] [Nonempty A] [DecidableEq A] (P : A → Equiv.Perm V)
    (z : Option A) (p : V → ℝ) (u : ℝ) (y : V) :
    advance P z (fun v ↦ p v-u) y = advance P z p y-u := by
  simp [advance, mul_sub, sum_sub_distrib, ← sum_mul, atom_sum]

/-- **Only the free steps count for contraction.** For permutations on a nonempty finite
vertex set of size $N$, a nonempty uniform label alphabet and spectral parameter $\lambda$,
start at any fixed vertex. Under any symbol-fixing pattern with $k$ free positions, the
endpoint's squared Euclidean distance to uniform is at most $\lambda^{2k}(1-1/N)$.
Each forced step exactly preserves the squared distance; it need not preserve the law itself.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.4, Problem 6.11, pp. 208–209; the problem gives a walk hint, not a contraction lemma; the
factor λ² per free step and exact fixed-step isometry are proved here. -/
theorem contract [Fintype V] [Nonempty V] [Fintype A] [Nonempty A] [DecidableEq A] [DecidableEq V]
    (P : A → Equiv.Perm V) {lam : ℝ} (hP : Spectral P lam) (x : V) {n : ℕ} (s : Fin n → Option A) :
    let u := 1/(Fintype.card V : ℝ)
    ∑ v, (output P x s v-u)^2 ≤ (lam^(freeCount s))^2 * (1-u) := by
  intro u; have hN : (Fintype.card V : ℝ) ≠ 0 := by positivity
  induction n with
  | zero =>
    have he v : (output P x s v-u)^2 = (if x = v then 1-2*u else 0) + u^2 := by
      simp [output, endpoint, source]; split <;> ring
    simp only [he, sum_add_distrib, sum_ite_eq, mem_univ, ite_true, sum_const, nsmul_eq_mul,
      card_univ]
    simp only [freeCount, univ_eq_empty, sum_empty, pow_zero, one_pow, one_mul]
    have hh : Fintype.card V * u^2 = u := by dsimp [u]; field_simp
    linarith
  | succ n ih =>
    let q := output P x (Fin.init s)
    let g v := q v-u
    have hg : ∑ v, g v = 0 := by simp [g, q, sum_sub_distrib, output_sum, u, hN]
    have hc : freeCount s = freeCount (Fin.init s) + (if (s (Fin.last n)).isNone then 1 else 0) :=
      Fin.sum_univ_castSucc _
    rw [output_succ, hc]; cases hz : s (Fin.last n) with
    | some a =>
      simp only [Option.isNone_some, Bool.false_eq_true, ite_false, add_zero, fixed]
      exact ((P a).symm.sum_comp (fun v ↦ (q v-u)^2)).le.trans (ih (Fin.init s))
    | none =>
      simp only [Option.isNone_none, ite_true, pow_succ]
      have H := hP.2 g hg
      simp only [g, shift] at H
      calc
        _ ≤ lam^2 * ∑ v, (q v-u)^2 := H
        _ ≤ lam^2 * ((lam ^ freeCount (Fin.init s))^2 * (1-u)) :=
          mul_le_mul_of_nonneg_left (ih (Fin.init s)) (sq_nonneg _)
        _ = _ := by ring

/-- **Endpoint extraction for any interleaving.** Start at any vertex of a consistently
labeled graph on $N>0$ vertices, with nonempty finite alphabet and spectral bound $\lambda$.
On the product law specified by the pattern, the deterministic walk produces a probability
law within $\lambda^k\sqrt{N-1}/2$ of uniform, where $k$ counts only the free symbols. There is
no extra seed, and no restriction on the fixed values or their locations.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.4, Problem 6.11, pp. 208–209; asks for an explicit ternary extractor with m = Ω(k) and ε =
2^{−Ω(k)}, hinting at a consistently labeled 3-regular expander. The TV bound λʳ√(N−1)/2 is
proved here for a supplied graph; no explicit expander is constructed. -/
theorem extraction [Fintype V] [Nonempty V] [Fintype A] [Nonempty A] [DecidableEq A] [DecidableEq V]
    (P : A → Equiv.Perm V) {lam : ℝ} (hP : Spectral P lam) (x : V) {n : ℕ} (s : Fin n → Option A) :
    let N := (Fintype.card V : ℝ)
    let p := output P x s
    ((∀ y, 0 ≤ p y) ∧ ∑ y, p y = 1) ∧ tvDist p (fun _ ↦ 1/N) ≤ lam^(freeCount s)*sqrt (N-1)/2 := by
  intro N p
  have hn : 0 < N := by dsimp [N]; positivity
  have hn' : 1 ≤ N := by dsimp [N]; exact_mod_cast (show 1 ≤ Fintype.card V from Fintype.card_pos)
  have hz (z : Option A) (a : A) : 0 ≤ atom z a := by cases z <;> simp [atom, apply_ite]
  refine ⟨⟨fun y ↦ sum_nonneg fun w _ ↦ by
    split <;> first | exact prod_nonneg fun i _ ↦ hz _ _ | rfl, output_sum P x s⟩, ?_⟩
  let g y := p y - 1/N
  have hc : (∑ y, |g y|)^2 ≤ N * ∑ y, (g y)^2 := by
    simpa only [card_univ, sq_abs] using
      (sq_sum_le_card_mul_sum_sq (s := univ) (f := fun y ↦ |g y|))
  rw [tvDist_eq_sum_abs_sub_div_two]; apply div_le_div_of_nonneg_right _ (by norm_num)
  change ∑ y, |g y| ≤ _
  apply (sq_le_sq₀ (sum_nonneg fun _ _ ↦ abs_nonneg _)
    (mul_nonneg (pow_nonneg hP.1 _) (sqrt_nonneg _))).mp
  rw [mul_pow, sq_sqrt (sub_nonneg.mpr hn')]
  have H := hc.trans (mul_le_mul_of_nonneg_left (contract P hP x s) hn.le)
  change _ ≤ N * ((lam ^ freeCount s)^2 * (1-1/N)) at H
  rw [mul_left_comm, mul_sub, mul_one, mul_one_div, div_self hn.ne'] at H; exact H

/-- **Constant spectral gap supplies a constant block length.** Corollary of
`exists_pow_lt_of_lt_one`: any real contraction parameter $0\le\lambda<1$ admits a positive
integer $h$ with $\lambda^h\le1/2$. This number need not depend on the input length or the
positions of its free symbols. The hypothesis $0\le\lambda$ matches the contraction parameters
of this module; the proof does not use it.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.4, Problem 6.11, pp. 208–209; the problem asks for asymptotic extraction parameters;
existence of a constant h with λʰ ≤ 1/2 at fixed gap is a supporting lemma proved here. -/
theorem halving_length {lam : ℝ} (_h₀ : 0 ≤ lam) (h₁ : lam < 1) :
    ∃ h : ℕ, 0 < h ∧ lam^h ≤ 1/2 := by
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (by norm_num : (0:ℝ) < 1/2) h₁
  exact ⟨n, Nat.pos_of_ne_zero (by rintro rfl; norm_num at hn), hn.le⟩

/-- **Conditional ternary-to-binary linear rate.**
Given a ternary permutation graph on $m$-bit vertices with parameter $0\le\lambda\le1$, take a
positive integer $h$ satisfying $\lambda^h\le1/2$. If at least $k$ input symbols are free and
$m\le\lfloor k/h\rfloor$, the output has TV at most $(\sqrt2/2)^{\lfloor k/h\rfloor}/2$. Thus a
supplied fixed-gap family at $m=\lfloor k/h\rfloor$ produces linearly many bits with exponentially
small error. No existence, explicitness or evaluation-time claim about that graph family is made.
Positivity of $h$ is not used by the proof.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.4, Problem 6.11, pp. 208–209; asks for an explicit ternary extractor with m = Ω(k) and ε =
2^{−Ω(k)}, hinting at a consistently labeled 3-regular expander. Here k counts free symbols: the
halving-length rate is conditional on a supplied graph family, not a construction. The proof
does not use h > 0. -/
theorem ternary_rate (m : ℕ) (P : Fin 3 → Equiv.Perm (Fin m → Bool)) {lam : ℝ}
    (hP : Spectral P lam) (hl : lam ≤ 1) {h k : ℕ} (_hh : 0 < h) (hhalf : lam ^ h ≤ 1 / 2)
    (hm : m ≤ k / h) (x : Fin m → Bool) {n : ℕ} (s : Fin n → Option (Fin 3))
    (hk : k ≤ freeCount s) :
    tvDist (output P x s) (fun _ ↦ 1 / (2:ℝ)^m) ≤ (sqrt 2/2)^(k/h)/2 := by
  let q := k/h
  have he : h*q ≤ freeCount s := (Nat.mul_div_le ..).trans hk
  have hpow : lam^(freeCount s) ≤ (1/2 : ℝ)^q := calc
    _ ≤ lam^(h*q) := pow_le_pow_of_le_one hP.1 hl he
    _ = (lam^h)^q := pow_mul ..
    _ ≤ _ := pow_le_pow_left₀ (pow_nonneg hP.1 _) hhalf _
  have hroot : sqrt ((2:ℝ)^m-1) ≤ (sqrt 2)^q := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity, ?_⟩
    rw [pow_right_comm, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
    exact (sub_le_self _ (by norm_num : (0:ℝ) ≤ 1)).trans (pow_le_pow_right₀ (by norm_num) hm)
  have H := (extraction P hP x s).2
  simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat]
    at H
  refine H.trans (div_le_div_of_nonneg_right ?_ (by norm_num))
  have hb := mul_le_mul hpow hroot (sqrt_nonneg _) (by positivity)
  simpa only [← mul_pow, one_div, div_eq_inv_mul, mul_one] using hb

/-- **Rate from a min-entropy promise in bits.** Suppose a length-$n$ ternary symbol-fixing
law assigns each word mass at most $2^{-k}$. With a fixed positive halving length $h$ and a
supplied ternary permutation graph of spectral parameter $0\le\lambda\le1$, $\lambda^h\le1/2$,
on $m=\lfloor k/(2h)\rfloor$-bit vertices, the seedless endpoint has TV at most
$(\sqrt{2}/2)^m/2$ from uniform. This conservative conversion uses $3\le4$ to distinguish
entropy in bits from the count of uniform ternary symbols.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.4, Problem 6.11, pp. 208–209; asks for an explicit ternary extractor with m = Ω(k) and ε =
2^{−Ω(k)}, hinting at a consistently labeled 3-regular expander. For k bits of min-entropy the
conditional proof uses 3 ≤ 4 to obtain m = ⌊k/(2h)⌋ and TV ≤ (1/√2)ᵐ/2; it constructs no
expander. -/
theorem bit_entropy_rate (k h : ℕ) (hh : 0 < h) {n : ℕ} (s : Fin n → Option (Fin 3))
    (hs : ∀ w, source s w ≤ 1 / (2 : ℝ) ^ k) :
    let m := (k / 2) / h
    ∀ (P : Fin 3 → Equiv.Perm (Fin m → Bool)) {lam : ℝ}, Spectral P lam → lam ≤ 1 →
      lam^h ≤ 1/2 → ∀ x, tvDist (output P x s) (fun _ ↦ 1/(2:ℝ)^m) ≤ (sqrt 2/2)^m/2 := by
  intro m P lam hP hl hb x
  let w := fun i ↦ (s i).getD 0
  have hw i : s i = none ∨ s i = some (w i) := by cases he : s i <;> simp [w, he]
  have H := hs w
  rw [(source_law s).2 w, ite_eq_left hw, Fintype.card_fin, one_div, inv_pow] at H
  have hn : (2:ℝ)^k ≤ (3:ℝ)^freeCount s := by
    have H' : 1 / (3:ℝ)^freeCount s ≤ 1 / (2:ℝ)^k := by simpa only [one_div, Nat.cast_ofNat] using H
    simpa using (div_le_div_iff₀ (by positivity) (by positivity)).mp H'
  have hc : 2^k ≤ 3^freeCount s := by exact_mod_cast hn
  have hd : 2^k ≤ 2^(2*freeCount s) := hc.trans (by
    rw [pow_mul]; exact Nat.pow_le_pow_left (by decide) _)
  have he := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hd
  exact ternary_rate m P hP hl hh hb le_rfl x s (by omega)

end MathlibExt.InformationTheory.SymbolFixingWalk
