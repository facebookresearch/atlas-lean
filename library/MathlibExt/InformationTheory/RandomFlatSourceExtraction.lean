/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.ProbabilityMassFunction.Uniform
public import MathlibExt.Probability.TotalVariationDistance
public import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Pi
import MathlibExt.Probability.HoeffdingBounded
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Extracting from a fixed flat source with a fully random table

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §6.1.3, Proposition 6.12, p. 175, and proof of Theorem 6.14, pp. 176–177: the former fixes a flat bit source before choosing a random function; the latter unions over supports using seeds.
Here both are finite table statements with explicit bounds, the seeded conclusion only for flat
sources. -/

public section

namespace InformationTheory.RandomFlatSource

open MeasureTheory ProbabilityTheory Finset Real
open MathlibExt.Probability.TotalVariationDistance MathlibExt.Probability.HoeffdingBounded

variable {X Y : Type*} [Fintype X] [Fintype Y] [Nonempty Y]
variable [MeasurableSpace Y] [MeasurableSingletonClass Y]

/-- **Full random function.**
For finite input and nonempty finite output alphabets, take the product of uniform output
measures, one for each input. A sample is a function on the entire input alphabet, not an
independently resampled value each time the same function input is queried.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §6.1.3, Proposition 6.12, p. 175: the function on bit strings is chosen uniformly;
here a single random function on arbitrary finite alphabets is constructed from independent
uniform entries. -/
noncomputable abbrev tableLaw (X Y : Type*) [Fintype X] [Fintype Y] [Nonempty Y]
    [MeasurableSpace Y] : Measure (X → Y) := Measure.pi fun _ : X ↦ (PMF.uniformFintype Y).toMeasure

/-- **Uniformity over complete functions.**
For finite alphabets with nonempty output and measurable singletons, the independent-entry
law is the uniform law on the function space. Thus any failure probability below refers
to one uniform choice among all $M^N$ full tables, where $N,M$ are the alphabet sizes.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §6.1.3, Proof of Proposition 6.12, p. 175: uniform functions have independent values on distinct inputs;
here equality of the product law and uniform law on all M^N tables is proved. -/
theorem tableLaw_uniform [DecidableEq X] :
    tableLaw X Y = (PMF.uniformFintype (X → Y)).toMeasure := by
  apply Measure.ext_of_singleton; intro f
  rw [tableLaw, Measure.pi_singleton, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
  simp only [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
    PMF.uniformFintype_apply, prod_const, card_univ, Fintype.card_fun, Nat.cast_pow,
    ENNReal.inv_pow]

/-- **Output on a fixed flat source.**
Choose one of $K>0$ distinct positions $x_i$ uniformly and apply the deterministic table $f$.
The resulting PMF on the output alphabet retains multiplicity if two positions collide.
The embedding $x$ is fixed independently of any later random choice of $f$.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §6.1.3, Proposition 6.12, p. 175: Ext acts on a fixed flat k-source;
here an injection enumerates K equiprobable inputs and its output PMF counts images with
multiplicity. -/
@[expose] noncomputable def output {K : ℕ} [NeZero K] (x : Fin K ↪ X) (f : X → Y) : PMF Y :=
  (PMF.uniformFintype (Fin K)).map (fun i ↦ f (x i))

/-- **Statistical error for a fixed table.**
With $K>0$ source positions and a nonempty finite output alphabet, take the total variation
distance between the output law on those uniform positions and the uniform output measure.
Both measures are probability measures; the error uses the supremum over measurable events.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §6.1.3, Proposition 6.12, p. 175: ε-closeness to uniform is tested over all output subsets;
here the error of a deterministic table is the total variation of its induced measure. -/
@[expose] noncomputable def error {K : ℕ} [NeZero K] (x : Fin K ↪ X) (f : X → Y) : ℝ :=
  totalVariationDist (output x f).toMeasure (PMF.uniformFintype Y).toMeasure

private lemma uniform_event (T : Finset Y) : (PMF.uniformFintype Y).toMeasure.real (T : Set Y) =
    T.card / (Fintype.card Y : ℝ) := by
  rw [measureReal_def, PMF.toMeasure_uniformFintype_apply _ T.measurableSet]
  simp [ENNReal.toReal_div]

/-- **Exact counting law for an event of full tables.**
On finite alphabets with discrete measurable output and nonempty output type, the probability
of any finite set $B$ of complete tables is $|B|/M^N$, even for an event depending on only
some entries. This is another way to read the fixed-source probability bound.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §6.1.3, Proof of Proposition 6.12, p. 175: probability is over all functions;
here any finite table event has exact probability |B|/M^N, not an asymptotic tail estimate. -/
theorem table_event (B : Finset (X → Y)) :
    (tableLaw X Y).real (B : Set (X → Y)) = B.card / (Fintype.card Y : ℝ) ^ Fintype.card X := by
  classical
  rw [tableLaw_uniform, uniform_event, Fintype.card_fun, Nat.cast_pow]

private noncomputable def hit (T : Finset Y) (y : Y) : ℝ := open Classical in if y ∈ T then 1 else 0

omit [Fintype X] [Fintype Y] [Nonempty Y] in
private lemma event_output {K : ℕ} [NeZero K] (x : Fin K ↪ X) (T : Finset Y) (f : X → Y) :
    (output x f).toMeasure.real (T : Set Y) = (1 / (K : ℝ)) * ∑ i, hit T (f (x i)) := by
  classical
  let g (i : Fin K) := f (x i)
  have hpre : g ⁻¹' (T : Set Y) = ↑(univ.filter fun i ↦ g i ∈ T) := by ext i; simp
  rw [output, measureReal_def, ← PMF.toMeasure_map _ _ (Measurable.of_discrete (f := g)),
    Measure.map_apply Measurable.of_discrete T.measurableSet]
  change (((PMF.uniformFintype (Fin K)).toMeasure (g ⁻¹' (T : Set Y))).toReal) = _
  rw [hpre, ← measureReal_def, uniform_event]; simp [hit, g, sum_boole, div_eq_inv_mul]

/-- **One output event concentrates.**
Fix $K>0$ distinct inputs from a finite input alphabet and a subset $T$ of a nonempty $M$-element
output alphabet. For the uniform full function and any $e\ge0$, the probability that the
empirical mass of $T$ exceeds its density by at least $e$ is at most $\exp(-2Ke^2)$. Independence
is derived from the table law and the distinctness of the chosen inputs.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §6.1.3, Proof of Proposition 6.12, p. 175: Chernoff concentration for a fixed event is stated with an unspecified exponent.
Here the one-sided upper tail at e≥0 is bounded by exp(−2Ke²). -/
theorem event_tail {K : ℕ} [NeZero K] (x : Fin K ↪ X) (T : Finset Y) {e : ℝ} (he : 0 ≤ e) :
    (tableLaw X Y).real {f | e ≤
      (output x f).toMeasure.real (T : Set Y) - T.card / (Fintype.card Y : ℝ)} ≤
      exp (-2 * K * e ^ 2) := by
  classical
  let Z (i : Fin K) (f : X → Y) := hit T (f (x i))
  have hm : Measurable (hit T) := Measurable.of_discrete
  have hi : iIndepFun Z (tableLaw X Y) :=
    (iIndepFun_pi (μ := fun _ : X ↦ (PMF.uniformFintype Y).toMeasure)
    (X := fun _ ↦ hit T) (fun _ ↦ hm.aemeasurable)).precomp x.injective
  have hI (i : Fin K) : ∫ f, Z i f ∂tableLaw X Y = T.card / (Fintype.card Y : ℝ) := by
    rw [show (∫ f, Z i f ∂tableLaw X Y) = ∫ y, hit T y ∂(PMF.uniformFintype Y).toMeasure from
      integral_comp_eval (μ := fun _ : X ↦ (PMF.uniformFintype Y).toMeasure) (i := x i)
        (f := hit T) hm.aestronglyMeasurable]
    have hh : hit T = (T : Set Y).indicator 1 := by
      funext y; by_cases hy : y ∈ T <;> simp [hit, Set.indicator, hy]
    rw [hh, integral_indicator_one T.measurableSet, uniform_event]
  have hZ (i : Fin K) : ∀ᵐ f ∂tableLaw X Y, Z i f ∈ Set.Icc 0 1 := Filter.Eventually.of_forall
    fun f ↦ by dsimp [Z, hit]; split_ifs <;> norm_num
  have hh := measureReal_avg_sub_ge_le hi
    (fun i ↦ (hm.comp (measurable_pi_apply (x i))).aemeasurable) hZ he
  have hn : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne K)
  simpa only [event_output, hI, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
    ← mul_assoc, one_div_mul_cancel hn, one_mul, sub_zero, one_pow, div_one, Z] using hh

omit [Fintype X] in
private lemma detected {K : ℕ} [NeZero K] (x : Fin K ↪ X) (f : X → Y) {e : ℝ} (he : e < error x f) :
    ∃ T : Finset Y, e <
      (output x f).toMeasure.real (T : Set Y) - T.card / (Fintype.card Y : ℝ) := by
  classical
  by_contra! h
  let μ := (output x f).toMeasure
  let ν := (PMF.uniformFintype Y).toMeasure
  have hd (s : Set Y) : μ.real s - ν.real s ≤ e := by
    have hh := h s.toFinset; rw [← uniform_event] at hh; simpa [μ, ν] using hh
  apply he.not_ge
  apply ciSup_le; intro s
  change |μ.real s.val - ν.real s.val| ≤ e
  rw [abs_le]; refine ⟨?_, hd _⟩
  have hh := hd s.valᶜ
  rw [probReal_compl_eq_one_sub s.property, probReal_compl_eq_one_sub s.property] at hh
  linarith

/-- **Fixed-source extraction with high probability.**
For a fixed injection of $K>0$ flat-source positions into a finite input alphabet, draw
a full function with independent uniform outputs on a nonempty alphabet of size $M$. The
probability that output total variation from uniform is greater than $e\ge0$ is bounded by
$\min(1,2^M\exp(-2Ke^2))$. The union is over output events, not over source supports.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §6.1.3, Proposition 6.12 and proof, p. 175: the book gives failure 2^(−Ω(Kε²)) for m=k−2log₂(1/ε)−O(1).
Here failure for one prescribed support is at most min(1,2^M exp(−2Ke²)) on finite alphabets,
unioning over events, not sources. -/
theorem failure_le {K : ℕ} [NeZero K] (x : Fin K ↪ X) {e : ℝ} (he : 0 ≤ e) :
    (tableLaw X Y).real {f | e < error x f} ≤
      min 1 (2 ^ (Fintype.card Y) * exp (-2 * K * e ^ 2)) := by
  refine le_min measureReal_le_one ?_
  let E (T : Finset Y) := {f : X → Y |
    e ≤ (output x f).toMeasure.real (T : Set Y) - T.card / (Fintype.card Y : ℝ)}
  have sub : {f | e < error x f} ⊆ ⋃ T, E T := fun f hf ↦ by
    obtain ⟨T, hT⟩ := detected x f hf; exact Set.mem_iUnion.mpr ⟨T, hT.le⟩
  apply (measureReal_mono sub).trans ((measureReal_iUnion_fintype_le E).trans ?_)
  calc _ ≤ ∑ _T : Finset Y, exp (-2 * K * e ^ 2) := sum_le_sum fun T _ ↦ event_tail x T he
       _ = _ := by simp [Fintype.card_finset]

/-- **Exponential success regime.**
For fixed support size $K>0$, tolerance $e\ge0$ and a nonempty output alphabet of size $M$ with
$M\ln 2\le Ke^2$, the failure probability is at most $\exp(-Ke^2)$. The exponent depends on the
support cardinality, not on its logarithm.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §6.1.3, Proposition 6.12, p. 175: the output bit-length loses 2log₂(1/ε)+O(1);
here M ln 2≤Ke² guarantees the explicit failure bound exp(−Ke²), with K and M cardinalities. -/
theorem exponential {K : ℕ} [NeZero K] (x : Fin K ↪ X) {e : ℝ} (he : 0 ≤ e)
    (hM : Fintype.card Y * log 2 ≤ K * e ^ 2) :
    (tableLaw X Y).real {f | e < error x f} ≤ exp (-(K : ℝ) * e ^ 2) := by
  apply (failure_le x he).trans ((min_le_right ..).trans ?_)
  rw [← exp_log (by norm_num : (0 : ℝ) < 2), ← exp_nat_mul, ← exp_add, exp_le_exp,
    exp_log (by norm_num : (0 : ℝ) < 2)]; linarith

omit [Fintype X] [Fintype Y] [Nonempty Y] in
/-- **Flat-source event mass as a collision count.**
For a fixed table into a nonempty finite output alphabet and $K>0$ distinct equiprobable
positions, the extracted mass of $T$ is the number of positions whose image lies in $T$, divided
by $K$. This counts repeated images separately and does not require uniformity on the image set.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §6.1.3, Proof of Proposition 6.12, p. 175: the proof identifies event mass with the fraction of support elements landing in T;
here that identity is proved for the finite output PMF, including collisions. -/
theorem output_event {K : ℕ} [NeZero K] [DecidableEq Y] (x : Fin K ↪ X) (T : Finset Y) (f : X → Y) :
    (output x f).toMeasure.real (T : Set Y) = ((univ.filter fun i ↦ f (x i) ∈ T).card : ℝ) / K := by
  rw [event_output, one_div_mul_eq_div]; congr 1
  calc _ = ∑ i, if f (x i) ∈ T then (1 : ℝ) else 0 := by
           apply sum_congr rfl; intro i _; by_cases h : f (x i) ∈ T <;> simp [hit, h]
       _ = _ := sum_boole (R := ℝ) (fun i ↦ f (x i) ∈ T) univ

omit [Fintype X] in
/-- **Room for a good deterministic table for the chosen source.**
If $e>0$, $K>0$ and $M\le Ke^2$, with a finite input alphabet and a nonempty output alphabet of
size $M$, some table extracts from the given $K$ equiprobable input positions with total
variation at most $e$. The witness may depend on the source; there is no simultaneous guarantee
from this assertion alone.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §6.1.3, Proposition 6.12, p. 175: high success probability is for each fixed flat source.
Here M≤Ke² and e>0 give a deterministic witness for that source, not one witness for all sources.
-/
theorem exists_table [Finite X] {K : ℕ} [NeZero K] (x : Fin K ↪ X) {e : ℝ} (he : 0 < e)
    (hM : (Fintype.card Y : ℝ) ≤ K * e ^ 2) : ∃ f : X → Y, error x f ≤ e := by
  let := Fintype.ofFinite X
  have hlog := log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
  have h := exponential x he.le ((mul_le_of_le_one_right (Nat.cast_nonneg _)
    (by linarith : log 2 ≤ 1)).trans hM)
  by_contra! hf
  rw [show {f : X → Y | e < error x f} = Set.univ from Set.eq_univ_of_forall hf] at h
  have he' : exp (-(K : ℝ) * e ^ 2) < 1 := exp_lt_one_iff.mpr (mul_neg_of_neg_of_pos
    (neg_neg_of_pos (Nat.cast_pos.mpr (NeZero.pos K))) (sq_pos_of_pos he))
  simpa using h.trans_lt he'

private noncomputable def positions {K : ℕ} (S : Finset X) (hS : S.card = K) : Fin K ↪ X :=
  ((Fintype.equivFinOfCardEq (by simpa using hS : Fintype.card S = K)).symm.toEmbedding).trans
    (Function.Embedding.subtype (fun x ↦ x ∈ S))

omit [Fintype X] in
private lemma in_positions {K : ℕ} (S : Finset X) (hS : S.card = K) (i : Fin K) :
    positions S hS i ∈ S := by apply Subtype.property

/-- **A binary table can fail on an adversarial flat source.**
If $N\ge2K$ and $K>0$, then for every fixed binary-output function on $N$ inputs there is
a choice of $K$ distinct source positions all sent to the same bit. Their output PMF is a
point mass. Here the source, unlike the one in the tail bound, can depend on the table.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §6.1.3, Proposition 6.11, p. 175: every Boolean function on n bits is constant on some (n−1)-source.
Here on N inputs, any K>0 with 2K≤N admits a K-element monochromatic support with point-mass
output. -/
theorem adversarial_bit {K : ℕ} [NeZero K] (hN : 2 * K ≤ Fintype.card X) (f : X → Bool) :
    ∃ (x : Fin K ↪ X) (b : Bool), output x f = PMF.pure b := by
  classical
  have hpart := card_filter_add_card_filter_not (s := (univ : Finset X)) (fun x ↦ f x = true)
  simp only [Bool.not_eq_true, card_univ] at hpart
  obtain ⟨b, hb⟩ : ∃ b : Bool, K ≤ (univ.filter fun x ↦ f x = b).card := by
    by_cases h : K ≤ (univ.filter fun x ↦ f x = true).card
    · exact ⟨true, h⟩
    · exact ⟨false, by omega⟩
  obtain ⟨S, hS, hcard⟩ := exists_subset_card_eq hb
  have hc : (fun i ↦ f (positions S hcard i)) = Function.const (Fin K) b :=
    funext fun i ↦ (mem_filter.mp (hS (in_positions S hcard i))).2
  exact ⟨positions S hcard, b, by rw [output, hc, PMF.map_const]⟩

/-- **Support positions for a weak seeded table.**
A fixed $K$-element input set $S$ and all $D$ seeds give $KD$ distinct table positions.
The index equivalence uses a basis-free enumeration of $S$ and the usual bijection for a
product of finite intervals. Each index goes to a pair of an element of $S$ and a seed, and
distinct indices go to distinct pairs.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §6.1.3, Definition 6.13 and proof of Theorem 6.14, p. 176: pairing a flat source with an independent seed gives a flat (k+d)-source;
here the KD distinct input–seed positions are enumerated explicitly. -/
noncomputable def seededPositions {K : ℕ} (D : ℕ) (S : Finset X) (hS : S.card = K) :
    Fin (K * D) ↪ X × Fin D := finProdFinEquiv.symm.toEmbedding.trans
      ((positions S hS).prodMap (Function.Embedding.refl (Fin D)))

/-- **One seeded table tested on all flat supports.**
For finite alphabets of sizes $N,M$ with $M>0$, sample one uniform table on the input-seed
pairs. For each input set of size $K>0$ use that set and an independent uniform seed among
$D>0$ choices. The probability that some set has output error above $e\ge0$ is at most
$\min(1,\binom NK2^M\exp(-2KDe^2))$. This is weak extraction (the seed is not output) and
only the stated flat sources are tested.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §6.1.3, Proof of Theorem 6.14, pp. 176–177, using Proposition 6.12, p. 175: union over flat supports for one seeded table.
Here the explicit weak-extraction failure bound is min(1,binom(N,K)2^M exp(−2KDe²)); the seed is
not output. -/
theorem seeded_failure_le (K D : ℕ) [NeZero K] [NeZero D] {e : ℝ} (he : 0 ≤ e) :
    (tableLaw (X × Fin D) Y).real {f | ∃ (S : Finset X) (hS : S.card = K),
      e < error (seededPositions D S hS) f} ≤
    min 1 ((Fintype.card X).choose K *
      ((2 : ℝ) ^ Fintype.card Y * exp (-2 * (K * D) * e ^ 2))) := by
  classical
  let supports := (univ : Finset X).powersetCard K
  let E (S : supports) := {f : X × Fin D → Y | e < error
    (seededPositions D S.val (mem_powersetCard.mp S.property).2) f}
  have sub : {f | ∃ (S : Finset X) (hS : S.card = K), e < error (seededPositions D S hS) f} ⊆
      ⋃ S, E S := by
    rintro f ⟨S, hS, hf⟩
    exact Set.mem_iUnion.mpr ⟨⟨S, mem_powersetCard.mpr ⟨subset_univ _, hS⟩⟩, hf⟩
  refine le_min measureReal_le_one ((measureReal_mono sub).trans ?_)
  apply (measureReal_iUnion_fintype_le E).trans
  calc _ ≤ ∑ _S : supports, 2 ^ Fintype.card Y * exp (-2 * (K * D : ℝ) * e ^ 2) := by
            apply sum_le_sum; intro S _
            have h := failure_le (Y := Y)
              (seededPositions D S.val (mem_powersetCard.mp S.property).2) he
            simpa only [Nat.cast_mul] using h.trans (min_le_right ..)
       _ = _ := by simp [supports]

/-- **Bit-length calibration for dyadic error.**
For a fixed support of $2^k$ distinct inputs, output alphabet of size $2^m$, and tolerance
$2^{-b}$, suppose $m+2b\le k$. The bad-table probability is at most $\exp(-2^{k-2b})$.
Here $k-2b$ is natural subtraction (clipped at zero in general, not clipped under this
hypothesis). There is no logarithmic convention hidden in the calibration.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §6.1.3, Proposition 6.12, p. 175: bit lengths satisfy m=k−2log₂(1/ε)−O(1) with an asymptotic failure exponent.
Here e=2^(−b) and m+2b≤k give failure at most exp(−2^(k−2b)); the natural difference is
nonnegative. -/
theorem dyadic (k m b : ℕ) (h : m + 2 * b ≤ k) (hY : Fintype.card Y = 2 ^ m)
    (x : Fin (2 ^ k) ↪ X) :
    (tableLaw X Y).real {f | 1 / (2 : ℝ) ^ b < error x f} ≤ exp (-(2 : ℝ) ^ (k - 2 * b)) := by
  have ha : (2 : ℝ) ^ k = 2 ^ (k - 2 * b) * (2 ^ b) ^ 2 := by
    rw [← pow_mul, ← pow_add]; congr 1; omega
  have he : ((2 ^ k : ℕ) : ℝ) * (1 / (2 : ℝ) ^ b) ^ 2 = (2 : ℝ) ^ (k - 2 * b) := by
    push_cast; rw [ha]; field_simp
  have hm : (Fintype.card Y : ℝ) ≤ (2 : ℝ) ^ (k - 2 * b) := by
    rw [hY]; push_cast; exact pow_le_pow_right₀ (by norm_num) (by omega)
  have hl : log 2 ≤ 1 := by linarith [log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hh := exponential x (show 0 ≤ 1 / (2 : ℝ) ^ b by positivity)
    ((mul_le_of_le_one_right (Nat.cast_nonneg _) hl).trans (hm.trans_eq he.symm))
  simpa only [neg_mul, he] using hh

/-- **One weak seeded table good for all flat sources.**
If $K,D>0$ and the bound $\binom NK2^M\exp(-2KDe^2)$ is strictly below one, there exists a single
function on input-seed pairs for which every $K$-element support yields output error at most
$e\ge0$. The sources tested here are uniform on their support; this theorem makes no reduction of
arbitrary min-entropy sources to flat ones. The input alphabet is finite and the output alphabet
is nonempty.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §6.1.3, Proof of Theorem 6.14, pp. 176–177: the book uses flat-source reduction and optimizes bit lengths for arbitrary k-sources.
Here an explicit union bound below one yields one weak seeded table for all K-element flat
supports only. -/
theorem exists_seeded_flat (K D : ℕ) [NeZero K] [NeZero D] {e : ℝ} (he : 0 ≤ e)
    (h : (Fintype.card X).choose K *
      ((2 : ℝ) ^ Fintype.card Y * exp (-2 * (K * D) * e ^ 2)) < 1) :
    ∃ f : X × Fin D → Y, ∀ (S : Finset X) (hS : S.card = K),
      error (seededPositions D S hS) f ≤ e := by
  classical
  by_contra! hall
  have hp := (seeded_failure_le (X := X) (Y := Y) K D he).trans_lt ((min_le_right ..).trans_lt h)
  rw [show {f : X × Fin D → Y | ∃ (S : Finset X) (hS : S.card = K),
    e < error (seededPositions D S hS) f} = Set.univ from Set.eq_univ_of_forall hall] at hp
  simp at hp

end InformationTheory.RandomFlatSource
