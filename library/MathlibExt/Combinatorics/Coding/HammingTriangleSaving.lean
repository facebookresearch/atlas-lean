/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.SimpleGraph.GoodmanTriangleBound
public import Mathlib.InformationTheory.Hamming
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import MathlibExt.InformationTheory.HammingBallVolume
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Exponential triangle saving in the one-fifth binary distance graph

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding
Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §4.5, Exercise 4.10(3), pp. 90–91 asks for an asymptotic power
saving for binary triangles at $d=n/5$. Here the strict cutoff is floored for all lengths and
an explicit exponent and prefactor are proved; the independent-set conclusion is not included.
-/

set_option linter.style.whitespace true
set_option linter.unusedFintypeInType true

@[expose] public section

namespace MathlibExt.Combinatorics.Coding.HammingTriangleSaving

open Finset Filter Topology Real
open MathlibExt.Combinatorics.SimpleGraph.GoodmanTriangleBound
open MathlibExt.InformationTheory.HammingBallVolume

private abbrev Word (n : ℕ) := Fin n → Bool

/-- **Binary graph with strict one-fifth threshold.**
Join distinct length-$n$ binary words if their Hamming distance is strictly less than
$\lfloor n/5\rfloor$. This uses the integer threshold for all lengths and equals the strict
threshold $n/5$ when five divides $n$.

Source: V. Guruswami, A. Rudra and M. Sudan,
[*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §4.5, Exercises 4.9 and 4.10(3), pp. 90–91 (graph model). -/
def fifthGraph (n : ℕ) : _root_.SimpleGraph (Fin n → Bool) where
  Adj u v := u ≠ v ∧ hammingDist u v < n / 5
  symm := ⟨fun u v h ↦ ⟨h.1.symm, (hammingDist_comm u v) ▸ h.2⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

instance (n : ℕ) : DecidableRel (fifthGraph n).Adj :=
  fun u v ↦ inferInstanceAs (Decidable (u ≠ v ∧ hammingDist u v < n / 5))

private abbrev BitTriple := Bool × Bool × Bool
private def agree (a : BitTriple) : ℕ := if a.1 = a.2.1 ∧ a.1 = a.2.2 then 1 else 0
private def pack {n : ℕ} : (Word n × Word n × Word n) ≃ (Fin n → BitTriple) where
  toFun p i := (p.1 i, p.2.1 i, p.2.2 i)
  invFun f := (fun i ↦ (f i).1, fun i ↦ (f i).2.1, fun i ↦ (f i).2.2)
  left_inv _ := rfl
  right_inv _ := rfl

/-- **Finite weighted triangle bound.**
For length $n$ and any $b$ with $10b\le n$, each ordered triangle in the strict one-fifth
binary Hamming graph has weight at least $7^{7b}$, assigning weight seven to an all-equal
coordinate and one to any other. The total weight of all ordered triples is $20^n$, giving
the stated integer bound before any limiting argument.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding
Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §4.5, Exercise 4.10(2)–(3), pp. 90–91 asks for triangle counting
and an asymptotic saving. The finite weight-seven argument for ordered triples and its $20^n$
total are proved here. -/
theorem weighted_count (n b : ℕ) (hb : 10 * b ≤ n) :
    (orderedTriangles (fifthGraph n)).card * 7 ^ (7 * b) ≤ 20 ^ n := by
  let T := orderedTriangles (fifthGraph n)
  let W (p : Word n × Word n × Word n) := ∏ i, 7 ^ agree (pack p i)
  have hweight (p : Word n × Word n × Word n) (hp : p ∈ T) : 7 ^ (7 * b) ≤ W p := by
    obtain ⟨⟨_, h₁⟩, ⟨_, h₂⟩, _, h₃⟩ := (mem_orderedTriangles (fifthGraph n)).mp hp
    have point (a c d : Bool) : 2 * agree (a,c,d) + (if a ≠ c then 1 else 0) +
        (if c ≠ d then 1 else 0) + (if a ≠ d then 1 else 0) = 2 := by decide +revert
    have hs := sum_congr (s₁ := (univ : Finset (Fin n))) rfl
      (fun i _ ↦ point (p.1 i) (p.2.1 i) (p.2.2 i))
    simp only [sum_add_distrib, ← mul_sum, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
      Nat.cast_id, ← card_filter] at hs
    change 2 * (∑ i, agree (pack p i)) + hammingDist p.1 p.2.1 + hammingDist p.2.1 p.2.2 +
      hammingDist p.1 p.2.2 = n * 2 at hs
    unfold W; rw [prod_pow_eq_pow_sum]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  calc
    _ = ∑ _p ∈ T, 7 ^ (7 * b) := by simp [T]
    _ ≤ ∑ p ∈ T, W p := sum_le_sum hweight
    _ ≤ ∑ p, W p := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ ↦ Nat.zero_le _)
    _ = ∑ z : Fin n → BitTriple, ∏ i, 7 ^ agree (z i) :=
      pack.sum_comp (fun z : Fin n → BitTriple ↦ ∏ i, 7 ^ agree (z i))
    _ = _ := by
      rw [← Fintype.prod_sum (fun (_ : Fin n) a ↦ 7 ^ agree a)]
      simp only [show (∑ a : BitTriple, 7 ^ agree a) = 20 by decide, prod_const, card_univ,
        Fintype.card_fin]

/-- **An interior Hamming shell bounds the maximum degree.**
When $b>0$ and $10b+10\le n$, the strict one-fifth graph on length-$n$ binary words has
maximum degree at least $\binom{10b}{2b}$. Every weight-$2b$ word is a neighbor of zero:
the extra ten positions in the length hypothesis keep this shell inside the strict cutoff.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding
Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §4.5, Exercise 4.10(3), pp. 90–91 asks for an asymptotic comparison
to the maximum degree. The interior-shell lower bound $\binom{10b}{2b}$ under $10b+10\le n$ is
an auxiliary estimate proved here. -/
theorem shell_le_degree {n b : ℕ} (hb : 0 < b) (hn : 10 * b + 10 ≤ n) :
    (10 * b).choose (2 * b) ≤ (fifthGraph n).maxDegree := by
  let G := fifthGraph n
  let z : Word n := fun _ ↦ false
  let f (s : Finset (Fin n)) (i : Fin n) := decide (i ∈ s)
  have hw (s : Finset (Fin n)) : hammingDist z (f s) = s.card := by
    unfold hammingDist; congr 1; ext i; simp [f, z]
  have hinj : Function.Injective f := by
    intro s t h; ext i; simpa [f] using congrArg (fun g ↦ g i = true) h
  calc
    _ ≤ n.choose (2 * b) := Nat.choose_le_choose _ (by omega)
    _ = ((univ : Finset (Fin n)).powersetCard (2 * b)).card := by simp
    _ ≤ (G.neighborFinset z).card := by
      apply card_le_card_of_injOn f _ hinj.injOn
      intro s hs
      have h := (mem_powersetCard.mp hs).2
      apply (G.mem_neighborFinset z (f s)).mpr
      change z ≠ f s ∧ hammingDist z (f s) < n / 5
      rw [← hammingDist_pos, hw, h]; omega
    _ ≤ _ := (G.card_neighborFinset_eq_degree z).trans_le (G.degree_le_maxDegree z)

private lemma central_lower {b : ℕ} (hb : 0 < b) :
    ((5 : ℝ)^10 / 4^8)^b ≤ (10 * (b : ℝ) + 1) * (10*b).choose (2*b) := by
  have h := central_term_ge (n := 10*b) (m := 2*b) (by omega) (by omega)
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  push_cast at h
  rw [show 2 * (b : ℝ) / (10*b) = 1/5 by field_simp; ring,
    show (1 : ℝ) - 1/5 = 4/5 by norm_num, show 10*b-2*b = 8*b by omega,
    pow_mul, pow_mul] at h
  have hmul := (div_le_iff₀ (by positivity)).mp h
  rw [mul_assoc (↑((10*b).choose (2*b)) : ℝ), ← mul_pow] at hmul
  have he : (1 / 5 : ℝ) ^ 2 * (4 / 5) ^ 8 = (5 ^ 10 / 4 ^ 8 : ℝ)⁻¹ := by norm_num
  rw [he, inv_pow] at hmul
  apply (one_le_div₀ (by positivity : (0 : ℝ) < (5 ^ 10 / 4 ^ 8 : ℝ) ^ b)).mp
  simpa [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using hmul

private noncomputable abbrev A : ℝ := 10^10 / 7^7
private noncomputable abbrev D : ℝ := 5^10 / 4^8

private lemma degree_eventually : ∀ᶠ b : ℕ in atTop, 128 ^ b ≤ ((10*b).choose (2*b) : ℝ) := by
  have h₀ : 0 ≤ (128:ℝ) / D := by norm_num [D]
  have h₁ : (128:ℝ) / D < 1 := by norm_num [D]
  have hp := tendsto_pow_atTop_nhds_zero_of_lt_one h₀ h₁
  have hh := tendsto_self_mul_const_pow_of_lt_one h₀ h₁
  have ht : Tendsto (fun b : ℕ ↦ (10 * (b:ℝ) + 1) * (128 / D)^b) atTop (𝓝 0) := by
    have H := (hh.const_mul 10).add hp
    rw [mul_zero, add_zero] at H
    exact H.congr' (Eventually.of_forall (fun b ↦ by dsimp; ring))
  filter_upwards [ht.eventually_le_const (by norm_num : (0 : ℝ) < 1), eventually_ge_atTop 1]
    with b he hb
  have hpos : (0:ℝ) < D ^ b := by positivity
  rw [div_pow, ← mul_div_assoc, div_le_one hpos] at he
  have h := central_lower hb
  exact (mul_le_mul_iff_right₀ (by positivity : 0 < 10 * (b:ℝ) + 1)).mp (he.trans h)

private lemma bounds : ∀ᶠ n : ℕ in atTop,
    let b := n / 10 - 1
    let G := fifthGraph n
    ((orderedTriangles G).card : ℝ) ≤ (2 : ℝ) ^ n * 10 ^ 19 * A ^ b ∧
      (128 : ℝ) ^ b ≤ G.maxDegree := by
  have hb : Tendsto (fun n : ℕ ↦ n / 10 - 1) atTop atTop := by
    apply tendsto_atTop.mpr
    intro c; filter_upwards [eventually_ge_atTop (10 * (c + 1))] with n hn; omega
  filter_upwards [hb.eventually degree_eventually, eventually_ge_atTop 20] with n hdeg hn
  intro b G
  have h₁ : 10 * b + 10 ≤ n := by dsimp [b]; omega
  have h₂ : n ≤ 19 + 10 * b := by dsimp [b]; omega
  have hweight : ((orderedTriangles G).card : ℝ) * 7 ^ (7 * b) ≤ 20 ^ n := by
    exact_mod_cast weighted_count n b (by omega)
  refine ⟨?_, hdeg.trans (by exact_mod_cast shell_le_degree (by dsimp [b]; omega : 0 < b) h₁)⟩
  change _ ≤ (2 : ℝ)^n * 10^19 * ((10:ℝ)^10 / 7^7)^b
  rw [div_pow, ← mul_div_assoc, le_div_iff₀ (by positivity), ← pow_mul]
  calc
    _ ≤ (20 : ℝ)^n := hweight
    _ = 2 ^ n * 10 ^ n := by rw [← mul_pow]; norm_num
    _ ≤ (2 : ℝ)^n * 10 ^ (19 + 10 * b) :=
      mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) h₂) (by positivity)
    _ = _ := by rw [pow_add, pow_mul]; ring

/-- **Explicit exponential saving against the degree-squared bound.**
For every sufficiently large length $n$, let $G$ be the binary Hamming graph with distinct
vertices adjacent at distance strictly below $\lfloor n/5\rfloor$, let $\Delta$ be its maximum
degree, and put $b=\lfloor n/10\rfloor-1$. Its ordered triangle count is at most
$10^{19}2^n\Delta^2\theta^b$, where $\theta=10^{10}/(7^7\,128^2)<1$. The bound holds
across all residue classes of $n$, not only along multiples of ten.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding
Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §4.5, Exercise 4.10(3), pp. 90–91 asks for a big-O saving for
unordered triangles. The explicit exponential factor for ordered triangles and the treatment of
all residues of $n$ with a floored cutoff are proved here.
-/
theorem exponential_saving :
    let θ := (10 : ℝ)^10 / (7^7 * 128^2)
    0 < θ ∧ θ < 1 ∧ ∀ᶠ n : ℕ in atTop, let G := fifthGraph n
      ((orderedTriangles G).card : ℝ) ≤
        10^19 * 2^n * (G.maxDegree : ℝ)^2 * θ ^ (n / 10 - 1) := by
  intro θ
  refine ⟨by norm_num [θ], by norm_num [θ], ?_⟩
  filter_upwards [bounds] with n h
  let b := n / 10 - 1
  obtain ⟨ht, hd⟩ := h
  have hx : A ^ b = ((128 : ℝ)^b)^2 * θ^b := by
    rw [pow_right_comm, ← mul_pow]
    congr 1; norm_num [A, θ]
  change _ ≤ 10^19 * 2^n * ((fifthGraph n).maxDegree : ℝ)^2 * θ^b
  calc
    _ ≤ _ := ht
    _ = 10^19 * (2 : ℝ)^n * ((128 : ℝ)^b)^2 * θ^b := by rw [hx]; ring
    _ ≤ _ := by gcongr

/-- **Power saving for actual Hamming-graph triangles.**
At every sufficiently large binary length $n$, set $N=2^n$. Join distinct words at distance
strictly below $\lfloor n/5\rfloor$, and write $\Delta$ for the graph's maximum degree. Its
number of unordered triangles is at most $10^{19} N\Delta^{39/20}$, so one may take
$\eta=1/20$ in the saving over $N\Delta^2$. No independent-set or coding bound is claimed.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding
Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §4.5, Exercise 4.10(3), pp. 90–91 asks for some $\eta>0$ in an
asymptotic triangle bound. Here the proof gives $\eta=1/20$ and prefactor $10^{19}$ for
unordered triangles with the floored strict cutoff. -/
theorem triangle_power_saving : ∀ᶠ n : ℕ in atTop, let G := fifthGraph n
    ((G.cliqueFinset 3).card : ℝ) ≤ 10^19 * 2^n * (G.maxDegree : ℝ) ^ (39 / 20 : ℝ) := by
  have hbase : A ≤ (128 : ℝ) ^ (39 / 20 : ℝ) := by
    rw [show (39 / 20 : ℝ) = (39 : ℕ) * (20 : ℝ)⁻¹ by norm_num,
      Real.rpow_natCast_mul (by norm_num), Real.le_rpow_inv_iff_of_pos (by positivity)
        (by positivity) (by norm_num)]
    norm_num [A, ← Real.rpow_natCast]
  filter_upwards [bounds] with n h
  let G := fifthGraph n
  let b := n / 10 - 1
  obtain ⟨ht, hd⟩ := h
  have hcl : (G.cliqueFinset 3).card ≤ (orderedTriangles G).card := by
    rw [card_orderedTriangles_eq_six_mul]; omega
  have hpow : A^b ≤ (G.maxDegree : ℝ) ^ (39 / 20 : ℝ) := calc
    _ ≤ ((128 : ℝ) ^ (39 / 20 : ℝ)) ^ b := pow_le_pow_left₀ (by positivity) hbase _
    _ = ((128 : ℝ)^b) ^ (39 / 20 : ℝ) := by
      rw [← Real.rpow_mul_natCast (by norm_num), mul_comm, Real.rpow_natCast_mul (by norm_num)]
    _ ≤ _ := Real.rpow_le_rpow (by positivity) hd (by norm_num)
  calc
    _ ≤ ((orderedTriangles G).card : ℝ) := by exact_mod_cast hcl
    _ ≤ _ := ht
    _ ≤ _ := by rw [mul_comm (10 ^ 19 : ℝ)]; gcongr

end MathlibExt.Combinatorics.Coding.HammingTriangleSaving
