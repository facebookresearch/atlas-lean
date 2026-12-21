/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Set.Card
public import Mathlib.Topology.MetricSpace.Pseudo.Defs
import MathlibExt.Combinatorics.Additive.Freiman
import Mathlib.Combinatorics.Additive.CauchyDavenport
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.Round
import Mathlib.Tactic

/-!
# Sumsets of sets of density zero

At a cutoff with bounded doubling, Freiman's progression theorem places the positive part of
an initial segment in a box of bounded rank. Simultaneous approximation of its generators
puts it in separated bands. One application produces a gap across a doubling of the cutoff;
a second gives a nonconstant additive row coordinate on that prefix. Counting the top rows
of its sumset gives the lower bound.

Source: T. F. Bloom, Erdős Problems, Problem #245. UnsolvedMath record UM-30006790 (`EP-245`),
dataset ulamai/UnsolvedMath v1.8.0, CC BY 4.0.
-/

@[expose] public section

namespace MathlibExt.Combinatorics.SumsetGrowthZeroDensityErdosProblem245Wanted

open Filter Topology Finset
open scoped Pointwise

/-- **Erdős Problem 245 on sumsets of sets of density zero.** For $N \in \mathbb{N}$ write
$[1, N] = \{1, \dots, N\}$, and for $A \subseteq \mathbb{N}$ write
$A + A = \{a + b \mid a, b \in A\}$. This is the statement that for every infinite set
$A \subseteq \mathbb{N}$ with $\lvert A \cap [1, N] \rvert / N \to 0$ as $N \to \infty$ and every
real $\varepsilon > 0$, there are infinitely many $N$ with
$\lvert (A + A) \cap [1, N] \rvert > (3 - \varepsilon) \lvert A \cap [1, N] \rvert$. This expresses
$\limsup_{N \to \infty} \lvert (A + A) \cap [1, N] \rvert / \lvert A \cap [1, N] \rvert \ge 3$. -/
def sumsetRatioLimsupAtLeastThree : Prop :=
  ∀ A : Set ℕ, A.Infinite →
    Tendsto (fun N : ℕ => ((A ∩ Set.Icc 1 N).ncard : ℝ) / N) atTop (𝓝 0) →
    ∀ ε : ℝ, 0 < ε → ∃ᶠ N : ℕ in atTop,
      (3 - ε) * (A ∩ Set.Icc 1 N).ncard < ((A + A) ∩ Set.Icc 1 N).ncard

-- Removing the top row contributes the top two distinct row sums, in addition to all sums
-- of the remaining rows. If only one row remains, its size cancels the one - row deficit.
private lemma row_count (f : ℤ → ℤ) (B : Finset ℤ)
    (hf : ∀ a ∈ B, ∀ b ∈ B, f (a + b) = f a + f b) (ht : 2 ≤ (B.image f).card) :
    3 * B.card ≤ (B + B).card + 2 * (B.image f).card := by
  classical
  induction B using Finset.strongInductionOn with
  | _ B ih =>
    have hI := card_pos.mp (show 0 < (B.image f).card by omega)
    let m := (B.image f).max' hI
    have hm : m ∈ B.image f := max'_mem _ _
    let X := B.filter (fun a => f a = m)
    let E := B.filter (fun a => f a ≠ m)
    have hXB : X ⊆ B := filter_subset _ _
    have hEB : E ⊆ B := filter_subset _ _
    have hXval {x} (hx : x ∈ X) : f x = m := (mem_filter.mp hx).2
    have hEne {x} (hx : x ∈ E) : f x ≠ m := (mem_filter.mp hx).2
    obtain ⟨u, hu, hum⟩ := mem_image.mp hm
    have huX : u ∈ X := mem_filter.mpr ⟨hu, hum⟩
    have hX : X.Nonempty := ⟨u, huX⟩
    have hsplit : X.card + E.card = B.card := by
      simpa [X, E] using card_filter_add_card_filter_not (s := B) (p := fun a => f a = m)
    have himg : B.image f = insert m (E.image f) := by
      ext j
      constructor
      · rintro hj
        obtain ⟨a, ha, rfl⟩ := mem_image.mp hj
        by_cases h : f a = m
        · exact mem_insert.mpr (Or.inl h)
        · exact mem_insert.mpr (Or.inr (mem_image_of_mem _ (mem_filter.mpr ⟨ha, h⟩)))
      · intro hj
        rcases mem_insert.mp hj with rfl | hj
        · exact hm
        · exact image_subset_image hEB hj
    have hmE : m ∉ E.image f := by
      intro h
      obtain ⟨a, ha, he⟩ := mem_image.mp h
      exact hEne ha he
    have hcardI : (B.image f).card = (E.image f).card + 1 := by
      rw [himg, card_insert_of_notMem hmE]
    have hIE := card_pos.mp (show 0 < (E.image f).card by omega)
    let n := (E.image f).max' hIE
    have hn : n ∈ E.image f := max'_mem _ _
    obtain ⟨v, hv, hvn⟩ := mem_image.mp hn
    have hnm : n < m := lt_of_le_of_ne
      (le_max' _ _ (image_subset_image hEB hn)) (fun e => hEne hv (hvn.trans e))
    let Y := E.filter (fun a => f a = n)
    have hY : Y.Nonempty := ⟨v, mem_filter.mpr ⟨hv, hvn⟩⟩
    have hYB : Y ⊆ B := (filter_subset _ _).trans hEB
    have hYY {y} (hy : y ∈ Y) : f y = n := (mem_filter.mp hy).2
    have hEE {z} (hz : z ∈ E + E) : f z ≤ n + n := by
      obtain ⟨a, ha, b, hb, rfl⟩ := mem_add.mp hz
      rw [hf _ (hEB ha) _ (hEB hb)]
      exact add_le_add (le_max' _ _ (mem_image_of_mem _ ha)) (le_max' _ _ (mem_image_of_mem _ hb))
    have hXY {z} (hz : z ∈ X + Y) : f z = m + n := by
      obtain ⟨a, ha, b, hb, rfl⟩ := mem_add.mp hz
      rw [hf _ (hXB ha) _ (hYB hb), hXval ha, hYY hb]
    have hXX {z} (hz : z ∈ X + X) : f z = m + m := by
      obtain ⟨a, ha, b, hb, rfl⟩ := mem_add.mp hz
      rw [hf _ (hXB ha) _ (hXB hb), hXval ha, hXval hb]
    have h₁ : Disjoint (E + E) (X + Y) := disjoint_left.mpr fun _ h₁ h₂ => by
      have := hEE h₁; have := hXY h₂; omega
    have h₂ : Disjoint ((E + E) ∪ (X + Y)) (X + X) := disjoint_left.mpr fun _ h₁ h₂ => by
      have := hXX h₂
      rcases mem_union.mp h₁ with h | h
      · have := hEE h; omega
      · have := hXY h; omega
    have hsub : ((E + E) ∪ (X + Y)) ∪ (X + X) ⊆ B + B :=
      union_subset (union_subset (add_subset_add hEB hEB) (add_subset_add hXB hYB))
        (add_subset_add hXB hXB)
    have hh := card_le_card hsub
    rw [card_union_of_disjoint h₂, card_union_of_disjoint h₁] at hh
    have h₃ := cauchy_davenport_of_isAddTorsionFree hX hX
    have h₄ := cauchy_davenport_of_isAddTorsionFree hX hY
    by_cases h : 2 ≤ (E.image f).card
    · have hlt : E ⊂ B := Finset.ssubset_iff_subset_ne.mpr ⟨hEB, fun he => by
        have he' : u ∈ E := by simpa only [he] using hu
        exact hEne he' hum⟩
      have := ih E hlt (fun a ha b hb => hf a (hEB ha) b (hEB hb)) h
      omega
    · have hsingle : E.image f = {n} := by
        symm
        apply eq_of_subset_of_card_le (singleton_subset_iff.mpr hn)
        simpa using (show (E.image f).card ≤ 1 by omega)
      have hYE : Y = E := filter_eq_self.mpr fun a ha => by
        have := mem_image_of_mem f ha
        rwa [hsingle, mem_singleton] at this
      have h₅ := cauchy_davenport_of_isAddTorsionFree (show E.Nonempty from ⟨v, hv⟩)
        (show E.Nonempty from ⟨v, hv⟩)
      rw [hYE] at h₄ hh
      omega

-- One translate of the zero row for every occupied row; the row number separates translates.
private lemma row_product {F B : Finset ℤ} (hFB : F ⊆ B) {f : ℤ → ℤ}
    (hF : ∀ a ∈ F, f a = 0) (hf : ∀ a ∈ B, ∀ b ∈ B, f (a + b) = f a + f b) :
    (B.image f).card * F.card ≤ (B + B).card := by
  classical
  let r (i : ℤ) := if hi : i ∈ B.image f then (mem_image.mp hi).choose else 0
  have hr {i} (hi : i ∈ B.image f) : r i ∈ B ∧ f (r i) = i := by
    simpa only [r, dite_eq_left hi] using (mem_image.mp hi).choose_spec
  rw [← card_product]
  apply card_le_card_of_injOn (fun p : ℤ × ℤ => r p.1 + p.2)
  · rintro ⟨i, x⟩ hp
    obtain ⟨hi, hx⟩ := mem_product.mp hp
    exact add_mem_add (hr hi).1 (hFB hx)
  · rintro ⟨i, x⟩ hp ⟨j, y⟩ hq he
    obtain ⟨hi, hx⟩ := mem_product.mp hp
    obtain ⟨hj, hy⟩ := mem_product.mp hq
    change r i + x = r j + y at he
    have hij := congrArg f he
    rw [hf _ (hr hi).1 _ (hFB hx), hf _ (hr hj).1 _ (hFB hy), (hr hi).2, (hr hj).2,
      hF x hx, hF y hy] at hij
    have e : i = j := by omega
    subst j
    exact Prod.ext rfl (add_left_cancel he)

-- A bounded - doubling set lies in a progression whose coefficient box has volume O(|B|).
-- Include the translate as one more generator so that the ensuing coordinate is additive.
private lemma box_cover : ∃ C : ℕ, 0 < C ∧ ∀ B : Finset ℤ, B.Nonempty →
    (B + B).card ≤ 6 * B.card → ∃ (d S : ℕ) (w : Fin d → ℤ) (l : Fin d → ℕ),
      0 < S ∧ 8 * d ≤ S ∧ (∀ i, 0 < l i) ∧ (∏ i, S * l i) ≤ C * B.card ∧
      ∀ a ∈ B, ∃ c : Fin d → ℕ, (∀ i, c i ≤ l i) ∧ a = ∑ i, (c i : ℤ) * w i := by
  obtain ⟨D, K, h⟩ := MathlibExt.Combinatorics.Additive.FreimanBSGWanted.freiman 6
  obtain ⟨K', hK'⟩ := exists_nat_gt (max K 0)
  let S := 8 * (D + 1)
  have hS : 0 < S := by dsimp [S]; omega
  have hk' : 0 < K' := by exact_mod_cast (le_max_right K 0).trans_lt hK'
  refine ⟨S ^ (D + 1) * K', by positivity, fun B hB hBB => ?_⟩
  obtain ⟨d, x₀, x, k, hd, -, hk, hprod, hrep⟩ := h B hB (by exact_mod_cast hBB)
  have hv : (∏ i, k i) ≤ K' * B.card := by
    exact_mod_cast hprod.trans (mul_le_mul_of_nonneg_right
      ((le_max_left K 0).trans hK'.le) (Nat.cast_nonneg _))
  refine ⟨d + 1, S, Fin.cons x₀ x, Fin.cons 1 k, hS, by dsimp [S]; omega,
    fun i => Fin.cases (by simp) (fun j => by simpa using hk j) i, ?_, ?_⟩
  · simp only [prod_mul_distrib, prod_const, card_univ, Fintype.card_fin, Fin.prod_univ_succ,
      Fin.cons_zero, Fin.cons_succ, one_mul]
    calc S ^ (d + 1) * ∏ i, k i ≤ S ^ (D + 1) * (K' * B.card) := by gcongr
      _ = _ := by ring
  · intro a ha
    obtain ⟨c, hc, he⟩ := hrep a ha
    refine ⟨Fin.cons 1 c, fun i => Fin.cases (by simp) (fun j => by simpa using (hc j).le) i, ?_⟩
    simpa [Fin.sum_univ_succ] using he

private noncomputable def bin (q : ℕ) (hq : 0 < q) (y : ℝ) : Fin q :=
  ⟨⌊(q : ℝ) * Int.fract y⌋₊, (Nat.floor_lt (by positivity)).mpr (by
    simpa using mul_lt_mul_of_pos_left (Int.fract_lt_one y)
      (show (0 : ℝ) < q by exact_mod_cast hq))⟩

private lemma same_bin {q : ℕ} (hq : 0 < q) {u v : ℝ} (h : bin q hq u = bin q hq v) :
    |u - v - ((⌊u⌋ - ⌊v⌋ : ℤ) : ℝ)| * q ≤ 1 := by
  have e : ⌊(q : ℝ) * Int.fract u⌋₊ = ⌊(q : ℝ) * Int.fract v⌋₊ := congrArg Fin.val h
  have hu := Nat.floor_le (mul_nonneg (Nat.cast_nonneg q) (Int.fract_nonneg u))
  have hv := Nat.floor_le (mul_nonneg (Nat.cast_nonneg q) (Int.fract_nonneg v))
  have hu' := Nat.lt_floor_add_one ((q : ℝ) * Int.fract u)
  have hv' := Nat.lt_floor_add_one ((q : ℝ) * Int.fract v)
  rw [e] at hu hu'
  rw [← abs_of_nonneg (Nat.cast_nonneg (α := ℝ) q), ← abs_mul, abs_le]
  simp only [Int.fract, Int.cast_sub] at *
  constructor <;> linarith only [hu, hv, hu', hv']

-- A frequency between 1 / M and 1 / H sends all elements close to integers. The pigeonholes
-- have unequal widths, inversely proportional to the corresponding coefficient ranges.
private lemma band_frequency {B : Finset ℤ} {M H d S : ℕ} (w : Fin d → ℤ) (l : Fin d → ℕ)
    (hM : 0 < M) (hS : 0 < S) (hd : 8 * d ≤ S) (hl : ∀ i, 0 < l i)
    (hroom : H * (∏ i, S * l i) ≤ M)
    (hrep : ∀ a ∈ B, ∃ c : Fin d → ℕ, (∀ i, c i ≤ l i) ∧ a = ∑ i, (c i : ℤ) * w i) :
    ∃ θ : ℝ, 0 < θ ∧ θ * H ≤ 1 ∧ 1 ≤ θ * M ∧
      ∀ a ∈ B, |θ * a - (round (θ * a) : ℝ)| ≤ 1 / 8 := by
  classical
  let P := ∏ i, S * l i
  let y (u : Fin (P + 1)) (i : Fin d) := (u.val : ℝ) * w i / M
  let key (u : Fin (P + 1)) (i : Fin d) := bin (S * l i) (Nat.mul_pos hS (hl i)) (y u i)
  have hsize : Fintype.card ((i : Fin d) → Fin (S * l i)) < Fintype.card (Fin (P + 1)) := by
    simp [P, Fintype.card_pi]
  obtain ⟨u, v, hne, he⟩ := Fintype.exists_ne_map_eq_of_card_lt key hsize
  obtain ⟨u, v, huv, he⟩ : ∃ u v : Fin (P + 1), u < v ∧ key u = key v := by
    rcases lt_or_gt_of_ne hne with h | h
    · exact ⟨u, v, h, he⟩
    · exact ⟨v, u, h, he.symm⟩
  let θ := ((v.val : ℝ) - u.val) / M
  have huv' : u.val < v.val := huv
  have hMr : (0 : ℝ) < M := by exact_mod_cast hM
  have hSr : (0 : ℝ) < S := by exact_mod_cast hS
  have hθ : θ * M = (v.val : ℝ) - u.val := div_mul_cancel₀ _ hMr.ne'
  have hdif : v.val - u.val ≤ P := by omega
  have hod : ((v.val : ℝ) - u.val) * H ≤ M := by
    have hh := (Nat.mul_le_mul_left H hdif).trans hroom
    rw [mul_comm] at hh
    have hz : ((v.val - u.val : ℕ) : ℝ) * H ≤ M := by exact_mod_cast hh
    rwa [Nat.cast_sub huv'.le] at hz
  refine ⟨θ, div_pos (sub_pos.mpr (by exact_mod_cast huv')) hMr, ?_, ?_, ?_⟩
  · refine le_of_mul_le_mul_right (a := (M : ℝ)) ?_ hMr
    calc θ * H * M = (θ * M) * H := by ring
      _ ≤ 1 * M := by simpa [hθ] using hod
  · rw [hθ]
    have hh : (u.val : ℝ) + 1 ≤ v.val := by exact_mod_cast (show u.val + 1 ≤ v.val from huv')
    linarith
  · intro a ha
    obtain ⟨c, hc, rfl⟩ := hrep a ha
    let z (i : Fin d) := ⌊y v i⌋ - ⌊y u i⌋
    have hcoord (i : Fin d) : |θ * w i - (z i : ℝ)| * (S * l i) ≤ 1 := by
      have hh := same_bin (Nat.mul_pos hS (hl i)) (congrFun he.symm i)
      have he' : y v i - y u i = θ * w i := by dsimp [y, θ]; ring
      simpa only [Nat.cast_mul, he', z] using hh
    have herr (i : Fin d) : |(c i : ℝ) * (θ * w i - (z i : ℝ))| ≤ 1 / S := by
      rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _), le_div_iff₀ hSr]
      calc (c i : ℝ) * |θ * w i - (z i : ℝ)| * S ≤
            (l i : ℝ) * |θ * w i - (z i : ℝ)| * S := by gcongr; exact_mod_cast hc i
        _ = |θ * w i - (z i : ℝ)| * (S * l i) := by ring
        _ ≤ 1 := hcoord i
    let b : ℤ := ∑ i, (c i : ℤ) * z i
    have hnear : |θ * ((∑ i, (c i : ℤ) * w i : ℤ) : ℝ) - (b : ℝ)| ≤ 1 / 8 := by
      have he' : θ * ((∑ i, (c i : ℤ) * w i : ℤ) : ℝ) - (b : ℝ) =
          ∑ i, (c i : ℝ) * (θ * w i - (z i : ℝ)) := by
        simp only [b, Int.cast_sum, Int.cast_mul, Int.cast_natCast, mul_sum, ← sum_sub_distrib]
        apply sum_congr rfl; intro i _; ring
      rw [he']
      calc _ ≤ ∑ i, |(c i : ℝ) * (θ * w i - (z i : ℝ))| := Finset.abs_sum_le_sum_abs ..
        _ ≤ ∑ _i : Fin d, (1 : ℝ) / S := sum_le_sum fun i _ => herr i
        _ ≤ 1 / 8 := by
          simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one_div]
          rw [div_le_div_iff₀ hSr (by norm_num)]
          have hh : (8 : ℝ) * d ≤ S := by exact_mod_cast hd
          linarith
    have he' : round (θ * ((∑ i, (c i : ℤ) * w i : ℤ) : ℝ)) = b := by
      apply round_eq_iff.mpr
      rw [abs_le] at hnear
      constructor <;> linarith
    rwa [he']

private noncomputable def posPart (A : Set ℕ) (N : ℕ) : Finset ℕ := by
  classical exact (Finset.Icc 1 N).filter (· ∈ A)

private noncomputable def cut (A : Set ℕ) (N : ℕ) : Finset ℤ :=
  (posPart A N).image (Nat.cast : ℕ → ℤ)

private lemma mem_part {A : Set ℕ} {N x : ℕ} :
    x ∈ posPart A N ↔ 1 ≤ x ∧ x ≤ N ∧ x ∈ A := by
  classical simp [posPart, and_assoc]

private lemma card_cut (A : Set ℕ) (N : ℕ) : (cut A N).card = (A ∩ Set.Icc 1 N).ncard := by
  classical
  have hh : (posPart A N : Set ℕ) = A ∩ Set.Icc 1 N := by
    ext x; simp [mem_part, and_comm, and_left_comm, and_assoc]
  rw [cut, card_image_of_injective _ Nat.cast_injective, ← hh, Set.ncard_coe_finset]

private lemma cut_mono (A : Set ℕ) {n m : ℕ} (h : n ≤ m) : cut A n ⊆ cut A m := by
  apply image_subset_image
  intro x hx
  obtain ⟨h₁, h₂, h₃⟩ := mem_part.mp hx
  exact mem_part.mpr ⟨h₁, h₂.trans h, h₃⟩

private lemma cut_add (A : Set ℕ) (N : ℕ) : cut A N + cut A N ⊆ cut (A + A) (2 * N) := by
  intro z hz
  obtain ⟨x, hx, y, hy, rfl⟩ := mem_add.mp hz
  obtain ⟨a, ha, rfl⟩ := mem_image.mp hx
  obtain ⟨b, hb, rfl⟩ := mem_image.mp hy
  obtain ⟨ha₁, ha₂, ha₃⟩ := mem_part.mp ha
  obtain ⟨hb₁, hb₂, hb₃⟩ := mem_part.mp hb
  exact mem_image.mpr ⟨a + b, mem_part.mpr ⟨by omega, by omega, Set.add_mem_add ha₃ hb₃⟩,
    Nat.cast_add ..⟩

private lemma many (A : Set ℕ) (hA : A.Infinite) (r : ℕ) : ∃ n, r ≤ (cut A n).card := by
  classical
  obtain ⟨F, hFA, hF⟩ := hA.exists_subset_card_eq (r + 1)
  refine ⟨F.sup id, ?_⟩
  have hs : F.erase 0 ⊆ posPart A (F.sup id) := by
    intro a ha
    obtain ⟨ha₀, haF⟩ := mem_erase.mp ha
    exact mem_part.mpr ⟨by omega, le_sup (f := id) haF, hFA haF⟩
  have hh := card_le_card hs
  rw [cut, card_image_of_injective _ Nat.cast_injective]
  by_cases h : 0 ∈ F
  · have := card_erase_add_one h; omega
  · rw [erase_eq_of_notMem h, hF] at hh
    omega

private abbrev Sparse (A : Set ℕ) := ∀ k : ℕ, ∀ᶠ n : ℕ in atTop, k * (cut A n).card ≤ n

private lemma sparse_of_limit (A : Set ℕ)
    (hh : Tendsto (fun n : ℕ => ((A ∩ Set.Icc 1 n).ncard : ℝ) / n) atTop (𝓝 0)) : Sparse A := by
  intro k
  have hk : (0 : ℝ) < k + 1 := by positivity
  filter_upwards [hh.eventually_lt_const (one_div_pos.mpr hk), eventually_ge_atTop 1] with n hn hn₁
  rw [← card_cut, div_lt_div_iff₀ (by exact_mod_cast (show 0 < n by omega)) hk, one_mul] at hn
  have h' : (cut A n).card * (k + 1) < n := by exact_mod_cast hn
  rw [Nat.mul_add, Nat.mul_one, Nat.mul_comm] at h'
  omega

private lemma good_cut (A : Set ℕ) (hA : A.Infinite) (hs : Sparse A) (T : ℕ) :
    ∃ n ≥ T, (cut A (2 * n)).card ≤ 2 * (cut A n).card := by
  obtain ⟨j, hj⟩ := many A hA 1
  let m := max (max T j) 1
  have hm : 0 < m := le_max_right (max T j) 1
  have hT : T ≤ m := (le_max_left T j).trans (le_max_left _ _)
  have hc := hj.trans (card_le_card (cut_mono A ((le_max_right T j).trans (le_max_left _ 1))))
  by_contra! h
  have hg (k : ℕ) : 2 ^ k ≤ (cut A (2 ^ k * m)).card := by
    induction k with
    | zero => simpa [m] using hc
    | succ k ih =>
      have hp : 0 < (2 : ℕ) ^ k := by positivity
      have hm' : m ≤ 2 ^ k * m := by simpa using Nat.mul_le_mul_right m hp
      have hh := h _ (hT.trans hm')
      rw [pow_succ, show 2 ^ k * 2 * m = 2 * (2 ^ k * m) by ring]
      omega
  obtain ⟨n, hn⟩ := eventually_atTop.mp (hs (m + 1))
  have hp : n ≤ 2 ^ n * m := (Nat.lt_two_pow_self.le).trans (by
    simpa using Nat.mul_le_mul_left (2 ^ n) hm)
  have hb := (Nat.mul_le_mul_left (m + 1) (hg n)).trans (hn _ hp)
  rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm m] at hb
  have hpos : 0 < 2 ^ n := by positivity
  omega

private abbrev Bands (B : Finset ℤ) (N H : ℕ) :=
  ∃ M ≤ N, (M : ℤ) ∈ B ∧ ∃ θ : ℝ, 0 < θ ∧ θ * H ≤ 1 ∧ 1 ≤ θ * M ∧
    ∀ a ∈ B, |θ * a - (round (θ * a) : ℝ)| ≤ 1 / 8

private lemma eventually_bands (A : Set ℕ) (hA : A.Infinite) (hs : Sparse A) (H : ℕ) :
    ∀ᶠ N : ℕ in atTop, (cut A N + cut A N).card ≤ 6 * (cut A N).card → Bands (cut A N) N H := by
  classical
  obtain ⟨C, -, hC⟩ := box_cover
  obtain ⟨T, hT⟩ := eventually_atTop.mp (hs (H * C))
  have hex : ∃ b ∈ A, T < b := by
    by_contra! hh
    exact hA ((Set.finite_Iic T).subset hh)
  obtain ⟨b, hb, hTb⟩ := hex
  filter_upwards [eventually_ge_atTop b] with N hN hdouble
  let F := posPart A N
  have hbF : b ∈ F := mem_part.mpr ⟨by omega, hN, hb⟩
  let M := F.max' ⟨b, hbF⟩
  have hMF : M ∈ F := max'_mem _ _
  have hbM : b ≤ M := le_max' F b hbF
  obtain ⟨hM, hMN, -⟩ := mem_part.mp hMF
  have hsame : cut A N = cut A M := by
    apply Subset.antisymm _ (cut_mono A hMN)
    apply image_subset_image
    intro z hz
    obtain ⟨hz₁, -, hz₃⟩ := mem_part.mp hz
    exact mem_part.mpr ⟨hz₁, le_max' F z hz, hz₃⟩
  have hMB : (M : ℤ) ∈ cut A N := mem_image_of_mem _ hMF
  obtain ⟨d, S, w, l, hS, hd, hl, hcap, hrep⟩ := hC (cut A N) ⟨_, hMB⟩ hdouble
  refine ⟨M, hMN, hMB, band_frequency w l hM hS hd hl ?_ hrep⟩
  calc H * ∏ i, S * l i ≤ H * (C * (cut A N).card) := Nat.mul_le_mul_left _ hcap
    _ = H * C * (cut A M).card := by rw [hsame, Nat.mul_assoc]
    _ ≤ M := hT M (by omega)

-- The interval (L, 2L] lies strictly between the zero band and the first positive band.
private lemma flat_cuts (A : Set ℕ) (hA : A.Infinite) (hs : Sparse A)
    (hupper : ∀ᶠ n : ℕ in atTop, (cut (A + A) n).card ≤ 3 * (cut A n).card) (T : ℕ) :
    ∃ L ≥ T, cut A (2 * L) = cut A L := by
  classical
  let H := 4 * (T + 1)
  obtain ⟨U, hU⟩ := eventually_atTop.mp (eventually_bands A hA hs H)
  obtain ⟨V, hV⟩ := eventually_atTop.mp hupper
  obtain ⟨n, hn, hgood⟩ := good_cut A hA hs (max U V)
  have hh := (card_le_card (cut_add A n)).trans (hV (2 * n) (by omega))
  obtain ⟨M, hMn, -, θ, hθ, hH, hM, hband⟩ := hU n (by omega) (by omega)
  let L := ⌊(1 / 3 : ℝ) / θ⌋₊
  have hL : T ≤ L := by
    apply Nat.le_floor
    rw [le_div_iff₀ hθ]
    dsimp [H] at hH; push_cast at hH
    nlinarith
  have hl : (L : ℝ) * θ ≤ 1 / 3 := (le_div_iff₀ hθ).mp (Nat.floor_le (by positivity))
  refine ⟨L, hL, Subset.antisymm ?_ (cut_mono A (by omega))⟩
  apply image_subset_image
  intro x hx
  obtain ⟨hx₁, hx₂, hxA⟩ := mem_part.mp hx
  refine mem_part.mpr ⟨hx₁, ?_, hxA⟩
  by_contra! hxL
  have hxlo : 1 / 3 < (x : ℝ) * θ := by
    apply (div_lt_iff₀ hθ).mp
    exact (Nat.floor_lt (by positivity)).mp hxL
  have hxr : (x : ℝ) ≤ 2 * L := by exact_mod_cast hx₂
  have hxhi : (x : ℝ) * θ ≤ 2 / 3 := by linarith [mul_le_mul_of_nonneg_right hxr hθ.le]
  have hxM : x ≤ M := by
    exact_mod_cast (le_of_mul_le_mul_right (show (x : ℝ) * θ ≤ M * θ by linarith) hθ)
  have hxB : (x : ℤ) ∈ cut A n := mem_image_of_mem _ (mem_part.mpr ⟨hx₁, hxM.trans hMn, hxA⟩)
  have hb := hband (x : ℤ) hxB
  rw [abs_le] at hb
  simp only [Int.cast_natCast] at hb
  rcases Int.le_total (round (θ * x)) 0 with he | he
  · have h' : ((round (θ * x) : ℤ) : ℝ) ≤ 0 := by exact_mod_cast he
    nlinarith
  · by_cases hzero : round (θ * x) = 0
    · rw [hzero] at hb; push_cast at hb; nlinarith
    · have h' : (1 : ℝ) ≤ (round (θ * x) : ℤ) := by exact_mod_cast (show 1 ≤ round (θ * x) by omega)
      nlinarith

/-- **Freiman's theorem on sumsets of sets of density zero.** For $N \in \mathbb{N}$ write
$[1, N] = \{1, \dots, N\}$, and for $A \subseteq \mathbb{N}$ write
$A + A = \{a + b \mid a, b \in A\}$. Let $A \subseteq \mathbb{N}$ be an infinite set with
$\lvert A \cap [1, N] \rvert / N \to 0$ as $N \to \infty$. Then for every real $\varepsilon > 0$
there are infinitely many $N$ with
$\lvert (A + A) \cap [1, N] \rvert > (3 - \varepsilon) \lvert A \cap [1, N] \rvert$; that is,
$\limsup_{N \to \infty} \lvert (A + A) \cap [1, N] \rvert / \lvert A \cap [1, N] \rvert \ge 3$.

Source: T. F. Bloom, Erdős Problems, Problem #245, https://www.erdosproblems.com/245 (status
PROVED); resolution: G. A. Freiman, Foundations of a structural theory of set addition, Transl.
Math. Monogr. 37, Amer. Math. Soc. (1973), erdosproblems.com/245: proved by Freiman [Fr73],
https://doi.org/10.1090/mmono/037.
-/
public theorem sumsetRatioLimsupAtLeastThree_holds : sumsetRatioLimsupAtLeastThree := by
  classical
  intro A hA hd ε hε
  by_contra hbad
  have hs := sparse_of_limit A hd
  have hub : ∀ᶠ n : ℕ in atTop,
      ((cut (A + A) n).card : ℝ) ≤ (3 - ε) * (cut A n).card := by
    simpa only [Filter.Frequently, not_not, not_lt, card_cut] using hbad
  have hup3 : ∀ᶠ n : ℕ in atTop, (cut (A + A) n).card ≤ 3 * (cut A n).card := by
    filter_upwards [hub] with n hn
    exact_mod_cast hn.trans (mul_le_mul_of_nonneg_right
      (by linarith : 3 - ε ≤ 3) (Nat.cast_nonneg _))
  obtain ⟨r, hr⟩ := exists_nat_gt (6 / ε)
  have hr' := (div_lt_iff₀ hε).mp hr
  obtain ⟨j, hj⟩ := many A hA r
  obtain ⟨U, hU⟩ := eventually_atTop.mp (eventually_bands A hA hs (8 * (j + 1)))
  obtain ⟨V, hV⟩ := eventually_atTop.mp hub
  obtain ⟨L, hL, hflat⟩ := flat_cuts A hA hs hup3 (max j (max U V))
  let B := cut A L
  let F := cut A j
  have hFB : F ⊆ B := cut_mono A (by omega)
  have hsmall : ((B + B).card : ℝ) ≤ (3 - ε) * B.card := by
    have hh := hV (2 * L) (by omega)
    rw [hflat] at hh
    exact (by exact_mod_cast card_le_card (cut_add A L) : ((B + B).card : ℝ) ≤ _).trans hh
  have h3 : (B + B).card ≤ 3 * B.card := by
    exact_mod_cast hsmall.trans (mul_le_mul_of_nonneg_right
      (by linarith : 3 - ε ≤ 3) (Nat.cast_nonneg _))
  obtain ⟨M, -, hMB, θ, hθ, hH, hM, hband⟩ :=
    hU L (by omega) (by change (B + B).card ≤ 6 * B.card; omega)
  let f (a : ℤ) := round (θ * a)
  have hadd : ∀ a ∈ B, ∀ b ∈ B, f (a + b) = f a + f b := by
    intro a ha b hb
    have h₁ := abs_le.mp (hband a ha); have h₂ := abs_le.mp (hband b hb)
    apply round_eq_iff.mpr
    simp only [Int.cast_add, mul_add, f]
    constructor <;> linarith
  have hzero : ∀ a ∈ F, f a = 0 := by
    intro a ha
    obtain ⟨x, hx, rfl⟩ := mem_image.mp ha
    obtain ⟨-, hxj, -⟩ := mem_part.mp hx
    have hx : θ * (x : ℝ) ≤ θ * j := by gcongr
    apply round_eq_zero_iff.mpr
    simp only [Int.cast_natCast]
    push_cast at hH
    constructor <;> nlinarith [mul_nonneg hθ.le (Nat.cast_nonneg (α := ℝ) x)]
  have hrpos : 0 < r := by exact_mod_cast (div_pos (by norm_num : (0 : ℝ)<6) hε).trans hr
  obtain ⟨a, ha⟩ := card_pos.mp (hrpos.trans_le hj)
  have h₀ : 0 ∈ B.image f := (hzero a ha) ▸ mem_image_of_mem f (hFB ha)
  have hne : f (M : ℤ) ≠ 0 := by
    intro h
    have hb := hband (M : ℤ) hMB
    change round _ = 0 at h
    rw [h, Int.cast_zero, sub_zero, Int.cast_natCast] at hb
    linarith [le_abs_self (θ * M)]
  have ht : 2 ≤ (B.image f).card := by
    have hsub : {f (M : ℤ), 0} ⊆ B.image f :=
      insert_subset (mem_image_of_mem _ hMB) (singleton_subset_iff.mpr h₀)
    simpa [hne] using card_le_card hsub
  have hcount := row_count f B hadd ht
  have hpack := (Nat.mul_le_mul_left (B.image f).card hj).trans (row_product hFB hzero hadd)
  have hp : (0 : ℝ) < (B.image f).card := by exact_mod_cast (show 0 < (B.image f).card by omega)
  have h₁ : (3 : ℝ) * B.card ≤ (B + B).card + 2 * (B.image f).card := by exact_mod_cast hcount
  have h₂ : ((B.image f).card : ℝ) * r ≤ 3 * B.card := by exact_mod_cast hpack.trans h3
  have h₃ : ε * B.card ≤ 2 * (B.image f).card := by linarith
  nlinarith [mul_le_mul_of_nonneg_left h₂ hε.le, mul_lt_mul_of_pos_right hr' hp]

end MathlibExt.Combinatorics.SumsetGrowthZeroDensityErdosProblem245Wanted
