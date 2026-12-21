/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Rat.Encodable
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Data.Int.Interval
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Avoiding zero with an irrational multiple of a lacunary sequence

## References

* Y. Peres and W. Schlag, [*Two Erdős problems on lacunary sequences: chromatic number and
  Diophantine approximation*](https://arxiv.org/abs/0706.0223v1), Bull. Lond. Math. Soc. 42
  (2010), 295–300, §1, Theorem 1.1 and the discussion of Problem B (preprint p. 2).
* UnsolvedMath Contributors, record UM-30006883 (`EP-464`), ulamai/UnsolvedMath v1.8.0, CC BY 4.0.
-/

namespace MathlibExt.NumberTheory.LacunaryIrrationalNotDenseErdosProblem464Wanted

open Finset

@[expose] public section

/-- Erdős Problem 464: for every lacunary sequence `n₁ < n₂ < ⋯` of positive integers
(`n_(k+1) ≥ (1 + ε) n_k`) there is an irrational `θ` such that the distances `‖θ n_k‖` to the
nearest integer are not dense in `[0, 1/2]`. -/
def lacunaryIrrationalNotDense : Prop :=
  ∀ n : ℕ → ℕ, (∀ k, 0 < n k) → (∃ ε : ℝ, 0 < ε ∧ ∀ k, (1 + ε) * n k ≤ n (k + 1)) →
    ∃ θ : ℝ, Irrational θ ∧
      ¬ Set.Icc (0 : ℝ) (1 / 2) ⊆ closure (Set.range fun k => |θ * n k - round (θ * n k)|)

private def band (a : ℕ → ℕ) (R T : ℕ) :=
  (range (T + 1)).filter fun i ↦ a i ≤ T ∧ T ≤ R * a i

private lemma margin (M : ℕ) :
    4 * (6 * ((100 * (M + 1) + 100 * (M + 1) + 1) * M) + 2) ≤
      (100 * (M + 1)) * (100 * (M + 1)) := by
  nlinarith only [Nat.zero_le M, Nat.zero_le (M * M)]

-- Each block of M steps at least doubles the value. Two indices in a window of
-- ratio 2^J must therefore be less than (J + 1) * M steps apart.
private lemma band_bound (a : ℕ → ℕ) (ha : ∀ k, 0 < a k) {ε : ℝ} (hε : 0 < ε)
    (hg : ∀ k, (1 + ε) * a k ≤ a (k + 1)) {M : ℕ} (he : 2 < (1 + ε) ^ M) :
    StrictMono a ∧ ∀ J T, (band a (2 ^ J) T).card ≤ (J + 1) * M := by
  have hm : StrictMono a := strictMono_nat_of_lt_succ fun i ↦ by
    have hpos : (0 : ℝ) < a i := by exact_mod_cast ha i
    exact_mod_cast (lt_of_lt_of_le (by nlinarith [mul_pos hε hpos] :
      (a i : ℝ) < (1 + ε) * a i) (hg i))
  have stride (i j : ℕ) : (1 + ε) ^ j * a i ≤ a (i + j) := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [pow_succ', mul_assoc]
      exact (mul_le_mul_of_nonneg_left ih (by linarith)).trans (hg _)
  have doub (i j : ℕ) : 2 ^ j * a i ≤ a (i + j * M) := by
    induction j with
    | zero => simp
    | succ j ih =>
      have hh : (2:ℕ) * a (i + j * M) ≤ a (i + j * M + M) := by
        exact_mod_cast (mul_le_mul_of_nonneg_right he.le
          (Nat.cast_nonneg (a (i + j * M)) : (0 : ℝ) ≤ _)).trans
          (stride _ M)
      rw [pow_succ',mul_assoc,show i + (j + 1) * M = i + j * M + M by ring]
      exact (Nat.mul_le_mul_left _ ih).trans hh
  refine ⟨hm, ?_⟩
  · intro J T
    by_cases hn : (band a (2 ^ J) T).Nonempty
    · let i := (band a (2 ^ J) T).min' hn
      have hi := (mem_filter.mp (min'_mem _ hn)).2
      have sub : band a (2 ^ J) T ⊆ Ico i (i + (J + 1) * M) := by
        intro j hj
        refine mem_Ico.mpr ⟨min'_le _ _ hj, ?_⟩
        by_contra! hle
        have := (doub i (J + 1)).trans (hm.monotone hle)
        have hb := (mem_filter.mp hj).2.1
        have hd : 0 < 2 ^ J * a i := Nat.mul_pos (by positivity) (ha i)
        change _ ∧ T ≤ 2 ^ J * a i at hi
        rw [pow_succ',mul_assoc] at this; omega
      simpa using card_le_card sub
    · simp [Finset.not_nonempty_iff_eq_empty.mp hn]

private lemma choose_hole (a w : ℝ) (hw : 0 < w) (s : Finset ℝ) (B : ℕ) (hs : s.card < B) :
    ∃ r < B, ∀ v ∈ s, v ∉ Set.Icc (a + (4 * (r : ℝ) - 1) * w) (a + (4 * r + 2) * w) := by
  classical
  let bad (v : ℝ) := (range B).filter fun (r : ℕ) ↦
    v ∈ Set.Icc (a + (4 * (r : ℝ) - 1) * w) (a + (4 * r + 2) * w)
  have hcard (v : ℝ) : (bad v).card ≤ 1 := by
    rw [card_le_one]; intro i hi j hj
    obtain ⟨_, h₁, h₂⟩ := mem_filter.mp hi
    obtain ⟨_, h₃, h₄⟩ := mem_filter.mp hj
    change a + (4 * (i : ℝ) - 1) * w ≤ v at h₁
    change v ≤ a + (4 * (i : ℝ) + 2) * w at h₂
    change a + (4 * (j : ℝ) - 1) * w ≤ v at h₃
    change v ≤ a + (4 * (j : ℝ) + 2) * w at h₄
    rcases lt_trichotomy i j with hij|rfl|hji
    · have h : (i : ℝ) + 1 ≤ j := by exact_mod_cast hij
      nlinarith [mul_le_mul_of_nonneg_right h hw.le]
    · rfl
    · have h : (j : ℝ) + 1 ≤ i := by exact_mod_cast hji
      nlinarith [mul_le_mul_of_nonneg_right h hw.le]
  have hlt : (s.biUnion bad).card < (range B).card := by
    rw [card_range]; apply lt_of_le_of_lt _ hs
    exact card_biUnion_le.trans (by simpa using sum_le_sum (s := s) (fun v _ ↦ hcard v))
  obtain ⟨r,hr,hn⟩ := exists_mem_notMem_of_card_lt_card hlt
  exact ⟨r,mem_range.mp hr,fun v hv h ↦ hn (mem_biUnion.mpr ⟨v,hv,mem_filter.mpr ⟨hr,h⟩⟩)⟩

private lemma scale_step {ι : Type*} (a : ι → ℕ) (ha : ∀ k, 0 < a k) {R C T : ℕ}
    (hR : 4 * (6 * C + 2) ≤ R) (hT : 0 < T) (s : Finset ι) (hc : s.card ≤ C)
    (hband : ∀ i ∈ s, a i ≤ T ∧ T ≤ R * a i) (u q : ℝ) :
    ∃ b : ℝ, u ≤ b ∧ b + 1 / ((R : ℝ) * T) ≤ u + 1 / T ∧
      q ∉ Set.Icc b (b + 1 / ((R : ℝ) * T)) ∧ ∀ x ∈ Set.Icc b (b + 1 / ((R : ℝ) * T)),
        ∀ i ∈ s, 1 / (R : ℝ) ^ 2 ≤ |x * a i - round (x * a i)| := by
  classical
  have hr : 0 < (R : ℝ) := by exact_mod_cast (by omega : 0 < R)
  have ht : 0 < (T : ℝ) := by exact_mod_cast hT
  let w : ℝ := 1 / ((R : ℝ) * T)
  have hw : 0 < w := by dsimp [w]; positivity
  let zs (i : ι) := Icc (⌊u * a i⌋ - 2) (⌊u * a i⌋ + 3)
  let pts (i : ι) := (zs i).image (fun z : ℤ ↦ (z : ℝ) / a i)
  let obs := insert q (s.biUnion pts)
  have hs (i) : (pts i).card ≤ 6 := by
    exact card_image_le.trans (by simp [zs,Int.card_Icc]; omega)
  have hc' : obs.card < 6 * C + 2 := by
    have h₁ := card_insert_le q (s.biUnion pts)
    have h₂ : (s.biUnion pts).card ≤ s.card * 6 :=
      card_biUnion_le.trans (by simpa using sum_le_sum (s := s) fun i _ ↦ hs i)
    dsimp [obs]; omega
  obtain ⟨r,hr',avoid⟩ := choose_hole u w hw obs _ hc'
  let b := u + 4 * (r : ℝ) * w
  have hb : u ≤ b := by dsimp [b]; exact le_add_of_nonneg_right (by positivity)
  have hb' : b + w ≤ u + 1 / T := by
    have h : 4 * (r : ℝ) + 1 ≤ R := by exact_mod_cast (by omega : 4 * r + 1 ≤ R)
    dsimp [b,w]; field_simp; nlinarith
  refine ⟨b,hb,hb',fun hx ↦ avoid q (mem_insert_self ..) ⟨?_,?_⟩,?_⟩
  · change b ≤ q ∧ q ≤ b + w at hx; dsimp [b] at hx; linarith
  · change b ≤ q ∧ q ≤ b + w at hx; dsimp [b] at hx; linarith
  intro x hx i hi
  have hn := hband i hi
  have hn₀ : 0 < (a i : ℝ) := by exact_mod_cast ha i
  let z := round (x * a i)
  by_contra! hh
  have hr₁ : 1 ≤ (R : ℝ) := by exact_mod_cast (show 1 ≤ R by omega)
  have hsmall : 1 / (R : ℝ) ^ 2 ≤ 1 := (div_le_one (by positivity)).mpr (one_le_pow₀ hr₁)
  have hclose := abs_lt.mp hh
  change -(1 / (R : ℝ) ^ 2) < x * a i - (z : ℝ) ∧ x * a i - (z : ℝ) < 1 / (R : ℝ) ^ 2 at hclose
  have hxu : x ≤ u + 1 / T := hx.2.trans hb'
  have hxl := hb.trans hx.1
  have hdist : x * (a i) ≤ u * (a i) + 1 := by
    have h := mul_le_mul_of_nonneg_right hxu hn₀.le
    have haT : (a i : ℝ) / T ≤ 1 := (div_le_one ht).mpr (by exact_mod_cast hn.1)
    rw [add_mul, one_div_mul_eq_div] at h
    linarith
  have hf := Int.floor_le (u * (a i : ℝ))
  have hf' := Int.lt_floor_add_one (u * (a i : ℝ))
  have hz : z ∈ zs i := by
    apply mem_Icc.mpr
    constructor <;> apply (Int.cast_le (R := ℝ)).mp <;> push_cast <;>
      linarith [mul_le_mul_of_nonneg_right hxl hn₀.le]
  have hz' : (z : ℝ) / a i ∈ obs := mem_insert_of_mem (mem_biUnion.mpr ⟨i,hi,mem_image_of_mem _ hz⟩)
  have hd : 1 / (R : ℝ) ^ 2 ≤ w * a i := by
    have h : (T : ℝ) ≤ R * (a i) := by exact_mod_cast hn.2
    dsimp [w]; field_simp; nlinarith [mul_le_mul_of_nonneg_right h hr.le]
  apply avoid _ hz'
  change b ≤ x ∧ x ≤ b + w at hx
  dsimp [b] at hx
  apply Set.mem_Icc.mpr
  constructor
  · apply (le_div_iff₀ hn₀).mpr
    nlinarith [mul_le_mul_of_nonneg_right hx.1 hn₀.le]
  · apply (div_le_iff₀ hn₀).mpr
    nlinarith [mul_le_mul_of_nonneg_right hx.2 hn₀.le]

/-- For a finite family of sequences of positive integers with a common lower bound
`1 + ε > 1` on successive ratios, there is one irrational multiplier and one positive
lower bound on the distances of all the resulting products to the nearest integer. -/
public theorem _root_.MathlibExt.NumberTheory.exists_irrational_mul_separated_of_lacunary
    {ι : Type*} [Finite ι] (a : ι → ℕ → ℕ) (ha : ∀ i k, 0 < a i k)
    {ε : ℝ} (hε : 0 < ε) (hg : ∀ i k, (1 + ε) * a i k ≤ a i (k + 1)) :
    ∃ θ δ : ℝ, Irrational θ ∧ 0 < δ ∧ ∀ i k, δ ≤ |θ * a i k - round (θ * a i k)| := by
  classical
  let _ := Fintype.ofFinite ι
  obtain ⟨M, he⟩ := pow_unbounded_of_one_lt (2 : ℝ) (by linarith : 1 < 1 + ε)
  have hb (i : ι) := band_bound (a i) (ha i) hε (hg i) he
  let N := Fintype.card ι * M
  let L := 100 * (N + 1)
  let J := L + L
  let R := 2 ^ J
  let C := (J + 1) * N
  have hR : 4 * (6 * C + 2) ≤ R := by
    have h : L ≤ 2 ^ L := Nat.lt_two_pow_self.le
    change _ ≤ 2 ^ (L + L)
    rw [pow_add]
    exact (margin N).trans (Nat.mul_le_mul h h)
  -- Count tagged indices, so a value shared by several sequences never costs more
  -- than the sum of the bounds for the individual sequences.
  let terms (p : Σ _ : ι, ℕ) := a p.1 p.2
  let window (T : ℕ) := univ.sigma fun i ↦ band (a i) R T
  have hcard (T : ℕ) : (window T).card ≤ C := by
    simp only [window, card_sigma]
    calc
      _ ≤ ∑ _i : ι, (J + 1) * M := sum_le_sum fun i _ ↦ (hb i).2 J T
      _ = C := by simp [C, N, mul_left_comm]
  have hwindow (T : ℕ) : ∀ p ∈ window T, terms p ≤ T ∧ T ≤ R * terms p :=
    fun _ hp ↦ (mem_filter.mp (mem_sigma.mp hp).2).2
  have hR₁ : 1 < R := by omega
  obtain ⟨q,hq⟩ := exists_surjective_nat ℚ
  have step (j : ℕ) (v : ℝ) := scale_step terms (fun p ↦ ha p.1 p.2) hR
    (pow_pos (by omega : 0 < R) j) (window _) (hcard _) (hwindow _) v (q j)
  let v : ℕ → ℝ := Nat.rec (motive := fun _ ↦ ℝ) 0 (fun j u ↦ (step j u).choose)
  let w (j : ℕ) := 1 / ((R ^ j : ℕ) : ℝ)
  let upper (j : ℕ) := v j + w j
  have hstep (j : ℕ) : v j ≤ v (j + 1) ∧ upper (j + 1) ≤ upper j ∧
      (q j : ℝ) ∉ Set.Icc (v (j + 1)) (upper (j + 1)) ∧ ∀ x ∈ Set.Icc (v (j + 1)) (upper (j + 1)),
      ∀ p ∈ window (R ^ j), 1 / (R : ℝ) ^ 2 ≤ |x * terms p - round (x * terms p)| := by
    simpa only [upper,w,pow_succ' R,Nat.cast_mul,Nat.rec_add_one,v] using (step j (v j)).choose_spec
  have hlow := monotone_nat_of_le_succ (fun j ↦ (hstep j).1)
  have hupp := antitone_nat_of_succ_le (fun j ↦ (hstep j).2.1)
  have hbetween (i j : ℕ) : v i ≤ upper j := by
    have hh (n) : v n ≤ upper n := le_add_of_nonneg_right (by dsimp [w]; positivity)
    exact (hlow (Nat.le_max_left i j)).trans ((hh _).trans (hupp (Nat.le_max_right i j)))
  let θ := sSup (Set.range v)
  have hθ (j : ℕ) : θ ∈ Set.Icc (v j) (upper j) := by
    refine ⟨le_csSup ⟨upper 0, fun _ ⟨i,hi⟩ ↦ hi ▸ hbetween i 0⟩ ⟨j,rfl⟩, ?_⟩
    exact csSup_le (Set.range_nonempty _) (fun _ ⟨i,hi⟩ ↦ hi ▸ hbetween i j)
  have hirr : Irrational θ := by
    rintro ⟨t,ht⟩
    obtain ⟨j,rfl⟩ := hq t
    exact (hstep j).2.2.1 (ht.symm ▸ hθ (j + 1))
  refine ⟨θ, 1 / (R : ℝ) ^ 2, hirr, by positivity, ?_⟩
  intro i k
  obtain ⟨j, hlo, hhi⟩ := exists_nat_pow_near (ha i k : 1 ≤ a i k) hR₁
  have hp : (⟨i, k⟩ : Σ _ : ι, ℕ) ∈ window (R ^ (j + 1)) := by
    refine mem_sigma.mpr ⟨mem_univ _, mem_filter.mpr ⟨mem_range.mpr ?_, hhi.le, ?_⟩⟩
    · exact Nat.lt_succ_of_le (((hb i).1.id_le k).trans hhi.le)
    · rw [pow_succ']; exact Nat.mul_le_mul_left _ hlo
  exact (hstep (j + 1)).2.2.2 θ (hθ (j + 1 + 1)) ⟨i, k⟩ hp

/--
Resolved true: de Mathan and Pollington independently proved that for every such sequence there is
an irrational `θ` with `inf_k ‖θ n_k‖ ≫ ε⁴ / log(1/ε)`, so the values `‖θ n_k‖` stay away from `0`
and are not dense in `[0, 1/2]`; Peres and Schlag improved the bound to `≫ ε / log(1/ε)`
(erdosproblems.com/464).

Source: T. F. Bloom, Erdős Problems, Problem #464,
https://www.erdosproblems.com/464 (status PROVED (LEAN)); resolution: A. D. Pollington, On the
density of sequence {n_k ξ}, Illinois J. Math. (1979), 511-515; B. de Mathan, Numbers contravening a
condition in density modulo 1, Acta Math. Acad. Sci. Hungar. (1980), 237-241, some irrational θ has
inf_k ‖θ n_k‖ ≫ ε⁴ / log(1/ε) (erdosproblems.com/464).
-/
public theorem lacunaryIrrationalNotDense_holds : lacunaryIrrationalNotDense := by
  rintro a ha ⟨ε, hε, hg⟩
  obtain ⟨θ, δ, hirr, hδ, hl⟩ := exists_irrational_mul_separated_of_lacunary
    (fun _ : Unit ↦ a) (fun _ ↦ ha) hε (fun _ ↦ hg)
  refine ⟨θ, hirr, fun hx ↦ ?_⟩
  have hcl := closure_minimal (Set.range_subset_iff.mpr (hl ())) (isClosed_Ici (a := δ))
  exact hδ.not_ge (hcl (hx (by norm_num : (0 : ℝ) ∈ Set.Icc 0 (1 / 2))))

end
end MathlibExt.NumberTheory.LacunaryIrrationalNotDenseErdosProblem464Wanted
