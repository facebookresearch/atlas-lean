/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.NonAveragingSetSizeQuarterExponent.Frames
public import MathlibExt.Combinatorics.NonAveragingSetSizeQuarterExponent.WordCover
import Mathlib.Topology.Instances.AddCircle.Real

/-!
# The finite quotient of a normalized configuration

Generate the residue group with all ambient points, not just the points left after seed
selection. Thus every residual has a residue in the group, and every nontrivial character is
nontrivial at an ambient point. The standard frame supplies all integral corrections.
-/

noncomputable section

namespace NonAveraging

open Finset

variable {d r q k : ℕ} {A B : Finset ℕ} {x : ℕ → Fin d → ℝ} {D R T : ℝ}
  {t : Fin (d + 1) → ℕ}

/-- Append a zero coordinate to a translation in affine space. -/
@[expose] public def shift : (Fin d → ℝ) →+ (Fin (d + 1) → ℝ) where
  toFun v := Fin.snoc v 0
  map_zero' := by funext i; cases i using Fin.lastCases <;> simp
  map_add' v w := by funext i; cases i using Fin.lastCases <;> simp

/-- The translation by every integral combination `v` of points indexed by `A` satisfying
`|v i| ≤ R` in each coordinate is a signed homogeneous word of length at most `T` on `B`. -/
@[expose] public def Corrects (A B : Finset ℕ) (x : ℕ → Fin d → ℝ) (R T : ℝ) : Prop :=
  ∀ v ∈ AddSubgroup.closure (x '' (A : Set ℕ)), (∀ i, |v i| ≤ R) →
    ∃ n : ℕ, (n : ℝ) ≤ T ∧ Word (hom ∘ x) B n (shift v)

private def residue : (Fin d → ℝ) →+ (Fin d → UnitAddCircle) where
  toFun v i := v i
  map_zero' := by funext i; exact AddCircle.coe_zero _
  map_add' v w := by funext i; exact AddCircle.coe_add _ _ _

private def groupOf (A : Finset ℕ) (x : ℕ → Fin d → ℝ) :=
  AddSubgroup.closure ((residue ∘ x) '' (A : Set ℕ))

private lemma group_size (hc : Chart A B x r 2) :
    ∃ _ : Fintype (groupOf A x), Fintype.card (groupOf A x) ≤ r ^ d := by
  classical
  let : NeZero r := ⟨hc.positive.ne'⟩
  let π : (Fin d → ZMod r) →+ (Fin d → UnitAddCircle) :=
    { toFun := fun z i ↦ ZMod.toAddCircle (z i)
      map_zero' := by funext i; simp
      map_add' := by intro u v; funext i; simp }
  have hs : groupOf A x ≤ π.range := by
    apply (AddSubgroup.closure_le _).mpr
    rintro _ ⟨a, ha, rfl⟩
    choose z hz using hc.grid a ha
    refine AddMonoidHom.mem_range.mpr ⟨fun i ↦ (z i : ZMod r), ?_⟩
    funext i
    change ZMod.toAddCircle (z i : ZMod r) = (↑(x a i) : UnitAddCircle)
    rw [ZMod.toAddCircle_intCast, ← hz, mul_div_cancel_left₀ _
      (by exact_mod_cast hc.positive.ne' : (r : ℝ) ≠ 0)]
  choose b hb using fun v : groupOf A x ↦ AddMonoidHom.mem_range.mp (hs v.property)
  have hi : Function.Injective b := by
    intro u v he
    exact Subtype.ext ((hb u).symm.trans ((congrArg π he).trans (hb v)))
  let : Finite (groupOf A x) := Finite.of_injective b hi
  let inst := Fintype.ofFinite (groupOf A x)
  refine ⟨inst, (Fintype.card_le_of_injective b hi).trans_eq ?_⟩
  rw [Fintype.card_fun, Fintype.card_fin, ZMod.card]

private lemma generates (g : ℕ → groupOf A x)
    (hg : ∀ a ∈ A, (groupOf A x).subtype (g a) = residue (x a))
    (χ : AddChar (groupOf A x) ℂ) (hχ : χ ≠ 0) : ∃ a ∈ A, χ (g a) ≠ 1 := by
  by_contra! hn
  apply hχ
  apply AddChar.ext
  rintro ⟨y, hy⟩
  rw [AddChar.zero_apply]
  change y ∈ AddSubgroup.closure ((residue ∘ x) '' (A : Set ℕ)) at hy
  induction hy using AddSubgroup.closure_induction with
  | mem y hy =>
    obtain ⟨a, ha, rfl⟩ := hy
    exact (congrArg χ (Subtype.ext (hg a ha).symm :
      (⟨_, _⟩ : groupOf A x) = g a)).trans (hn a ha)
  | zero => exact χ.map_zero_eq_one
  | add u v hu hv ih ik =>
    change χ ((⟨u, hu⟩ : groupOf A x) + ⟨v, hv⟩) = 1
    rw [AddChar.map_add_eq_mul, ih, ik, one_mul]
  | neg u hu ih =>
    change χ (-(⟨u, hu⟩ : groupOf A x)) = 1
    rw [AddChar.map_neg_eq_inv, ih, inv_one]

private lemma relation (g : ℕ → groupOf A x)
    (hg : ∀ a ∈ A, (groupOf A x).subtype (g a) = residue (x a))
    (f : Fin (d + 2) → ℕ) (hf : ∀ i, f i ∈ A) (c : Fin (d + 2) → ℤ)
    (he : ∑ i, c i • x (f i) = 0) : ∑ i, c i • g (f i) = 0 := by
  apply Subtype.ext
  change (groupOf A x).subtype (∑ i, c i • g (f i)) = 0
  rw [map_sum]
  simp_rw [map_zsmul, fun i ↦ hg (f i) (hf i), ← map_zsmul, ← map_sum, he, map_zero]

private lemma standard_det (ht : Standard x t) : (frame x t).det ≠ 0 := by
  let M : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ := 1
  have he : frame x t = M.updateRow (Fin.last d) (∑ k, (1 : ℝ) • M k) := by
    ext i j
    cases i using Fin.lastCases with
    | last =>
      simp only [frame, Matrix.of_apply, hom, Fin.snoc_last, Matrix.updateRow_apply,
        ite_true, one_smul]
      refine Eq.trans ?_ (Finset.sum_apply j univ (fun k l ↦ M k l)).symm
      simp [M, Matrix.one_apply]
    | cast i =>
      rw [Matrix.updateRow_apply, ite_eq_right i.castSucc_ne_last]
      simp [frame, hom, ht j i, M, Matrix.one_apply]
  rw [he, Matrix.det_updateRow_sum M _ (fun _ ↦ 1), one_smul]
  simp [M]

private lemma standard_residue (ht : Standard x t) (i : Fin (d + 1)) :
    residue (x (t i)) = 0 := by
  funext j
  change (↑(x (t i) j) : UnitAddCircle) = 0
  rw [ht]
  split
  · exact AddCircle.coe_period _
  · exact AddCircle.coe_zero _

private lemma letter_pair (ht : Standard x t) (ht' : ∀ i, t i ∈ B) {b : ℕ} (hb : b ∈ B) :
    Word (hom ∘ x) B 2 (shift (x b)) := by
  have he : shift (x b) = hom (x b) + -hom (x (t (Fin.last d))) := by
    funext i
    cases i using Fin.lastCases with
    | last => simp [shift, hom]
    | cast j => simp [shift, hom, ht (Fin.last d) j]
  rw [he]
  exact (Word.letter (f := hom ∘ x) hb).add (Word.letter (ht' (Fin.last d))).neg

private lemma representative {g : ℕ → groupOf A x}
    (hg : ∀ b ∈ B, (groupOf A x).subtype (g b) = residue (x b))
    (ht : Standard x t) (ht' : ∀ i, t i ∈ B) (hbox : ∀ b ∈ B, ∀ i, |x b i| ≤ 2)
    {n : ℕ} {y : groupOf A x} (hw : Word g B n y) :
    ∃ v, residue v = (groupOf A x).subtype y ∧ (∀ i, |v i| ≤ 2 * (n : ℝ)) ∧
      Word (hom ∘ x) B (2 * n) (shift v) := by
  induction hw with
  | zero => exact ⟨0, by simp, by simp, by rw [mul_zero, map_zero]; exact .zero⟩
  | @letter b hb =>
    exact ⟨x b, (hg b hb).symm, by simpa using hbox b hb, by simpa using letter_pair ht ht' hb⟩
  | neg _ ih =>
    obtain ⟨v, hv, hb, hw⟩ := ih
    exact ⟨-v, by rw [map_neg, hv, map_neg], by simpa using hb, by rw [map_neg]; exact hw.neg⟩
  | add _ _ ih ik =>
    obtain ⟨v, hv, hb, hw⟩ := ih
    obtain ⟨w, he, hc, hu⟩ := ik
    refine ⟨v + w, by rw [map_add, hv, he, map_add], ?_, by rw [mul_add, map_add]; exact hw.add hu⟩
    intro i
    rw [Pi.add_apply, Nat.cast_add, mul_add]
    exact (abs_add_le _ _).trans (add_le_add (hb i) (hc i))

private lemma integral_word (ht : Standard x t) (ht' : ∀ i, t i ∈ B) (v : Fin d → ℝ)
    (hv : residue v = 0) (hb : ∀ i, |v i| ≤ R) :
    ∃ n : ℕ, (n : ℝ) ≤ d * (R * 2) ∧ Word (hom ∘ x) B n (shift v) := by
  have hh (i : Fin d) : ∃ z : ℤ, (z : ℝ) = v i := by
    obtain ⟨z, hz⟩ := (AddCircle.coe_eq_zero_iff (1 : ℝ) (x := v i)).mp (congrFun hv i)
    exact ⟨z, by simpa [zsmul_eq_mul] using hz⟩
  choose z hz using hh
  have he : (∑ i, z i • x (t i.castSucc)) = v := by
    funext j
    rw [Finset.sum_apply]
    simp [Pi.smul_apply, fun i : Fin d ↦ ht i.castSucc j, zsmul_eq_mul, hz]
  refine ⟨∑ i, (z i).natAbs * 2, ?_, ?_⟩
  · rw [Nat.cast_sum]
    refine (sum_le_sum (g := fun _ : Fin d ↦ R * 2) fun i _ ↦ ?_).trans_eq (by simp)
    rw [Nat.cast_mul, Nat.cast_ofNat, ← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs, hz]
    exact mul_le_mul_of_nonneg_right (hb i) (by norm_num)
  · rw [← he, map_sum]
    apply Word.sum
    intro i _
    rw [map_zsmul]
    exact (letter_pair ht ht' (ht' _)).zsmul _

private lemma correction (hB : B ⊆ A) (hc : Chart A B x r 2) {N : ℕ}
    (g : ℕ → groupOf A x) (hg : ∀ a ∈ A, (groupOf A x).subtype (g a) = residue (x a))
    (hw : ∀ y, ∃ n ≤ N, Word g B n y)
    (hlen : 2 * (N : ℝ) + d * ((R + 2 * N) * 2) ≤ T) : Corrects A B x R T := by
  intro v hv hb
  have hmem : AddSubgroup.closure (x '' (A : Set ℕ)) ≤ (groupOf A x).comap residue := by
    apply (AddSubgroup.closure_le _).mpr
    rintro _ ⟨a, ha, rfl⟩
    exact AddSubgroup.subset_closure (Set.mem_image_of_mem (residue ∘ x) ha)
  obtain ⟨t, ht, hs⟩ := hc.standard
  obtain ⟨n, hn, hw⟩ := hw ⟨residue v, hmem hv⟩
  obtain ⟨w, he, hb', hw'⟩ := representative (fun b hb ↦ hg b (hB hb)) hs ht
    (fun b hb ↦ hc.box b (hB hb)) hw
  change residue w = residue v at he
  have hn' : (n : ℝ) ≤ N := by exact_mod_cast hn
  have hh (i) : |(v - w) i| ≤ R + 2 * N := by
    rw [Pi.sub_apply]
    exact (abs_sub _ _).trans (add_le_add (hb i) ((hb' i).trans (by linarith)))
  obtain ⟨m, hm, hm'⟩ := integral_word hs ht (v - w) (by rw [map_sub, he, sub_self]) hh
  refine ⟨2 * n + m, by push_cast; linarith, ?_⟩
  simpa only [← map_add, add_sub_cancel] using hw'.add hm'

/-- Suppose the regular configuration `x` has scale `r` and bound `D`, lies in the
positive-denominator `r` grid in the box of radius two, and has a standard frame in `B ⊆ A`.
If `r^d < 2^k`, `q` is positive, and `2k²q + 2d(R + 2k²q) ≤ T`, then either `B` corrects all
vectors in the box of radius `R` from the ambient additive subgroup by words of length at most
`T`, `B` is regular at half the bound after rescaling, or `B` has regular coordinates in
dimension `d + 1` at the original scale with bound `(d + 2) D k / q`. -/
public theorem lattice_step (h : Regular A x r D) (hB : B ⊆ A) (hc : Chart A B x r 2)
    (hk : r ^ d < 2 ^ k) (hq : 0 < q)
    (hlen : 2 * (↑(k * (k * q)) : ℝ) + d * ((R + 2 * (↑(k * (k * q)) : ℝ)) * 2) ≤ T) :
    Corrects A B x R T ∨ (∃ s, Regular B x s (D / 2)) ∨
      ∃ y : ℕ → Fin (d + 1) → ℝ, Regular B y r (((d : ℝ) + 2) * D * (k / (q : ℝ))) := by
  classical
  obtain ⟨inst, hcard⟩ := group_size hc
  let g (a : ℕ) : groupOf A x := if ha : a ∈ A then
    ⟨residue (x a), AddSubgroup.subset_closure (Set.mem_image_of_mem (residue ∘ x) ha)⟩ else 0
  have hg (a) (ha : a ∈ A) : (groupOf A x).subtype (g a) = residue (x a) := by simp [g, ha]
  rcases word_cover g B (hcard.trans_lt hk) hq with hw | ⟨χ, u, hn, hu, hz, hb⟩
  · exact .inl (correction hB hc g hg hw hlen)
  obtain ⟨f, hf, hs⟩ := hc.standard
  have hzero (i) : u (g (f i)) = 0 := by
    apply hz
    have he : g (f i) = 0 := Subtype.ext ((hg _ (hB (hf i))).trans (standard_residue hs i))
    rw [he, AddChar.map_zero_eq_one]
  rcases character_step (u := u ∘ g) h hB χ g (fun a _ ↦ hu _) (relation g hg)
      (generates g hg χ hn) ⟨f, hf, standard_det hs, hzero⟩ hb with hl | ⟨s, -, hr⟩
  · exact .inr (.inr ⟨_, hl⟩)
  · exact .inr (.inl ⟨_, hr⟩)

end NonAveraging
