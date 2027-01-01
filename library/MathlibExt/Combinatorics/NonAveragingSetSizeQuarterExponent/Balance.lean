/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.NonAveragingSetSizeQuarterExponent.LatticeStep

/-!
# Almost supporting normals from a minimum residual

With one seed fixed, minimize the squared norm over subsets of the remaining points other
than the center. A small residual could be corrected by exchanging the seed, contradicting
non-averaging. Single-point changes at the minimum then control the total positive projection.
-/

namespace NonAveraging

open Finset

variable {d : ℕ} {A B I S : Finset ℕ} {x : ℕ → Fin d → ℝ} {a : ℕ} {R T : ℝ}

/-- Each point indexed by `B` has a normal in `[-1,1]^d` with a coordinate of absolute
value one, and the sum of positive projections of differences from it is at most `M`. -/
@[expose] public def Supported (B : Finset ℕ) (x : ℕ → Fin d → ℝ) (M : ℝ) : Prop :=
  ∀ a ∈ B, ∃ u : Fin d → ℝ, (∀ i, |u i| ≤ 1) ∧ (∃ j, |u j| = 1) ∧
    ∑ b ∈ B, max 0 (u ⬝ᵥ (x b - x a)) ≤ M

private lemma exchange {U : Finset ℕ} {v : Fin d → ℝ}
    (he : ∑ b ∈ U, hom (x b) = ∑ b ∈ I, hom (x b) + shift v) (a : ℕ) :
    ∑ b ∈ U, (x b - x a) = ∑ b ∈ I, (x b - x a) + v := by
  have hn : U.card = I.card := by
    simpa [Finset.sum_apply, hom, shift] using congrFun he (Fin.last d)
  rw [sum_sub_distrib, sum_sub_distrib, sum_const, sum_const, hn]
  funext i
  have hi := congrFun he i.castSucc
  simp only [Pi.add_apply, Finset.sum_apply, hom, shift, AddMonoidHom.coe_mk,
    ZeroHom.coe_mk, Fin.snoc_castSucc] at hi
  simp only [Pi.add_apply, Pi.sub_apply, Finset.sum_apply]
  rw [hi]
  abel

private lemma large_residual (h : Free A x) (hB : B ⊆ A) (hc : Corrects A B x R T)
    (hI : I ⊆ A \ B) (hf : ∀ (n : ℕ) v, (n : ℝ) ≤ T → Word (hom ∘ x) B n v →
      ∃ U ⊆ A \ B, U.Nonempty ∧ ∑ b ∈ U, hom (x b) = ∑ b ∈ I, hom (x b) + v)
    (ha : a ∈ B) (hS : S ⊆ B.erase a) :
    ∃ i, R < |((∑ b ∈ I, (x b - x a)) + ∑ b ∈ S, (x b - x a)) i| := by
  by_contra! hn
  let w b := x b - x a
  let v := ∑ b ∈ I, w b + ∑ b ∈ S, w b
  let P := AddSubgroup.closure (x '' (A : Set ℕ))
  have hw {b} (hb : b ∈ A) : w b ∈ P := P.sub_mem
    (AddSubgroup.subset_closure (Set.mem_image_of_mem x hb))
    (AddSubgroup.subset_closure (Set.mem_image_of_mem x (hB ha)))
  have hv : -v ∈ P := P.neg_mem (P.add_mem
    (P.sum_mem fun b hb ↦ hw (sdiff_subset (hI hb)))
    (P.sum_mem fun b hb ↦ hw (hB (mem_of_mem_erase (hS hb)))))
  obtain ⟨n, hn', hw'⟩ := hc _ hv (fun i ↦ by rw [Pi.neg_apply, abs_neg]; exact hn i)
  obtain ⟨U, hU, hne, he⟩ := hf n _ hn' hw'
  have hu : U ⊆ A.erase a := by
    intro b hb
    obtain ⟨hb', hnot⟩ := mem_sdiff.mp (hU hb)
    exact mem_erase.mpr ⟨by rintro rfl; contradiction, hb'⟩
  have hd : Disjoint U S := disjoint_left.mpr fun b hb hs ↦
    (mem_sdiff.mp (hU hb)).2 (mem_of_mem_erase (hS hs))
  apply h a (hB ha) (U ∪ S) (union_subset hu (hS.trans (erase_subset_erase _ hB)))
    (hne.mono subset_union_left)
  rw [sum_union hd, exchange he a]
  unfold v w
  abel

private lemma box_dot (hd : d ≤ 4) {u v : Fin d → ℝ} {K : ℝ} (hk : 0 ≤ K)
    (hu : ∀ i, |u i| ≤ K) (hv : ∀ i, |v i| ≤ 4) : |u ⬝ᵥ v| ≤ 16 * K := by
  unfold dotProduct
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _i : Fin d, K * 4 := sum_le_sum fun i _ ↦ by
      rw [abs_mul]
      exact mul_le_mul (hu i) (hv i) (abs_nonneg _) hk
    _ ≤ _ := by
      simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
      nlinarith [show (d : ℝ) ≤ 4 by exact_mod_cast hd]

private lemma flip (hd : d ≤ 4) {v w : Fin d → ℝ} (hw : ∀ i, |w i| ≤ 4)
    (h : v ⬝ᵥ v ≤ (v - w) ⬝ᵥ (v - w)) : v ⬝ᵥ w ≤ 32 := by
  rw [sub_dotProduct, dotProduct_sub, dotProduct_sub, dotProduct_comm w v] at h
  linarith [(abs_le.mp (box_dot hd (by norm_num) hw hw)).2]

private lemma balance {θ M : ℝ} (hS : S ⊆ B) (v : ℕ → ℝ) (hθ : 0 ≤ θ)
    (hp : ∀ b ∈ S, -v b ≤ θ) (hn : ∀ b ∈ B, b ∉ S → v b ≤ θ)
    (hs : ∑ b ∈ S, v b ≤ M) :
    ∑ b ∈ B, max 0 (v b) ≤ M + B.card * θ := by
  have ht : ∑ b ∈ S, max 0 (v b) ≤ ∑ b ∈ S, (v b + θ) :=
    sum_le_sum fun b hb ↦ max_le (by linarith [hp b hb]) (by linarith)
  have hc : (∑ b ∈ B \ S, max 0 (v b)) ≤ ∑ _b ∈ B \ S, θ :=
    sum_le_sum fun b hb ↦ max_le hθ (hn b (mem_sdiff.mp hb).1 (mem_sdiff.mp hb).2)
  rw [sum_add_distrib] at ht
  rw [← sum_sdiff hS, show (B.card : ℝ) * θ = ∑ _b ∈ B, θ by simp,
    ← sum_sdiff hS (f := fun _ ↦ θ)]
  linarith

private lemma at_minimum (hd : d ≤ 4) (hR : 0 < R) (w : ℕ → Fin d → ℝ)
    (hb : ∀ b ∈ B, ∀ i, |w b i| ≤ 4) (hi : ∀ b ∈ I, ∀ i, |w b i| ≤ 4)
    (ha : w a = 0) (hS : S ⊆ B.erase a)
    (v : Fin d → ℝ) (he : v = ∑ b ∈ I, w b + ∑ b ∈ S, w b)
    (hbig : ∃ i, R < |v i|)
    (hm : ∀ U ⊆ B.erase a, v ⬝ᵥ v ≤ (∑ b ∈ I, w b + ∑ b ∈ U, w b) ⬝ᵥ
      (∑ b ∈ I, w b + ∑ b ∈ U, w b)) :
    ∃ u : Fin d → ℝ, (∀ i, |u i| ≤ 1) ∧ (∃ j, |u j| = 1) ∧
      ∑ b ∈ B, max 0 (u ⬝ᵥ w b) ≤ 16 * (I.card : ℝ) + B.card * (32 / R) := by
  obtain ⟨i, hlarge⟩ := hbig
  obtain ⟨j, -, hj⟩ := exists_max_image univ (fun j ↦ |v j|) ⟨i, mem_univ _⟩
  let L := |v j|
  have hL : R ≤ L := hlarge.le.trans (hj i (mem_univ _))
  have hl : 0 < L := hR.trans_le hL
  let u := -(L⁻¹ • v)
  have hu (k) : |u k| = |v k| / L := by
    rw [show u k = -(L⁻¹ * v k) from rfl, abs_neg, abs_mul, abs_inv, abs_of_pos hl, div_eq_inv_mul]
  have hu' (k) : |u k| ≤ 1 := by rw [hu, div_le_one hl]; exact hj k (mem_univ _)
  have hp (b) : u ⬝ᵥ w b = -(L⁻¹ * (v ⬝ᵥ w b)) := by
    unfold u
    rw [neg_dotProduct, smul_dotProduct, smul_eq_mul]
  have hdiv (z : ℝ) (hz : z ≤ 32) : L⁻¹ * z ≤ 32 / R := by
    rw [← div_eq_inv_mul]
    exact div_le_div₀ (by norm_num) hz hR hL
  refine ⟨u, hu', ⟨j, by rw [hu]; exact div_self hl.ne'⟩, ?_⟩
  apply balance (hS.trans (erase_subset _ _)) _ (by positivity)
  · intro b h
    rw [hp, neg_neg]
    apply hdiv
    apply flip hd (hb b (mem_of_mem_erase (hS h)))
    have hmin := hm (S.erase b) ((erase_subset _ _).trans hS)
    rw [sum_erase_eq_sub h, ← add_sub_assoc, ← he] at hmin
    exact hmin
  · intro b h hnot
    by_cases heq : b = a
    · subst b
      rw [ha, dotProduct_zero]
      positivity
    rw [hp, ← mul_neg, ← dotProduct_neg]
    apply hdiv
    apply flip hd (fun i ↦ by rw [Pi.neg_apply, abs_neg]; exact hb b h i)
    have hmin := hm (insert b S) (insert_subset (mem_erase.mpr ⟨heq, h⟩) hS)
    rw [sum_insert hnot, add_comm (w b), ← add_assoc, ← he] at hmin
    simpa only [sub_neg_eq_add] using hmin
  · have hv : u ⬝ᵥ v ≤ 0 := by
      change (-(L⁻¹ • v)) ⬝ᵥ v ≤ 0
      rw [neg_dotProduct, smul_dotProduct, smul_eq_mul]
      exact neg_nonpos.mpr (mul_nonneg (by positivity) (sum_nonneg fun i _ ↦ mul_self_nonneg _))
    have hi' : ∑ _b ∈ I, (-16 : ℝ) ≤ ∑ b ∈ I, u ⬝ᵥ w b := by
      refine sum_le_sum fun b h ↦ ?_
      simpa using (abs_le.mp (box_dot hd (by norm_num) hu' (hi b h))).1
    rw [sum_const, nsmul_eq_mul] at hi'
    rw [he, dotProduct_add, dotProduct_sum, dotProduct_sum] at hv
    linarith

/-- In dimension at most four, let `x` be non-averaging on `A` with all coordinates bounded
in absolute value by two. If `B ⊆ A` corrects vectors of positive radius `R` by words of
length at most `T`, and a seed outside `B` absorbs such words, then `B` has normals with
positive projection sum at most `16 |A ∖ B| + 32 |B| / R`. -/
public theorem supporting_normals (hd : d ≤ 4) (hR : 0 < R) (h : Free A x) (hB : B ⊆ A)
    (hb : ∀ b ∈ A, ∀ i, |x b i| ≤ 2) (hc : Corrects A B x R T)
    (hf : Flexible A B (hom ∘ x) T) :
    Supported B x (16 * ((A \ B).card : ℝ) + B.card * (32 / R)) := by
  obtain ⟨I, hI, -, hf⟩ := hf
  intro a ha
  let w (b : ℕ) := x b - x a
  let v (S : Finset ℕ) := ∑ b ∈ I, w b + ∑ b ∈ S, w b
  obtain ⟨S, hS, hm⟩ := exists_min_image (B.erase a).powerset (fun S ↦ v S ⬝ᵥ v S)
    ⟨∅, empty_mem_powerset _⟩
  have hw (b : ℕ) (hb' : b ∈ A) (i : Fin d) : |w b i| ≤ 4 :=
    (abs_sub (x b i) (x a i)).trans (by linarith [hb b hb' i, hb a (hB ha) i])
  have hs := mem_powerset.mp hS
  obtain ⟨u, hu, hj, hh⟩ := at_minimum hd hR w (fun b h ↦ hw b (hB h))
    (fun b h ↦ hw b (sdiff_subset (hI h))) (sub_self _) hs (v S) rfl
    (large_residual h hB hc hI hf ha hs) (fun U hU ↦ hm U (mem_powerset.mpr hU))
  exact ⟨u, hu, hj, hh.trans (add_le_add_left
    (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (card_le_card hI)) (by norm_num)) _)⟩

end NonAveraging
