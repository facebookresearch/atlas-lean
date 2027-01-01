/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.Permutation.Order
public import MathlibExt.GroupTheory.Permutation.HighlyHomogeneous
public import MathlibExt.GroupTheory.Permutation.PointwiseTopology
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.GroupTheory.GroupAction.SubMulAction.Combination
import Mathlib.Order.CountableDenseLinearOrder
import Mathlib.Topology.Constructions

@[expose] public section

namespace MetaMathlibExt.CameronOrderGroupWanted

private noncomputable def scaleFun (M c x : ℚ) : ℚ :=
  if x ≤ M then x else M + (x - M) * c

/-- For `0 < c`, `scaleFun M c⁻¹` undoes `scaleFun M c`. -/
private theorem scaleFun_inv_scaleFun (M c : ℚ) (hc : 0 < c) (x : ℚ) :
    scaleFun M c⁻¹ (scaleFun M c x) = x := by
  by_cases h : x ≤ M
  · simp [scaleFun, h]
  · have hpos : 0 < (x - M) * c := mul_pos (sub_pos.mpr (lt_of_not_ge h)) hc
    have hle : ¬ (M + (x - M) * c ≤ M) := (lt_add_of_pos_right M hpos).not_ge
    simp [scaleFun, h, hle, mul_inv_cancel_right₀ hc.ne']

private theorem scale_strictMono (M c : ℚ) (hc : 0 < c) : StrictMono (scaleFun M c) := by
  have hright : StrictMono fun x : ℚ => M + (x - M) * c := fun _ _ h =>
    add_lt_add_right (mul_lt_mul_of_pos_right (sub_lt_sub_right h M) hc) M
  refine strictMono_id.ite' hright (p := (· ≤ M)) (fun _ _ h hy => h.le.trans hy) ?_
  intro x y hx hy _
  exact hx.trans_lt (lt_add_of_pos_right M (mul_pos (sub_pos.mpr (lt_of_not_ge hy)) hc))

private noncomputable def scalePerm (M c : ℚ) (hc : 0 < c) : Equiv.Perm ℚ where
  toFun := scaleFun M c
  invFun := scaleFun M c⁻¹
  left_inv := scaleFun_inv_scaleFun M c hc
  right_inv x := by simpa only [inv_inv] using scaleFun_inv_scaleFun M c⁻¹ (inv_pos.mpr hc) x

private theorem scalePerm_mem (M c : ℚ) (hc : 0 < c) : scalePerm M c hc ∈
    MetaMathlibExt.orderAutSubgroup ℚ :=
  fun _ _ => (scale_strictMono M c hc).lt_iff_lt.symm

private theorem exists_perm_image_eq : ∀ (n : ℕ) (sx sy : Finset ℚ),
    sx.card = n → sy.card = n →
    ∃ σ ∈ MetaMathlibExt.orderAutSubgroup ℚ, sx.image (⇑σ) = sy := by
  intro n
  induction n with
  | zero =>
    intro sx sy hsx hsy
    have hsx' : sx = ∅ := Finset.card_eq_zero.mp hsx
    have hsy' : sy = ∅ := Finset.card_eq_zero.mp hsy
    exact ⟨1, (MetaMathlibExt.orderAutSubgroup ℚ).one_mem, by simp [hsx', hsy']⟩
  | succ n ih =>
    intro sx sy hsx hsy
    have hsx_ne : sx.Nonempty := Finset.card_pos.mp (by omega)
    have hsy_ne : sy.Nonempty := Finset.card_pos.mp (by omega)
    let smax := sx.max' hsx_ne
    let tmax := sy.max' hsy_ne
    have hsmax_mem : smax ∈ sx := Finset.max'_mem sx hsx_ne
    have htmax_mem : tmax ∈ sy := Finset.max'_mem sy hsy_ne
    let sx' := sx.erase smax
    let sy' := sy.erase tmax
    obtain ⟨τ, hτmem, hτmap⟩ := ih sx' sy'
      (by simp [sx', Finset.card_erase_of_mem hsmax_mem, hsx])
      (by simp [sy', Finset.card_erase_of_mem htmax_mem, hsy])
    -- Place the pivot above the matched points and below both maxima, even if sy' is empty.
    have hsep : ∀ y ∈ sy', ∀ z ∈ ({τ smax, tmax} : Finset ℚ), y < z := by
      intro y hy z hz
      rcases Finset.mem_insert.mp hz with rfl | hz
      · rw [← hτmap] at hy
        obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hy
        exact (hτmem u smax).mp (Finset.lt_max'_of_mem_erase_max' sx hsx_ne hu)
      · rw [Finset.mem_singleton.mp hz]
        exact Finset.lt_max'_of_mem_erase_max' sy hsy_ne hy
    obtain ⟨M, hM, hlt⟩ := Order.exists_between_finsets _ _ hsep
    have hMs : M < τ smax := hlt _ (by simp)
    have hMt : M < tmax := hlt _ (by simp)
    let c := (tmax - M) / (τ smax - M)
    have hc : 0 < c := div_pos (sub_pos.mpr hMt) (sub_pos.mpr hMs)
    let ρ := scalePerm M c hc
    have hfix : sy'.image ρ = sy' := by
      refine (Finset.image_congr (g := id) ?_).trans Finset.image_id
      intro y hy
      exact ite_eq_left (hM y hy).le
    have hmax : ρ (τ smax) = tmax := by
      change scaleFun M c (τ smax) = tmax
      simp [scaleFun, hMs.not_ge, c, mul_div_cancel₀ _ (sub_pos.mpr hMs).ne']
    refine ⟨ρ * τ, (MetaMathlibExt.orderAutSubgroup ℚ).mul_mem (scalePerm_mem M c hc) hτmem, ?_⟩
    calc sx.image (⇑(ρ * τ))
        = (insert smax sx').image (⇑(ρ * τ)) :=
          congrArg (Finset.image (⇑(ρ * τ))) (Finset.insert_erase hsmax_mem).symm
      _ = insert (ρ (τ smax)) ((sx'.image τ).image ρ) := by
          rw [Finset.image_insert, Finset.image_image]; rfl
      _ = sy := by rw [hmax, hτmap, hfix]; exact Finset.insert_erase htmax_mem

open scoped Pointwise in
private theorem orderAut_isHighlyHomogeneous :
    MetaMathlibExt.IsHighlyHomogeneous (MetaMathlibExt.orderAutSubgroup ℚ) := by
  intro k
  constructor
  intro x y
  have hx : (x.val : Finset ℚ).card = k := x.prop
  have hy : (y.val : Finset ℚ).card = k := y.prop
  obtain ⟨σ, hσmem, hσmap⟩ := exists_perm_image_eq k x.val y.val hx hy
  refine ⟨⟨σ, hσmem⟩, ?_⟩
  apply Subtype.ext
  change (⟨σ, hσmem⟩ : ↥(MetaMathlibExt.orderAutSubgroup ℚ)) • (x.val : Finset ℚ) = y.val
  rw [Finset.smul_finset_def]
  have hrfl : (x.val.image fun a => (⟨σ, hσmem⟩ : ↥(MetaMathlibExt.orderAutSubgroup ℚ)) • a) =
      x.val.image (⇑σ) := rfl
  rw [hrfl, hσmap]

/--
**The order-automorphism group of the rationals is closed and highly homogeneous.** The group of
order automorphisms of $\mathbb{Q}$, that is, of the permutations $\sigma$ of $\mathbb{Q}$ such
that $a < b$ if and only if $\sigma(a) < \sigma(b)$ for all $a, b \in \mathbb{Q}$, is closed in
the topology of pointwise convergence on the permutations of $\mathbb{Q}$, where $\mathbb{Q}$
carries the discrete topology, and it is highly homogeneous: for every natural number $k$ it has
a single orbit on the $k$-element subsets of $\mathbb{Q}$.

Source: Daniele A. Gewurz and Francesca Merola, "Sequences realized as Parker vectors of
oligomorphic permutation groups," JIS 6,
https://cs.uwaterloo.ca/journals/JIS/VOL6/Gewurz/gewurz22.tex, lines 331-359,
source SHA-256 aa62fa83a5a0944c6903374ab69e7ab8d597622de49c86684e44b75f76baca21,
cited-span SHA-256 81f32b07c6496d97cbe329c5facf9480104f4afa49b8dfc347b1fd6b1e4f93c4.
Primary source, cited there: Peter J. Cameron, "Transitivity of permutation groups on unordered
sets," *Mathematische Zeitschrift* 148(2) (1976), 127--139, DOI 10.1007/BF01214702.

Proves `Wanted` entry `orderAutSubgroup_isClosed_and_highlyHomogeneous`.
-/
theorem orderAutSubgroup_isClosed_and_highlyHomogeneous :
    @IsClosed (Equiv.Perm ℚ) (Equiv.Perm.pointwiseTopology (α := ℚ))
      ↑(MetaMathlibExt.orderAutSubgroup ℚ) ∧
      MetaMathlibExt.IsHighlyHomogeneous (MetaMathlibExt.orderAutSubgroup ℚ) := by
  constructor
  · -- closedness in the pointwise topology
    let : TopologicalSpace ℚ := ⊥
    have : DiscreteTopology ℚ := ⟨rfl⟩
    unfold Equiv.Perm.pointwiseTopology
    rw [isClosed_induced_iff]
    refine ⟨{f : ℚ → ℚ | ∀ a b, a < b ↔ f a < f b}, ?_, ?_⟩
    · have hclosed : ∀ a b : ℚ, IsClosed {f : ℚ → ℚ | (a < b ↔ f a < f b)} := by
        intro a b
        by_cases h : a < b
        · have heq : {f : ℚ → ℚ | (a < b ↔ f a < f b)} =
              (fun f : ℚ → ℚ => (f a, f b)) ⁻¹' {p : ℚ × ℚ | p.1 < p.2} := by
            ext f
            simp [h]
          rw [heq]
          apply IsClosed.preimage _ (isClosed_discrete _)
          exact (continuous_apply a).prodMk (continuous_apply b)
        · have heq : {f : ℚ → ℚ | (a < b ↔ f a < f b)} =
              (fun f : ℚ → ℚ => (f a, f b)) ⁻¹' {p : ℚ × ℚ | ¬ p.1 < p.2} := by
            ext f
            simp [h]
          rw [heq]
          apply IsClosed.preimage _ (isClosed_discrete _)
          exact (continuous_apply a).prodMk (continuous_apply b)
      have hinter : {f : ℚ → ℚ | ∀ a b, a < b ↔ f a < f b} =
          ⋂ a, ⋂ b, {f : ℚ → ℚ | (a < b ↔ f a < f b)} := by
        ext f
        simp [Set.mem_iInter]
      rw [hinter]
      exact isClosed_iInter fun a => isClosed_iInter fun b => hclosed a b
    · ext σ
      simp only [Set.mem_preimage]
      rfl
  · exact orderAut_isHighlyHomogeneous

end MetaMathlibExt.CameronOrderGroupWanted
