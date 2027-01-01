/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Prod

/-!
# Splitting pairs in a rank-filtered Fourier convolution

For $X=Y+Z$, if the three kernels span the domain, a linear section of their addition map
splits every input into three pieces. If the three images also have zero intersection, the
pieces of each output have disjoint images, so their ranks add.
-/

@[expose] public section

namespace MathlibExt.Combinatorics.PseudorandomGrassmannWanted.PseudorandomGrassmann

open Module LinearMap

local notation "𝔽₂" => ZMod 2
local notation "Vec " n:arg => (Fin n → 𝔽₂)
local notation "HomV" => fun (p q : ℕ) ↦ (Vec p →ₗ[𝔽₂] Vec q)

private lemma rank_add_from_ranges {p q : ℕ} (A B : HomV p q)
    (ha : range A ≤ range (A + B)) (hb : range B ≤ range (A + B))
    (hi : Disjoint (range A) (range B)) : finrank 𝔽₂ (range (A + B)) =
      finrank 𝔽₂ (range A) + finrank 𝔽₂ (range B) := by
  have hr : range A ⊔ range B = range (A + B) := le_antisymm (sup_le ha hb) (range_add_le _ _)
  rw [← hr, ← Submodule.finrank_sup_add_finrank_inf_eq, hi.eq_bot, finrank_bot, add_zero]

private lemma split_three_kernels {p q : ℕ} (X Y Z : HomV p q)
    (hk : ker Z ⊔ (ker Y ⊔ ker X) = ⊤) :
    ∃ (u : Vec p →ₗ[𝔽₂] ker Z) (v : Vec p →ₗ[𝔽₂] ker Y) (w : Vec p →ₗ[𝔽₂] ker X),
      ∀ x, ((u x : ker Z) : Vec p) + (v x + (w x : Vec p)) = x := by
  let s := (ker Z).subtype.coprod ((ker Y).subtype.coprod (ker X).subtype)
  have hs : range s = ⊤ := by simpa [s, range_coprod] using hk
  obtain ⟨g, hg⟩ := s.exists_rightInverse_of_surjective hs
  exact ⟨(fst 𝔽₂ _ _).comp g, (fst 𝔽₂ _ _).comp ((snd 𝔽₂ _ _).comp g),
    (snd 𝔽₂ _ _).comp ((snd 𝔽₂ _ _).comp g), fun x ↦ LinearMap.congr_fun hg x⟩

/-- **Frequency-pair trichotomy for binary linear maps.** Let $X=Y+Z$ be maps between binary
coordinate spaces. Either their images have a common nonzero vector, their three kernels do
not span the domain, or there are maps $A,B,C$ with $X=A+B$, $Y=A+C$ and $Z=B-C$. In the last
case each of the three displayed decompositions adds the ranks of its two terms.

Source: [D. Ellis, G. Kindler and N. Lifshitz, *An analogue of Bonami's Lemma for functions on
spaces of linear maps, and 2-2 Games* (§5, Lemma 47)][ellis2022linear]. -/
theorem frequency_pair_trichotomy {p q : ℕ} (X Y Z : HomV p q) (h : Y + Z = X) :
    range X ⊓ (range Y ⊓ range Z) ≠ ⊥ ∨ ker Z ⊔ (ker Y ⊔ ker X) ≠ ⊤ ∨
    ∃ A B C : HomV p q, X = A + B ∧ Y = A + C ∧ Z = B - C ∧
      finrank 𝔽₂ (range X) = finrank 𝔽₂ (range A) + finrank 𝔽₂ (range B) ∧
      finrank 𝔽₂ (range Y) = finrank 𝔽₂ (range A) + finrank 𝔽₂ (range C) ∧
      finrank 𝔽₂ (range Z) = finrank 𝔽₂ (range B) + finrank 𝔽₂ (range C) := by
  classical
  by_cases hi : range X ⊓ (range Y ⊓ range Z) = ⊥
  · by_cases hk : ker Z ⊔ (ker Y ⊔ ker X) = ⊤
    · right; right
      obtain ⟨u, v, w, hs⟩ := split_three_kernels X Y Z hk
      let A := Y.comp ((ker Z).subtype.comp u)
      let B := Z.comp ((ker Y).subtype.comp v)
      let C := Y.comp ((ker X).subtype.comp w)
      have hu (x : Vec p) : Z (u x) = 0 := (u x).property
      have hv (x : Vec p) : Y (v x) = 0 := (v x).property
      have hw (x : Vec p) : Z (w x) = -Y (w x) := eq_neg_of_add_eq_zero_right
        ((LinearMap.congr_fun h (w x)).trans ((w x).property : X (w x) = 0))
      have hy : Y = A + C := by
        apply LinearMap.ext
        intro x
        simpa [A, C, map_add, hv] using (congrArg Y (hs x)).symm
      have hz : Z = B - C := by
        apply LinearMap.ext
        intro x
        simpa [B, C, map_add, hu, hw, sub_eq_add_neg] using (congrArg Z (hs x)).symm
      have hx : X = A + B := by rw [← h, hy, hz]; abel
      have haY : range A ≤ range Y := range_comp_le_range _ _
      have hbZ : range B ≤ range Z := range_comp_le_range _ _
      have hcY : range C ≤ range Y := range_comp_le_range _ _
      have haX : range A ≤ range X := by
        rintro _ ⟨x, rfl⟩
        exact ⟨u x, by simpa [A, hu] using (LinearMap.congr_fun h (u x)).symm⟩
      have hbX : range B ≤ range X := by
        rintro _ ⟨x, rfl⟩
        exact ⟨v x, by simpa [B, hv] using (LinearMap.congr_fun h (v x)).symm⟩
      have hcZ : range C ≤ range Z := by
        rintro _ ⟨x, rfl⟩
        exact ⟨-(w x : Vec p), by simp [C, hw]⟩
      have zero_of_mem (z : Vec q) (a : z ∈ range X) (b : z ∈ range Y) (c : z ∈ range Z) :
          z = 0 := by
        have hz' : z ∈ range X ⊓ (range Y ⊓ range Z) := ⟨a, b, c⟩
        exact (hi ▸ hz' : z ∈ (⊥ : Submodule 𝔽₂ (Vec q)))
      have hab : Disjoint (range A) (range B) := Submodule.disjoint_def.mpr
        fun z a b ↦ zero_of_mem z (haX a) (haY a) (hbZ b)
      have hac : Disjoint (range A) (range C) := Submodule.disjoint_def.mpr
        fun z a c ↦ zero_of_mem z (haX a) (haY a) (hcZ c)
      have hbc : Disjoint (range B) (range C) := Submodule.disjoint_def.mpr
        fun z b c ↦ zero_of_mem z (hbX b) (hcY c) (hbZ b)
      refine ⟨A, B, C, hx, hy, hz, ?_, ?_, ?_⟩
      · exact hx ▸ rank_add_from_ranges A B (hx ▸ haX) (hx ▸ hbX) hab
      · exact hy ▸ rank_add_from_ranges A C (hy ▸ haY) (hy ▸ hcY) hac
      · have he : Z = B + -C := hz.trans (sub_eq_add_neg ..)
        rw [he, ← range_neg C]
        exact rank_add_from_ranges B (-C) (he ▸ hbZ) (by rwa [range_neg, ← he])
          (by rwa [range_neg])
    · exact Or.inr (Or.inl hk)
  · exact Or.inl hi

private lemma range_kernel_of_rank_split {p q : ℕ} (A B : HomV p q)
    (h : finrank 𝔽₂ (range (A + B)) = finrank 𝔽₂ (range A) + finrank 𝔽₂ (range B)) :
    range A ≤ range (A + B) ∧ ker (A + B) ≤ ker A := by
  let S := range A ⊔ range B
  let I := range A ⊓ range B
  have he : finrank 𝔽₂ S + finrank 𝔽₂ I = finrank 𝔽₂ (range A) + finrank 𝔽₂ (range B) :=
    Submodule.finrank_sup_add_finrank_inf_eq (range A) (range B)
  have hle : range (A + B) ≤ S := range_add_le A B
  have hr := Submodule.finrank_mono hle
  have hS : range (A + B) = S := Submodule.eq_of_le_of_finrank_eq hle (by omega)
  have hI : I = ⊥ := Submodule.finrank_eq_zero.mp (by omega)
  refine ⟨hS ▸ le_sup_left, ?_⟩
  intro x hx
  have hz : A x + B x = 0 := hx
  have hb : A x ∈ range B := ⟨-x, by rw [map_neg, ← eq_neg_of_add_eq_zero_left hz]⟩
  have hi : A x ∈ I := ⟨A.mem_range_self x, hb⟩
  exact (hI ▸ hi : A x ∈ (⊥ : Submodule 𝔽₂ (Vec q)))

/-- **Number of rank-additive splittings.** A binary linear map $Y$ of rank $d$ has at most
$2^{d^2}$ ordered decompositions $Y=A+B$ with $\operatorname{rank}A+\operatorname{rank}B=d$.
The estimate includes the zero map.

Source: [D. Ellis, G. Kindler and N. Lifshitz, *An analogue of Bonami's Lemma for functions on
spaces of linear maps, and 2-2 Games* (§5.1, proof of Lemma 48)][ellis2022linear]. -/
theorem card_rank_splittings_le {p q : ℕ} (Y : HomV p q) :
    Nat.card {z : HomV p q × HomV p q // z.1 + z.2 = Y ∧
      finrank 𝔽₂ (range z.1) + finrank 𝔽₂ (range z.2) = finrank 𝔽₂ (range Y)} ≤
      2 ^ (finrank 𝔽₂ (range Y)) ^ 2 := by
  classical
  let L := {z : HomV p q × HomV p q // z.1 + z.2 = Y ∧
    finrank 𝔽₂ (range z.1) + finrank 𝔽₂ (range z.2) = finrank 𝔽₂ (range Y)}
  have bounds (z : L) : range z.val.1 ≤ range Y ∧ ker Y ≤ ker z.val.1 := by
    obtain ⟨⟨A, B⟩, hab, hr⟩ := z
    change range A ≤ range Y ∧ ker Y ≤ ker A
    subst Y
    exact range_kernel_of_rank_split A B hr.symm
  let F (z : L) : (Vec p ⧸ ker Y) →ₗ[𝔽₂] range Y :=
    (ker Y).liftQ (z.val.1.codRestrict (range Y) fun x ↦ (bounds z).1 (mem_range_self _ x))
      (fun x hx ↦ Subtype.ext ((bounds z).2 hx : z.val.1 x = 0))
  have hi : Function.Injective F := by
    intro a b he
    have h1 : a.val.1 = b.val.1 := LinearMap.ext fun x ↦
      congrArg Subtype.val (LinearMap.congr_fun he ((ker Y).mkQ x))
    have h2 : a.val.2 = b.val.2 := add_left_cancel ((h1 ▸ a.property.1).trans b.property.1.symm)
    exact Subtype.ext (Prod.ext h1 h2)
  let Q := Vec p ⧸ ker Y
  let instFin : Finite (Q →ₗ[𝔽₂] range Y) :=
    Finite.of_injective (fun g : Q →ₗ[𝔽₂] range Y ↦ (g : Q → range Y)) DFunLike.coe_injective
  apply (Nat.card_le_card_of_injective F hi).trans_eq
  rw [Nat.card_congr ((finBasis 𝔽₂ Q).constr (M' := range Y) 𝔽₂).symm.toEquiv, Nat.card_fun,
    Nat.card_fin, Nat.card_congr (finBasis 𝔽₂ (range Y)).equivFun.toEquiv, Nat.card_fun,
    Nat.card_zmod, Nat.card_fin, ← pow_mul, Y.quotKerEquivRange.finrank_eq, sq]

end MathlibExt.Combinatorics.PseudorandomGrassmannWanted.PseudorandomGrassmann
