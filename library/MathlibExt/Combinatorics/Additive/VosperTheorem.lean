/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Additive.CommonDifferenceProgressions
import Mathlib.Algebra.Field.ZMod
public import Mathlib.Combinatorics.Additive.CauchyDavenport

@[expose] public section

section
namespace MetaMathlibExt

open scoped Pointwise

private theorem zmod_eq_empty_or_univ_of_subset_add_singleton {p : ℕ} [Fact (Nat.Prime p)]
    (X : Finset (ZMod p)) (δ : ZMod p) (hδ : δ ≠ 0) (h : X ⊆ X + {δ}) :
    X = ∅ ∨ X = Finset.univ := by
  rcases X.eq_empty_or_nonempty with rfl | hne
  · exact Or.inl rfl
  have heq : X = X + {δ} := Finset.eq_of_subset_of_card_le h (Finset.card_add_singleton X δ).le
  have hcd := ZMod.cauchy_davenport Fact.out hne (Finset.insert_nonempty 0 {δ})
  rw [Finset.card_pair hδ.symm, Finset.insert_eq, Finset.add_union, Finset.singleton_zero,
    add_zero, ← heq, Finset.union_self] at hcd
  have hle := Finset.card_le_univ X
  rw [ZMod.card] at hle
  exact Or.inr (Finset.eq_univ_of_card X (by rw [ZMod.card]; omega))

/-- A finset `S` is an arithmetic progression of length `S.card` with first term `a` and
difference `d` exactly when it is the image of `Finset.range S.card` under `i ↦ a + i • d`. -/
private theorem isAPOfLengthWith_iff_image_eq {G : Type*} [AddCommMonoid G] [DecidableEq G]
    (S : Finset G) (a d : G) :
    (S : Set G).IsAPOfLengthWith S.card a d ↔
      S = Finset.image (fun i : ℕ => a + i • d) (Finset.range S.card) := by
  have key : ((Finset.image (fun i : ℕ => a + i • d) (Finset.range S.card) : Finset G) :
      Set G) = {a + n • d | (n : ℕ) (_ : n < (S.card : ℕ∞))} := by
    ext x
    simp
  rw [Set.IsAPOfLengthWith, ENat.card_coe_set_eq, Set.encard_coe_eq_coe_finsetCard, ← key,
    Finset.coe_inj]
  exact and_iff_right rfl

/-- **Arithmetic progressions from a finite range.** If a finset `S` in an additive commutative
monoid is the image of `Finset.range S.card` under `i ↦ a + i • d`, its underlying set is an
arithmetic progression of length `S.card`, with first term `a` and difference `d`. -/
public theorem isAPOfLengthWith_of_image_eq {G : Type*} [AddCommMonoid G]
    [DecidableEq G] (S : Finset G) (a d : G)
    (h : S = Finset.image (fun i : ℕ => a + i • d) (Finset.range S.card)) :
    (S : Set G).IsAPOfLengthWith S.card a d :=
  (isAPOfLengthWith_iff_image_eq S a d).mpr h

private theorem zmod_ap_of_sdiff_add_singleton_eq_singleton {p : ℕ} [Fact (Nat.Prime p)]
    (A : Finset (ZMod p)) (hne : A ≠ Finset.univ)
    (d : ZMod p) (hd : d ≠ 0) (a : ZMod p)
    (hsingle : A \ (A + {d}) = {a}) :
    A = Finset.image (fun i : ℕ => a + i • d) (Finset.range A.card) := by
  have haA : a ∈ A := Finset.sdiff_subset (hsingle ▸ Finset.mem_singleton_self a)
  -- (1) the least `j` for which `a + j • d` falls outside `A` is at most `p`
  obtain ⟨y, hy⟩ : ∃ y, y ∉ A := by simpa [Finset.eq_univ_iff_forall] using hne
  have hout : a + ((y - a) * d⁻¹).val • d ∉ A := by simpa [hd] using hy
  have hex : ∃ j, a + j • d ∉ A := ⟨_, hout⟩
  obtain ⟨j, hj, hjmin⟩ : ∃ j, a + j • d ∉ A ∧ ∀ i < j, a + i • d ∈ A :=
    ⟨Nat.find hex, Nat.find_spec hex, fun i hi => not_not.mp (Nat.find_min hex hi)⟩
  have hjp : j ≤ p := not_lt.mp fun h => hout (hjmin _ ((ZMod.val_lt _).trans h))
  have hj0 : 0 < j := Nat.pos_of_ne_zero (by rintro rfl; simp [haA] at hj)
  -- (2) `R ⊆ A`, and the leftover `A \ R` lies in its translate by `d`
  set R := Finset.image (fun i : ℕ => a + i • d) (Finset.range j) with hRdef
  have hRA : R ⊆ A := Finset.image_subset_iff.mpr fun i hi => hjmin i (Finset.mem_range.mp hi)
  have haR : a ∈ R := Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr hj0, by simp⟩
  have hWsub : A \ R ⊆ A \ R + {d} := by
    intro x hx
    obtain ⟨hxA, hxR⟩ := Finset.mem_sdiff.mp hx
    have hxAd : x ∈ A + {d} := by
      by_contra hc
      have hxa : x ∈ A \ (A + {d}) := Finset.mem_sdiff.mpr ⟨hxA, hc⟩
      rw [hsingle, Finset.mem_singleton] at hxa
      exact hxR (hxa ▸ haR)
    simp only [Finset.mem_add, Finset.mem_singleton, exists_eq_left] at hxAd
    obtain ⟨u, hu, rfl⟩ := hxAd
    refine Finset.add_mem_add (Finset.mem_sdiff.mpr ⟨hu, fun huR => ?_⟩)
      (Finset.mem_singleton_self d)
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp huR
    rw [Finset.mem_range] at hi
    rw [add_assoc, ← succ_nsmul] at hxA hxR
    have hij : i + 1 ≠ j := fun h => hj (h ▸ hxA)
    exact hxR (Finset.mem_image_of_mem _ (Finset.mem_range.mpr (by omega)))
  have hAR : A = R := by
    rcases zmod_eq_empty_or_univ_of_subset_add_singleton _ d hd hWsub with h | h
    · exact (Finset.sdiff_eq_empty_iff_subset.mp h).antisymm hRA
    · exact absurd haR (Finset.mem_sdiff.mp (h ▸ Finset.mem_univ a)).2
  -- (3) the first `j ≤ p` terms are distinct
  have hinj : Set.InjOn (fun i : ℕ => a + i • d) ↑(Finset.range j) := by
    have hord : addOrderOf d = p := addOrderOf_eq_prime (by simp) hd
    intro i hi k hk h
    rw [Finset.mem_coe, Finset.mem_range] at hi hk
    exact nsmul_injOn_Iio_addOrderOf (Set.mem_Iio.mpr (by omega)) (Set.mem_Iio.mpr (by omega))
      (add_left_cancel h)
  have hAj : A.card = j := by
    rw [hAR, hRdef, Finset.card_image_of_injOn hinj, Finset.card_range]
  rwa [hAj]

private theorem zmod_exists_sdiff_add_singleton_eq_singleton {p : ℕ} [Fact (Nat.Prime p)]
    (A : Finset (ZMod p)) (hA : A.Nonempty) (hne : A ≠ Finset.univ)
    (d : ZMod p) (hd : d ≠ 0)
    (hle : (A ∪ (A + {d})).card ≤ A.card + 1) :
    ∃ a, A \ (A + {d}) = {a} := by
  have hU := Finset.card_sdiff_add_card A (A + {d})
  rw [Finset.card_add_singleton] at hU
  have hpos : 0 < (A \ (A + {d})).card := Finset.card_pos.mpr <| Finset.sdiff_nonempty.mpr
    fun h => (zmod_eq_empty_or_univ_of_subset_add_singleton A d hd h).elim hA.ne_empty hne
  exact Finset.card_eq_one.mp (by omega)

private theorem zmod_ap_of_critical_with_ap {p : ℕ} [Fact (Nat.Prime p)]
    (A B : Finset (ZMod p)) (hA : A.Nonempty)
    (d b : ZMod p) (hbB : (B : Set (ZMod p)).IsAPOfLengthWith B.card b d)
    (hB2 : 2 ≤ B.card)
    (hcrit : (A + B).card = A.card + B.card - 1)
    (hlt : (A + B).card < p) :
    ∃ a, ((A : Set (ZMod p)).IsAPOfLengthWith A.card a d) := by
  -- write `B.card = m + 1`, and let `P` be the first `m` terms of `B`
  obtain ⟨m, hm⟩ : ∃ m, B.card = m + 1 := ⟨B.card - 1, by omega⟩
  rw [isAPOfLengthWith_iff_image_eq, hm] at hbB
  have hd0 : d ≠ 0 := by
    rintro rfl
    have hle := Finset.card_le_card (show B ⊆ {b} by rw [hbB, Finset.image_subset_iff]; simp)
    rw [Finset.card_singleton] at hle
    omega
  set P := Finset.image (fun i : ℕ => b + i • d) (Finset.range m) with hPdef
  have hPm : B.card ≤ P.card + 1 := by
    rw [hbB, Finset.range_add_one, Finset.image_insert]
    exact Finset.card_insert_le _ _
  have hPB : P ∪ (P + {d}) ⊆ B := by
    rw [hbB]
    refine Finset.union_subset (Finset.image_subset_image (Finset.range_mono m.le_succ))
      (Finset.add_subset_iff.mpr fun x hx y hy => ?_)
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
    rw [Finset.mem_singleton.mp hy, add_assoc, ← succ_nsmul]
    exact Finset.mem_image_of_mem _ (by simpa using hi)
  have hsum : A ∪ (A + {d}) + P ⊆ A + B := by
    rw [Finset.union_add, add_assoc, add_comm {d} P, ← Finset.add_union]
    exact Finset.add_subset_add_left hPB
  -- Cauchy-Davenport on `A ∪ (A + {d})` and `P`
  have hcd := ZMod.cauchy_davenport (s := A ∪ (A + {d})) Fact.out
    (hA.mono Finset.subset_union_left) (Finset.card_pos.mp (by omega : 0 < P.card))
  have hle := Finset.card_le_card hsum
  have hAne : A ≠ Finset.univ := (Finset.card_lt_iff_ne_univ A).mp <| by
    rw [ZMod.card]
    omega
  obtain ⟨a, ha⟩ := zmod_exists_sdiff_add_singleton_eq_singleton A hA hAne d hd0 (by omega)
  exact ⟨a, isAPOfLengthWith_of_image_eq A a d
    (zmod_ap_of_sdiff_add_singleton_eq_singleton A hAne d hd0 a ha)⟩

private theorem zmod_critical_dual {p : ℕ} [Fact (Nat.Prime p)]
    (X B : Finset (ZMod p)) (hB : B.Nonempty)
    (hcrit : (X + B).card = X.card + B.card - 1)
    (hlt : (X + B).card < p) :
    (-(X + B)ᶜ).card = p - (X + B).card ∧ (-(X + B)ᶜ + B).card = p - X.card := by
  have hC : (-(X + B)ᶜ).card = p - (X + B).card := by
    rw [Finset.card_neg, Finset.card_compl, ZMod.card]
  have hsub : -(X + B)ᶜ + B ⊆ (-X)ᶜ := by
    intro z hz
    obtain ⟨c, hc, b, hb, rfl⟩ := Finset.mem_add.mp hz
    rw [Finset.mem_neg', Finset.mem_compl] at hc
    rw [Finset.mem_compl, Finset.mem_neg']
    exact fun h => hc (by simpa using Finset.add_mem_add h hb)
  have hle := Finset.card_le_card hsub
  rw [Finset.card_compl, Finset.card_neg, ZMod.card] at hle
  have hcd := ZMod.cauchy_davenport Fact.out
    (Finset.card_pos.mp (by omega : 0 < (-(X + B)ᶜ).card)) hB
  have hB1 := hB.card_pos
  exact ⟨hC, by omega⟩

private theorem zmod_critical_inter_add_singleton {p : ℕ} [Fact (Nat.Prime p)]
    (X B : Finset (ZMod p)) (hB : B.Nonempty)
    (hcrit : (X + B).card = X.card + B.card - 1)
    (δ : ZMod p) (hY : (X ∩ (X + {δ})).Nonempty)
    (huntr : (X ∪ (X + {δ})).card + B.card - 1 ≤ p) :
    (X ∩ (X + {δ}) + B).card = (X ∩ (X + {δ})).card + B.card - 1 := by
  have hcdU := ZMod.cauchy_davenport (s := X ∪ (X + {δ})) Fact.out
    ((hY.mono Finset.inter_subset_left).mono Finset.subset_union_left) hB
  have hcdY := ZMod.cauchy_davenport Fact.out hY hB
  have hYadd := Finset.card_le_card (Finset.inter_add_subset (s₁ := X) (s₂ := X + {δ}) (t := B))
  have hYX := Finset.card_le_card (Finset.inter_subset_left (s₁ := X) (s₂ := X + {δ}))
  have hXY := Finset.card_union_add_card_inter X (X + {δ})
  have hXB := Finset.card_union_add_card_inter (X + B) (X + {δ} + B)
  rw [← Finset.union_add, add_right_comm X {δ} B, Finset.card_add_singleton] at hXB
  rw [add_right_comm X {δ} B] at hYadd
  rw [Finset.card_add_singleton] at hXY
  have hB1 := hB.card_pos
  omega

private theorem zmod_inter_add_singleton_card_le_one_of_min_witness {p : ℕ} [Fact (Nat.Prime p)]
    (B X : Finset (ZMod p)) (hB2 : 2 ≤ B.card) (hX2 : 2 ≤ X.card)
    (hcrit : (X + B).card = X.card + B.card - 1)
    (hle : (X + B).card ≤ p - 2)
    (hmin : ∀ Y : Finset (ZMod p), 2 ≤ Y.card ∧ (Y + B).card = Y.card + B.card - 1 ∧
      (Y + B).card ≤ p - 2 → X.card ≤ Y.card)
    (δ : ZMod p) (hd : δ ≠ 0) :
    (X ∩ (X + {δ})).card ≤ 1 := by
  by_contra! hc
  have hBne : B.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨hC, hCB⟩ := zmod_critical_dual X B hBne hcrit (by omega)
  have hXC := hmin (-(X + B)ᶜ) ⟨by omega, by omega, by omega⟩
  have hUY := Finset.card_union_add_card_inter X (X + {δ})
  rw [Finset.card_add_singleton] at hUY
  have hYB : (X ∩ (X + {δ}) + B).card ≤ (X + B).card :=
    Finset.card_le_card (Finset.add_subset_add_right Finset.inter_subset_left)
  have hXY := hmin _ ⟨hc, zmod_critical_inter_add_singleton X B hBne hcrit δ
    (Finset.card_pos.mp (by omega)) (by omega), by omega⟩
  have hXsub : X ⊆ X + {δ} :=
    Finset.inter_eq_left.mp (Finset.eq_of_subset_of_card_le Finset.inter_subset_left hXY)
  rcases zmod_eq_empty_or_univ_of_subset_add_singleton X δ hd hXsub with rfl | rfl
  · simp at hX2
  · rw [Finset.card_univ, ZMod.card] at hcrit
    omega

private theorem three_mul_card_le_card_add_of_inter_add_singleton_le_one
    {G : Type*} [AddCommGroup G] [DecidableEq G]
    (X B : Finset G)
    (hSidon : ∀ δ : G, δ ≠ 0 → (X ∩ (X + {δ})).card ≤ 1)
    (b₁ b₂ b₃ : G) (h1 : b₁ ∈ B) (h2 : b₂ ∈ B) (h3 : b₃ ∈ B)
    (h12 : b₁ ≠ b₂) (h13 : b₁ ≠ b₃) (h23 : b₂ ≠ b₃) :
    3 * X.card ≤ (X + B).card + 3 := by
  have hcap : ∀ u v : G, u ≠ v → ((X + {u}) ∩ (X + {v})).card ≤ 1 := by
    intro u v huv
    have htrans : (X + {u}) ∩ (X + {v}) = X ∩ (X + {v - u}) + {u} := by
      rw [Finset.inter_add_singleton, add_assoc, Finset.singleton_add_singleton, sub_add_cancel]
    rw [htrans, Finset.card_add_singleton]
    exact hSidon _ (sub_ne_zero.mpr huv.symm)
  have hsub : ∀ b ∈ B, X + {b} ⊆ X + B := fun b hb =>
    Finset.add_subset_add_left (Finset.singleton_subset_iff.mpr hb)
  have hle := Finset.card_le_card
    (Finset.union_subset (Finset.union_subset (hsub b₁ h1) (hsub b₂ h2)) (hsub b₃ h3))
  have hunion12 := Finset.card_union_add_card_inter (X + {b₁}) (X + {b₂})
  have hunion123 := Finset.card_union_add_card_inter (X + {b₁} ∪ (X + {b₂})) (X + {b₃})
  have hcap_le := Finset.card_union_le ((X + {b₁}) ∩ (X + {b₃})) ((X + {b₂}) ∩ (X + {b₃}))
  rw [← Finset.union_inter_distrib_right] at hcap_le
  simp only [Finset.card_add_singleton] at hunion12 hunion123
  have hp12 := hcap b₁ b₂ h12
  have hp13 := hcap b₁ b₃ h13
  have hp23 := hcap b₂ b₃ h23
  omega

private theorem zmod_vosper_ap_of_witness {p : ℕ} [Fact (Nat.Prime p)]
    (B : Finset (ZMod p)) (hB2 : 2 ≤ B.card)
    (wit : ∃ X, 2 ≤ X.card ∧ (X + B).card = X.card + B.card - 1 ∧ (X + B).card ≤ p - 2) :
    ∃ d a, ((B : Set (ZMod p)).IsAPOfLengthWith B.card a d) := by
  obtain ⟨X, ⟨hX2, hcrit, hle⟩, hmin⟩ := exists_minimalFor_of_wellFoundedLT _ Finset.card wit
  obtain hB | hB : B.card = 2 ∨ 2 < B.card := by omega
  · obtain ⟨x, y, _, rfl⟩ := Finset.card_eq_two.mp hB
    refine ⟨y - x, x, isAPOfLengthWith_of_image_eq _ x (y - x) ?_⟩
    rw [hB]
    simp [Finset.range_add_one, Finset.pair_comm]
  by_cases hXB : X.card < B.card
  · -- `X` is a progression by induction, hence so is `B`
    rw [add_comm X B] at hcrit hle
    rw [add_comm X.card] at hcrit
    obtain ⟨d, a, haX⟩ := zmod_vosper_ap_of_witness X hX2 ⟨B, hB2, hcrit, hle⟩
    exact ⟨d, zmod_ap_of_critical_with_ap B X (Finset.card_pos.mp (by omega)) d a haX hX2 hcrit
      (by omega)⟩
  · obtain ⟨b₁, b₂, b₃, m1, m2, m3, ne12, ne13, ne23⟩ := Finset.two_lt_card_iff.mp hB
    have hN10 := three_mul_card_le_card_add_of_inter_add_singleton_le_one X B
      (zmod_inter_add_singleton_card_le_one_of_min_witness B X hB2 hX2 hcrit hle
        fun Y hY => (le_total _ _).elim id (hmin hY)) b₁ b₂ b₃ m1 m2 m3 ne12 ne13 ne23
    omega
termination_by B.card

private theorem vosper_mpr_of_ap {p : ℕ} [Fact (Nat.Prime p)]
    (A B : Finset (ZMod p)) (hA : A.Nonempty) (hB : B.Nonempty)
    (hlt : (A + B).card < p)
    (d a b : ZMod p)
    (hdA : (A : Set (ZMod p)).IsAPOfLengthWith A.card a d)
    (hdB : (B : Set (ZMod p)).IsAPOfLengthWith B.card b d) :
    (A + B).card = A.card + B.card - 1 := by
  rw [isAPOfLengthWith_iff_image_eq] at hdA hdB
  have hsub : A + B ⊆ Finset.image (fun k : ℕ => (a + b) + k • d)
      (Finset.range (A.card + B.card - 1)) := by
    intro z hz
    obtain ⟨x, hx, y, hy, rfl⟩ := Finset.mem_add.mp hz
    rw [hdA, Finset.mem_image] at hx
    rw [hdB, Finset.mem_image] at hy
    obtain ⟨i, hi, rfl⟩ := hx
    obtain ⟨j, hj, rfl⟩ := hy
    rw [Finset.mem_range] at hi hj
    refine Finset.mem_image.mpr ⟨i + j, Finset.mem_range.mpr (by omega), ?_⟩
    rw [add_nsmul, add_add_add_comm]
  have hle := (Finset.card_le_card hsub).trans Finset.card_image_le
  rw [Finset.card_range] at hle
  have hcd := ZMod.cauchy_davenport Fact.out hA hB
  omega

private theorem vosper_mp_of_card_eq_pred {p : ℕ} [Fact (Nat.Prime p)]
    (A B : Finset (ZMod p)) (hA : A.Nonempty)
    (hcrit : (A + B).card = A.card + B.card - 1)
    (hABp : (A + B).card = p - 1) :
    ∃ c : ZMod p, (A + B)ᶜ = {c} ∧ B = (Finset.image (fun a => c - a) A)ᶜ := by
  have hA1 := hA.card_pos
  have hp2 : 2 ≤ p := (Fact.out : Nat.Prime p).two_le
  obtain ⟨c, hc⟩ := Finset.card_eq_one.mp
    (show (A + B)ᶜ.card = 1 by rw [Finset.card_compl, ZMod.card]; omega)
  have hcAB : c ∉ A + B := Finset.mem_compl.mp (hc ▸ Finset.mem_singleton_self c)
  refine ⟨c, hc, Finset.eq_of_subset_of_card_le (fun x hx => Finset.mem_compl.mpr fun h => ?_) ?_⟩
  · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp h
    exact hcAB (by simpa using Finset.add_mem_add ha hx)
  · rw [Finset.card_compl, ZMod.card, Finset.card_image_of_injective _ sub_right_injective]
    omega

/-- **Vosper's theorem.** Let $p$ be a prime and let $A$ and $B$ be nonempty subsets of
$\mathbb{Z}/p\mathbb{Z}$ whose sumset $A + B = \{a + b : a \in A, b \in B\}$ is not all of
$\mathbb{Z}/p\mathbb{Z}$. Then $|A + B| = |A| + |B| - 1$ if and only if one of the following
holds: (i) $\min(|A|, |B|) = 1$; (ii) $|A + B| = p - 1$ and there is an element
$c \in \mathbb{Z}/p\mathbb{Z}$ such that the complement of $A + B$ is $\{c\}$ and $B$ is the
complement of $c - A = \{c - a : a \in A\}$; or (iii) $A$ and $B$ are arithmetic progressions
with the same common difference, that is, there are $d, a_0, b_0 \in \mathbb{Z}/p\mathbb{Z}$
with $A = \{a_0 + n d : 0 \le n < |A|\}$ and $B = \{b_0 + n d : 0 \le n < |B|\}$.

Proves `Wanted` entry `vosper_eq_iff`.

Source: Fabián Arias, Jerson Borja, and Samuel Anaya, *Counting Integers
Representable as Sums of k-th Powers Modulo n*, Journal of Integer Sequences
26 (2023), Article 23.8.1, Theorem [Vosper] `theo_Vosper`, lines 256–267,
<https://cs.uwaterloo.ca/journals/JIS/VOL26/Borja/borja4.tex>.
-/
theorem vosper_eq_iff {p : ℕ} [Fact (Nat.Prime p)]
    (A B : Finset (ZMod p)) (hA : A.Nonempty) (hB : B.Nonempty)
    (hAB : A + B ≠ Finset.univ) :
    (A + B).card = A.card + B.card - 1 ↔
      (min A.card B.card = 1 ∨
        ((A + B).card = p - 1 ∧
          ∃ c : ZMod p,
            Finset.filter (fun x => x ∉ (A + B)) Finset.univ = {c} ∧
              B = Finset.filter
                (fun x => x ∉ Finset.image (fun a => c - a) A) Finset.univ) ∨
        AreFiniteArithmeticProgressionsWithCommonDifference A B) := by
  have hA1 : 1 ≤ A.card := Finset.card_pos.mpr hA
  have hlt : (A + B).card < p := by
    simpa only [ZMod.card] using (Finset.card_lt_iff_ne_univ (A + B)).mpr hAB
  simp only [Finset.filter_notMem_eq_sdiff, ← Finset.compl_eq_univ_sdiff]
  constructor
  · intro h
    by_cases hmin1 : min A.card B.card = 1
    · exact Or.inl hmin1
    · have hB1 : 1 ≤ B.card := Finset.card_pos.mpr hB
      by_cases hABp : (A + B).card = p - 1
      · exact Or.inr (Or.inl ⟨hABp, vosper_mp_of_card_eq_pred A B hA h hABp⟩)
      · obtain ⟨d, b, hbB⟩ :=
          zmod_vosper_ap_of_witness B (by omega) ⟨A, by omega, h, by omega⟩
        obtain ⟨a0, ha0A⟩ := zmod_ap_of_critical_with_ap A B hA d b hbB (by omega) h hlt
        exact Or.inr (Or.inr ⟨d, a0, b, ha0A, hbB⟩)
  · rintro (hmin | ⟨hABp, c, _, hBc⟩ | ⟨d, a, b, hdA, hdB⟩)
    · obtain h1 | h1 : A.card = 1 ∨ B.card = 1 := by omega
      all_goals
        obtain ⟨x, rfl⟩ := Finset.card_eq_one.mp h1
        simp
    · have hBcard := congrArg Finset.card hBc
      rw [Finset.card_compl, ZMod.card,
        Finset.card_image_of_injective _ sub_right_injective] at hBcard
      have hAp := Finset.card_le_univ A
      rw [ZMod.card] at hAp
      omega
    · exact vosper_mpr_of_ap A B hA hB hlt d a b hdA hdB

end MetaMathlibExt
end
