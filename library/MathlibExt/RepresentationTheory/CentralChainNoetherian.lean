/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.RepresentationTheory.Subrepresentation
public import MathlibExt.GroupTheory.CentralChain
import Mathlib.Algebra.Module.Torsion.Basic
import Mathlib.RingTheory.Filtration

/-!
# Finitely generated representations of groups with a central chain

Let `ρ` be a representation of a group `Q` on a module `V` over a commutative Noetherian ring `T`,
and suppose that `V` is generated, as a representation, by a finitely generated submodule. The
results below apply when some subgroup that acts trivially has a central chain
(`MathlibExt.GroupTheory.CentralChain`), for example when `Q` is finitely generated and nilpotent.

## Main results

* `wellFoundedGT_subrepresentation_of_centralChain`: the subrepresentations of `V` satisfy the
  ascending chain condition.
* `exists_separating_of_centralChain`: if `T` is a domain, then for some nonzero `g : T` every
  nonzero non-unit `f` coprime to `g` acts injectively on `V`, and every vector divisible by all
  powers of `f` is a torsion vector.
-/

@[expose] public section

namespace MathlibExt.RepresentationTheory

open MathlibExt.GroupTheory Subgroup

section Translates

variable {T Q V : Type*} [CommRing T] [Group Q] [AddCommGroup V] [Module T V]
  (ρ : Representation T Q V)

/-- `N` is mapped into itself by every element of `F`. -/
private def Stable (F : Subgroup Q) (N : Submodule T V) : Prop := ∀ g ∈ F, ∀ v ∈ N, ρ g v ∈ N

variable {ρ}

private theorem mem_map_iff {g : Q} {L : Submodule T V} {v : V} :
    v ∈ L.map (ρ g) ↔ ρ g⁻¹ v ∈ L := by
  constructor
  · rintro ⟨w, hw, rfl⟩
    rwa [ρ.inv_self_apply]
  · exact fun h ↦ ⟨_, h, ρ.self_inv_apply g v⟩

private theorem map_map_mul (g h : Q) (L : Submodule T V) :
    (L.map (ρ h)).map (ρ g) = L.map (ρ (g * h)) := by
  rw [← Submodule.map_comp, map_mul]
  rfl

private theorem Stable.map_eq {F : Subgroup Q} {N : Submodule T V} (h : Stable ρ F N) {g : Q}
    (hg : g ∈ F) : N.map (ρ g) = N :=
  le_antisymm (Submodule.map_le_iff_le_comap.mpr fun v hv ↦ h g hg v hv)
    fun v hv ↦ mem_map_iff.mpr (h g⁻¹ (inv_mem hg) v hv)

private theorem Stable.sup {F : Subgroup Q} {M N : Submodule T V} (hM : Stable ρ F M)
    (hN : Stable ρ F N) : Stable ρ F (M ⊔ N) := by
  intro g hg v hv
  obtain ⟨m, hm, n, hn, rfl⟩ := Submodule.mem_sup.mp hv
  rw [map_add]
  exact add_mem (Submodule.mem_sup_left (hM g hg m hm)) (Submodule.mem_sup_right (hN g hg n hn))

private theorem Stable.inf {F : Subgroup Q} {M N : Submodule T V} (hM : Stable ρ F M)
    (hN : Stable ρ F N) : Stable ρ F (M ⊓ N) :=
  fun g hg v hv ↦ ⟨hM g hg v hv.1, hN g hg v hv.2⟩

private theorem Stable.mono {F F' : Subgroup Q} {N : Submodule T V} (h : Stable ρ F' N)
    (hF : F ≤ F') : Stable ρ F N := fun g hg ↦ h g (hF hg)

private theorem Stable.iSup {ι : Sort*} {F : Subgroup Q} {N : ι → Submodule T V}
    (h : ∀ i, Stable ρ F (N i)) : Stable ρ F (⨆ i, N i) := by
  intro g hg
  change ⨆ i, N i ≤ (⨆ i, N i).comap (ρ g)
  exact iSup_le fun i v hv ↦ Submodule.mem_iSup_of_mem i (h i g hg v hv)

variable (ρ) in
/-- The sum of the translates of `L` by the powers of `x` with exponent in `I`. -/
private def band (x : Q) (L : Submodule T V) (I : Set ℤ) : Submodule T V :=
  ⨆ i ∈ I, L.map (ρ (x ^ i))

private theorem band_mono (x : Q) (L : Submodule T V) {I J : Set ℤ} (h : I ⊆ J) :
    band ρ x L I ≤ band ρ x L J := biSup_mono h

private theorem band_insert (x : Q) (L : Submodule T V) (i : ℤ) (I : Set ℤ) :
    band ρ x L (insert i I) = L.map (ρ (x ^ i)) ⊔ band ρ x L I := iSup_insert

private theorem band_empty (x : Q) (L : Submodule T V) : band ρ x L ∅ = ⊥ := iSup_emptyset

private theorem band_iUnion (x : Q) (L : Submodule T V) (I : ℕ → Set ℤ) :
    band ρ x L (⋃ n, I n) = ⨆ n, band ρ x L (I n) := iSup_iUnion I _

private theorem map_zpow_zero (x : Q) (L : Submodule T V) : L.map (ρ (x ^ (0 : ℤ))) = L := by
  simp [Module.End.one_eq_id]

private theorem map_band (x : Q) (L : Submodule T V) (I : Set ℤ) (j : ℤ) :
    (band ρ x L {k | k + j ∈ I}).map (ρ (x ^ j)) = band ρ x L I := by
  simp only [band, Submodule.map_iSup, map_map_mul, ← zpow_add]
  apply le_antisymm
  · exact iSup₂_le fun k hk ↦ le_iSup₂_of_le (j + k) (by rwa [add_comm]) le_rfl
  · exact iSup₂_le fun k hk ↦ le_iSup₂_of_le (k - j) (by simpa using hk) (by simp)

private theorem stable_band {F : Subgroup Q} (hF : F.Normal) {L : Submodule T V}
    (hL : Stable ρ F L) (x : Q) (I : Set ℤ) : Stable ρ F (band ρ x L I) := by
  refine Stable.iSup fun i ↦ Stable.iSup fun _ ↦ fun g hg v hv ↦ ?_
  rw [mem_map_iff] at hv ⊢
  have h := hL ((x ^ i)⁻¹ * g * x ^ i) (by simpa using hF.conj_mem g hg (x ^ i)⁻¹) _ hv
  rw [← mul_apply_eq_comp, ← map_mul] at h ⊢
  simpa [mul_assoc] using h

private theorem stable_band_univ {F : Subgroup Q} (hF : F.Normal) {L : Submodule T V}
    (hL : Stable ρ F L) (x : Q) : Stable ρ (F ⊔ zpowers x) (band ρ x L Set.univ) := by
  intro g hg v hv
  obtain ⟨f, hf, w, hw, rfl⟩ := mem_sup_of_normal_left.mp hg
  obtain ⟨i, rfl⟩ := mem_zpowers_iff.mp hw
  rw [map_mul, mul_apply_eq_comp]
  refine stable_band hF hL x _ f hf _ ?_
  rw [← map_band x L Set.univ i]
  exact Submodule.mem_map_of_mem (by simpa using hv)

/-! ### The ascending chain condition -/

variable (ρ) in
/-- The ascending chain condition on the `F`-stable submodules of `L`. -/
private def Acc (F : Subgroup Q) (L : Submodule T V) : Prop :=
  WellFoundedGT {N : Submodule T V // N ≤ L ∧ Stable ρ F N}

private theorem le_of_inf_band_le {x : Q} {L N N' : Submodule T V} (hN : Stable ρ (zpowers x) N)
    (hN' : Stable ρ (zpowers x) N') (hNN' : N ≤ N') (hle : N' ≤ band ρ x L Set.univ)
    (h : ∀ n : ℕ, L ⊓ (N' ⊔ band ρ x L (Set.Icc (-n) (-1))) ≤
      N ⊔ band ρ x L (Set.Icc (-n) (-1))) : N' ≤ N := by
  have key (n : ℕ) : N' ⊓ band ρ x L (Set.Icc (-n) 0) ≤ N := by
    induction n with
    | zero =>
      rintro y ⟨hy, hyb⟩
      have h0 : band ρ x L (Set.Icc (-(0 : ℕ)) 0) = L := by
        have : Set.Icc (-((0 : ℕ) : ℤ)) 0 = insert 0 ∅ := by simp
        rw [this, band_insert, band_empty, sup_bot_eq, map_zpow_zero]
      have he : Set.Icc (-((0 : ℕ) : ℤ)) (-1) = ∅ := by simp
      have h1 := h 0 ⟨h0 ▸ hyb, Submodule.mem_sup_left hy⟩
      rwa [he, band_empty, sup_bot_eq] at h1
    | succ n ih =>
      rintro y ⟨hy, hyb⟩
      have hI : Set.Icc (-((n + 1 : ℕ) : ℤ)) 0 = insert 0 (Set.Icc (-((n + 1 : ℕ) : ℤ)) (-1)) := by
        ext k
        simp only [Set.mem_Icc, Set.mem_insert_iff]
        omega
      have hyb' := hyb
      rw [SetLike.mem_coe, hI, band_insert, map_zpow_zero] at hyb'
      obtain ⟨l, hl, d, hd, rfl⟩ := Submodule.mem_sup.mp hyb'
      have hl' : l ∈ N' ⊔ band ρ x L (Set.Icc (-((n + 1 : ℕ) : ℤ)) (-1)) := by
        have := sub_mem (Submodule.mem_sup_left hy) (Submodule.mem_sup_right (S := N') hd)
        simpa using this
      obtain ⟨y', hy', d', hd', rfl⟩ := Submodule.mem_sup.mp (h (n + 1) ⟨hl, hl'⟩)
      have hz : d' + d ∈ N' := by
        have := sub_mem hy (hNN' hy')
        have he : y' + d' + d - y' = d' + d := by abel
        rwa [he] at this
      -- Shifting by `x` brings the remainder into the range of the induction hypothesis.
      have hshift : ρ x (d' + d) ∈ band ρ x L (Set.Icc (-(n : ℤ)) 0) := by
        rw [← map_band x L (Set.Icc (-(n : ℤ)) 0) 1, zpow_one]
        refine Submodule.mem_map_of_mem ?_
        refine band_mono x L (fun k hk ↦ ?_) (add_mem hd' hd)
        simp only [Set.mem_Icc, Set.mem_ofPred_eq] at hk ⊢
        omega
      have hmem := ih ⟨hN' x (mem_zpowers x) _ hz, hshift⟩
      have hmem' := hN x⁻¹ (inv_mem (mem_zpowers x)) _ hmem
      rw [ρ.inv_self_apply] at hmem'
      rw [add_assoc]
      exact add_mem hy' hmem'
  intro v hv
  have hU : (Set.univ : Set ℤ) = ⋃ n : ℕ, Set.Icc (-(n : ℤ)) n := by
    ext k
    simp only [Set.mem_univ, Set.mem_iUnion, Set.mem_Icc, true_iff]
    exact ⟨k.natAbs, by omega⟩
  have hv' := hle hv
  rw [hU, band_iUnion] at hv'
  obtain ⟨n, hn⟩ := (Submodule.mem_iSup_of_directed _ (Monotone.directed_le fun a b hab ↦
    band_mono x L (Set.Icc_subset_Icc (by omega) (by omega)))).mp hv'
  have hmem : ρ (x ^ (-(n : ℤ))) v ∈ N := by
    refine key (2 * n) ⟨hN' _ (zpow_mem (mem_zpowers x) _) v hv, ?_⟩
    rw [← map_band x L _ (-(n : ℤ))]
    refine Submodule.mem_map_of_mem (band_mono x L (fun k hk ↦ ?_) hn)
    simp only [Set.mem_Icc, Set.mem_ofPred_eq] at hk ⊢
    omega
  have := hN (x ^ (n : ℤ)) (zpow_mem (mem_zpowers x) _) _ hmem
  rwa [zpow_neg, ρ.self_inv_apply] at this

private theorem acc_band_univ {F : Subgroup Q} (hF : F.Normal) {L : Submodule T V}
    (hL : Stable ρ F L) (hacc : Acc ρ F L) (x : Q) :
    Acc ρ (F ⊔ zpowers x) (band ρ x L Set.univ) := by
  have hacc' := wellFoundedGT_iff_monotone_chain_condition.mp hacc
  refine wellFoundedGT_iff_monotone_chain_condition.mpr fun a ↦ ?_
  have ha : ∀ i, Stable ρ F (a i : Submodule T V) := fun i ↦ (a i).2.2.mono le_sup_left
  let Λ (n i : ℕ) : {N : Submodule T V // N ≤ L ∧ Stable ρ F N} :=
    ⟨L ⊓ ((a i : Submodule T V) ⊔ band ρ x L (Set.Icc (-(n : ℤ)) (-1))), inf_le_left,
      hL.inf ((ha i).sup (stable_band hF hL x _))⟩
  have hΛ {n n' i i' : ℕ} (hn : n ≤ n') (hi : i ≤ i') : Λ n i ≤ Λ n' i' :=
    inf_le_inf_left L (sup_le_sup (a.monotone hi)
      (band_mono x L (Set.Icc_subset_Icc (by omega) le_rfl)))
  obtain ⟨i₀, hi₀⟩ := hacc' ⟨fun i ↦ Λ i i, fun _ _ h ↦ hΛ h h⟩
  choose N hN using fun n ↦ hacc' ⟨fun i ↦ Λ n i, fun _ _ h ↦ hΛ le_rfl h⟩
  let i₁ := max i₀ ((Finset.range i₀).sup N)
  refine ⟨i₁, fun m hm ↦ le_antisymm (a.monotone hm) ?_⟩
  refine le_of_inf_band_le (x := x) (L := L) ((a i₁).2.2.mono le_sup_right)
    ((a m).2.2.mono le_sup_right) (a.monotone hm) (a m).2.1 fun n ↦ ?_
  have hle : Λ n m ≤ Λ n i₁ := by
    by_cases hn : i₀ ≤ n
    · calc Λ n m ≤ Λ (max n m) (max n m) := hΛ (le_max_left _ _) (le_max_right _ _)
        _ = Λ i₀ i₀ := (hi₀ _ (hn.trans (le_max_left _ _))).symm
        _ ≤ Λ n i₁ := hΛ hn (le_max_left _ _)
    · have hNi : N n ≤ i₁ :=
        (Finset.le_sup (f := N) (Finset.mem_range.mpr (not_le.mp hn))).trans (le_max_right _ _)
      exact ((hN n m (hNi.trans hm)).symm.trans (hN n i₁ hNi)).le
  exact (show (Λ n m : Submodule T V) ≤ Λ n i₁ from hle).trans inf_le_right

/-! ### Separation by powers of a ring element -/

/-- Multiplication by `f` is injective on `C / B`, and every element of `C / B` divisible by all
powers of `f` is a torsion element. -/
private def Sep (f : T) (B C : Submodule T V) : Prop :=
  (∀ c ∈ C, f • c ∈ B → c ∈ B) ∧
    ∀ c ∈ C, (∀ k : ℕ, ∃ d ∈ C, c - f ^ k • d ∈ B) → ∃ t : T, t ≠ 0 ∧ t • c ∈ B

private theorem Sep.of_pow {f : T} {B C : Submodule T V} (h : Sep f B C) {c : V} (hc : c ∈ C)
    (k : ℕ) (hk : f ^ k • c ∈ B) : c ∈ B := by
  induction k with
  | zero => simpa using hk
  | succ k ih =>
    rw [pow_succ', mul_smul] at hk
    exact ih (h.1 _ (C.smul_mem _ hc) hk)

private theorem Sep.trans [IsDomain T] {f : T} {B C D : Submodule T V} (hBC : B ≤ C)
    (h₁ : Sep f B C) (h₂ : Sep f C D) : Sep f B D := by
  refine ⟨fun d hd hfd ↦ h₁.1 d (h₂.1 d hd (hBC hfd)) hfd, fun d hd h ↦ ?_⟩
  obtain ⟨t, ht, htd⟩ := h₂.2 d hd fun k ↦ (h k).imp fun e he ↦ ⟨he.1, hBC he.2⟩
  obtain ⟨s, hs, hsd⟩ := h₁.2 (t • d) htd fun k ↦ by
    obtain ⟨e, he, hde⟩ := h k
    have h1 : t • d - f ^ k • (t • e) ∈ B := by
      have := B.smul_mem t hde
      rwa [smul_sub, smul_comm t] at this
    refine ⟨t • e, h₂.of_pow (D.smul_mem _ he) k ?_, h1⟩
    simpa using sub_mem htd (hBC h1)
  exact ⟨s * t, mul_ne_zero hs ht, by rwa [mul_smul]⟩

private theorem Sep.refl [Nontrivial T] (f : T) (B : Submodule T V) : Sep f B B :=
  ⟨fun _ hc _ ↦ hc, fun c hc _ ↦ ⟨1, one_ne_zero, by simpa using hc⟩⟩

private theorem Sep.iSup [IsDomain T] {f : T} {C : ℕ → Submodule T V} (hC : Monotone C)
    (h : ∀ n, Sep f (C n) (C (n + 1))) : Sep f (C 0) (⨆ n, C n) := by
  have hle : ∀ m n, m ≤ n → Sep f (C m) (C n) := by
    intro m n hmn
    induction n, hmn using Nat.le_induction with
    | base => exact Sep.refl f _
    | succ n hmn ih => exact ih.trans (hC hmn) (h n)
  have hmem {v : V} : v ∈ ⨆ n, C n ↔ ∃ n, v ∈ C n :=
    Submodule.mem_iSup_of_directed _ hC.directed_le
  constructor
  · intro c hc hfc
    obtain ⟨n, hn⟩ := hmem.mp hc
    exact (hle 0 n n.zero_le).1 c hn hfc
  · intro c hc hk
    obtain ⟨n, hn⟩ := hmem.mp hc
    refine (hle 0 n n.zero_le).2 c hn fun k ↦ ?_
    obtain ⟨d, hd, hcd⟩ := hk k
    obtain ⟨m, hm⟩ := hmem.mp hd
    refine ⟨d, (hle n (max n m) (le_max_left _ _)).of_pow (hC (le_max_right n m) hm) k ?_, hcd⟩
    simpa using sub_mem hn (hC n.zero_le hcd)

private theorem Sep.sup {f : T} {B L : Submodule T V} (h : Sep f (L ⊓ B) L) :
    Sep f B (B ⊔ L) := by
  constructor
  · intro c hc hfc
    obtain ⟨b, hb, l, hl, rfl⟩ := Submodule.mem_sup.mp hc
    refine add_mem hb (h.1 l hl ⟨L.smul_mem f hl, ?_⟩).2
    rw [smul_add] at hfc
    exact (Submodule.add_mem_iff_right B (B.smul_mem f hb)).mp hfc
  · intro c hc hk
    obtain ⟨b, hb, l, hl, rfl⟩ := Submodule.mem_sup.mp hc
    obtain ⟨t, ht, htl⟩ := h.2 l hl fun k ↦ by
      obtain ⟨d, hd, hcd⟩ := hk k
      obtain ⟨b', hb', l', hl', rfl⟩ := Submodule.mem_sup.mp hd
      refine ⟨l', hl', sub_mem hl (L.smul_mem _ hl'), ?_⟩
      have := add_mem (sub_mem hcd hb) (B.smul_mem (f ^ k) hb')
      have he : b + l - f ^ k • (b' + l') - b + f ^ k • b' = l - f ^ k • l' := by
        rw [smul_add]
        abel
      rwa [he] at this
    exact ⟨t, ht, by rw [smul_add]; exact add_mem (B.smul_mem t hb) htl.2⟩

private theorem Sep.map {f : T} {B C : Submodule T V} (h : Sep f B C) (g : Q) :
    Sep f (B.map (ρ g)) (C.map (ρ g)) := by
  constructor
  · rintro _ ⟨c, hc, rfl⟩ hfc
    refine Submodule.mem_map_of_mem (h.1 c hc ?_)
    rw [mem_map_iff, ← map_smul, ρ.inv_self_apply] at hfc
    exact hfc
  · rintro _ ⟨c, hc, rfl⟩ hk
    obtain ⟨t, ht, htc⟩ := h.2 c hc fun k ↦ by
      obtain ⟨_, ⟨d, hd, rfl⟩, hcd⟩ := hk k
      rw [mem_map_iff, ← map_smul, ← map_sub, ρ.inv_self_apply] at hcd
      exact ⟨d, hd, hcd⟩
    exact ⟨t, ht, by rw [← map_smul]; exact Submodule.mem_map_of_mem htc⟩

private theorem sep_band_insert {f : T} {x : Q} {B L : Submodule T V}
    (hB : Stable ρ (zpowers x) B) {I : Set ℤ} {i : ℤ}
    (h : Sep f (L ⊓ (B ⊔ band ρ x L {k | k + i ∈ I})) L) :
    Sep f (B ⊔ band ρ x L I) (B ⊔ band ρ x L (insert i I)) := by
  have h' := h.map (ρ := ρ) (x ^ i)
  rw [Submodule.map_inf _ (fun a b hab ↦ by
      rw [← ρ.inv_self_apply (x ^ i) a, hab, ρ.inv_self_apply]), Submodule.map_sup, map_band,
    hB.map_eq (zpow_mem (mem_zpowers x) i)] at h'
  have h'' := h'.sup
  rwa [sup_assoc, sup_comm (band ρ x L I), ← band_insert] at h''

variable (ρ) in
/-- For every `F`-stable `B ≤ L` there is a nonzero `g` such that `Sep f B L` holds for all
nonzero non-units `f` coprime to `g`. -/
private def Generic (F : Subgroup Q) (L : Submodule T V) : Prop :=
  ∀ B ≤ L, Stable ρ F B →
    ∃ g : T, g ≠ 0 ∧ ∀ f ≠ 0, IsCoprime f g → ¬ IsUnit f → Sep f B L

private theorem generic_band_univ [IsDomain T] {F : Subgroup Q} (hF : F.Normal)
    {L : Submodule T V} (hL : Stable ρ F L) (hacc : Acc ρ F L) (hgen : Generic ρ F L) (x : Q) :
    Generic ρ (F ⊔ zpowers x) (band ρ x L Set.univ) := by
  intro B hBle hB
  have hBF : Stable ρ F B := hB.mono le_sup_left
  have hBx : Stable ρ (zpowers x) B := hB.mono le_sup_right
  let J : ℕ →o {N : Submodule T V // N ≤ L ∧ Stable ρ F N} :=
    ⟨fun n ↦ ⟨L ⊓ (B ⊔ band ρ x L (Set.Icc (-(n : ℤ)) (-1))), inf_le_left,
      hL.inf (hBF.sup (stable_band hF hL x _))⟩, fun m n h ↦ inf_le_inf_left L
        (sup_le_sup_left (band_mono x L (Set.Icc_subset_Icc (by omega) le_rfl)) B)⟩
  obtain ⟨n₀, hn₀⟩ := wellFoundedGT_iff_monotone_chain_condition.mp hacc J
  choose g hg₀ hg using fun n ↦ hgen (J n) (J n).2.1 (J n).2.2
  obtain ⟨g', hg'₀, hg'⟩ := hgen (L ⊓ (B ⊔ band ρ x L (Set.Ici 1))) inf_le_left
    (hL.inf (hBF.sup (stable_band hF hL x _)))
  refine ⟨(∏ n ∈ Finset.range (n₀ + 1), g n) * g',
    mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun n _ ↦ hg₀ n) hg'₀, fun f hf₀ hf hfu ↦ ?_⟩
  have hJ (n : ℕ) : Sep f (J n : Submodule T V) L := by
    have : J n = J (min n n₀) := by
      rcases le_total n n₀ with h | h
      · rw [min_eq_left h]
      · rw [min_eq_right h]
        exact (hn₀ n h).symm
    rw [this]
    exact hg _ f hf₀ (IsCoprime.prod_right_iff.mp hf.of_mul_right_left _
      (Finset.mem_range.mpr (by omega))) hfu
  -- Adjoin the nonnegative powers of `x` one at a time.
  have h₁ : Sep f B (B ⊔ band ρ x L (Set.Ici 0)) := by
    have hU : Set.Ici (0 : ℤ) = ⋃ n : ℕ, Set.Ico (0 : ℤ) n := by
      ext k
      simp only [Set.mem_Ici, Set.mem_iUnion, Set.mem_Ico]
      exact ⟨fun h ↦ ⟨k.toNat + 1, by omega⟩, fun ⟨_, h⟩ ↦ h.1⟩
    have h := Sep.iSup (f := f) (C := fun n : ℕ ↦ B ⊔ band ρ x L (Set.Ico (0 : ℤ) n))
      (fun m n h ↦ sup_le_sup_left (band_mono x L (Set.Ico_subset_Ico le_rfl (by omega))) B)
      (fun n ↦ by
        have hI : Set.Ico (0 : ℤ) ((n + 1 : ℕ) : ℤ) = insert (n : ℤ) (Set.Ico (0 : ℤ) n) := by
          ext k
          simp only [Set.mem_Ico, Set.mem_insert_iff]
          omega
        have hI' : {k : ℤ | k + n ∈ Set.Ico (0 : ℤ) n} = Set.Icc (-(n : ℤ)) (-1) := by
          ext k
          simp only [Set.mem_ofPred_eq, Set.mem_Ico, Set.mem_Icc]
          omega
        rw [hI]
        exact sep_band_insert hBx (by rw [hI']; exact hJ n))
    rw [← sup_iSup, ← band_iUnion, ← hU] at h
    simpa [band_empty] using h
  -- Then adjoin the negative powers of `x` one at a time.
  have h₂ : Sep f (B ⊔ band ρ x L (Set.Ici 0)) (B ⊔ band ρ x L Set.univ) := by
    have hU : (Set.univ : Set ℤ) = ⋃ n : ℕ, Set.Ici (-(n : ℤ)) := by
      ext k
      simp only [Set.mem_univ, Set.mem_iUnion, Set.mem_Ici, true_iff]
      exact ⟨k.natAbs, by omega⟩
    have h := Sep.iSup (f := f) (C := fun n : ℕ ↦ B ⊔ band ρ x L (Set.Ici (-(n : ℤ))))
      (fun m n h ↦ sup_le_sup_left (band_mono x L (Set.Ici_subset_Ici.mpr (by omega))) B)
      (fun n ↦ by
        have hI : Set.Ici (-((n + 1 : ℕ) : ℤ)) =
            insert (-((n + 1 : ℕ) : ℤ)) (Set.Ici (-(n : ℤ))) := by
          ext k
          simp only [Set.mem_Ici, Set.mem_insert_iff]
          omega
        have hI' : {k : ℤ | k + -((n + 1 : ℕ) : ℤ) ∈ Set.Ici (-(n : ℤ))} = Set.Ici 1 := by
          ext k
          simp only [Set.mem_ofPred_eq, Set.mem_Ici]
          omega
        rw [hI]
        exact sep_band_insert hBx (by rw [hI']; exact hg' f hf₀ hf.of_mul_right_right hfu))
    rw [← sup_iSup, ← band_iUnion, ← hU] at h
    simpa using h
  have h := h₁.trans le_sup_left h₂
  rwa [sup_eq_right.mpr hBle] at h

private theorem iSup_map_band_univ (x : Q) (L : Submodule T V) :
    ⨆ g : Q, (band ρ x L Set.univ).map (ρ g) = ⨆ g : Q, L.map (ρ g) := by
  apply le_antisymm
  · refine iSup_le fun g ↦ ?_
    simp only [band, Submodule.map_iSup, map_map_mul]
    exact iSup₂_le fun i _ ↦ le_iSup (fun g ↦ L.map (ρ g)) _
  · refine iSup_mono fun g ↦ Submodule.map_mono ?_
    exact le_iSup₂_of_le (f := fun i (_ : i ∈ Set.univ) ↦ L.map (ρ (x ^ i))) 0 trivial
      (map_zpow_zero x L).ge

private theorem iSup_map_eq_of_stable {L : Submodule T V} (hL : Stable ρ ⊤ L) :
    ⨆ g : Q, L.map (ρ g) = L := by
  simp only [hL.map_eq (mem_top _), ciSup_const]

private theorem acc_iSup_map {n : ℕ} {F : Subgroup Q} (h : CentralChain n F)
    {L : Submodule T V} (hL : Stable ρ F L) (hacc : Acc ρ F L) :
    Acc ρ ⊤ (⨆ g : Q, L.map (ρ g)) := by
  induction h generalizing L with
  | top => rwa [iSup_map_eq_of_stable hL]
  | step hF z _ _ ih =>
    rw [← iSup_map_band_univ z]
    exact ih (stable_band_univ hF hL z) (acc_band_univ hF hL hacc z)

private theorem generic_iSup_map [IsDomain T] {n : ℕ} {F : Subgroup Q} (h : CentralChain n F)
    {L : Submodule T V} (hL : Stable ρ F L) (hacc : Acc ρ F L) (hgen : Generic ρ F L) :
    Generic ρ ⊤ (⨆ g : Q, L.map (ρ g)) := by
  induction h generalizing L with
  | top => rwa [iSup_map_eq_of_stable hL]
  | step hF z _ _ ih =>
    rw [← iSup_map_band_univ z]
    exact ih (stable_band_univ hF hL z) (acc_band_univ hF hL hacc z)
      (generic_band_univ hF hL hacc hgen z)

/-! ### Finitely generated modules over the base ring -/

private theorem acc_of_fg [IsNoetherianRing T] {F : Subgroup Q} {S : Submodule T V} (hS : S.FG) :
    Acc ρ F S := by
  have : Module.Finite T S := Module.Finite.iff_fg.mpr hS
  refine wellFoundedGT_iff_monotone_chain_condition.mpr fun a ↦ ?_
  obtain ⟨n, hn⟩ := monotone_stabilizes_iff_noetherian.mpr (inferInstance : IsNoetherian T S)
    ⟨fun i ↦ (a i : Submodule T V).comap S.subtype, fun i j h ↦ Submodule.comap_mono (a.monotone h)⟩
  refine ⟨n, fun m hm ↦ Subtype.ext ?_⟩
  have h : (a n : Submodule T V).comap S.subtype = (a m : Submodule T V).comap S.subtype := hn m hm
  have h' := congrArg (Submodule.map S.subtype) h
  rwa [Submodule.map_comap_subtype, Submodule.map_comap_subtype, inf_eq_right.mpr (a n).2.1,
    inf_eq_right.mpr (a m).2.1] at h'

/-- For a finitely generated module over a Noetherian domain there is a nonzero `g` such that every
nonzero non-unit `f` coprime to `g` acts injectively and separates points up to torsion. -/
private theorem exists_separating_of_finite [IsDomain T] [IsNoetherianRing T] (N : Type*)
    [AddCommGroup N] [Module T N] [Module.Finite T N] :
    ∃ g : T, g ≠ 0 ∧ ∀ f ≠ 0, IsCoprime f g → ¬ IsUnit f → (∀ n : N, f • n = 0 → n = 0) ∧
      ∀ n : N, (∀ k : ℕ, ∃ d, n = f ^ k • d) → ∃ t : T, t ≠ 0 ∧ t • n = 0 := by
  classical
  obtain ⟨S, hS⟩ : (Submodule.torsion T N).FG := IsNoetherian.noetherian _
  have hS' : ∀ s ∈ S, ∃ t : T, t ≠ 0 ∧ t • s = 0 := fun s hs ↦ by
    obtain ⟨t, ht⟩ := (Submodule.mem_torsion_iff s).mp (hS ▸ Submodule.subset_span hs)
    exact ⟨t, nonZeroDivisors.ne_zero t.2, ht⟩
  choose! t ht₀ ht using hS'
  have hkill : ∀ n ∈ Submodule.torsion T N, (∏ s ∈ S, t s) • n = 0 := by
    intro n hn
    rw [← hS] at hn
    induction hn using Submodule.span_induction with
    | mem s hs =>
      rw [← Finset.prod_erase_mul S t hs, mul_smul, ht s hs, smul_zero]
    | zero => simp
    | add a b _ _ ha hb => rw [smul_add, ha, hb, add_zero]
    | smul r a _ ha => rw [smul_comm, ha, smul_zero]
  refine ⟨∏ s ∈ S, t s, Finset.prod_ne_zero_iff.mpr ht₀, fun f hf₀ hf hfu ↦ ⟨fun n hn ↦ ?_, ?_⟩⟩
  · obtain ⟨a, b, hab⟩ := hf
    have hmem : n ∈ Submodule.torsion T N :=
      (Submodule.mem_torsion_iff n).mpr ⟨⟨f, mem_nonZeroDivisors_of_ne_zero hf₀⟩, hn⟩
    calc n = (a * f + b * ∏ s ∈ S, t s) • n := by rw [hab, one_smul]
      _ = 0 := by simp only [add_smul, mul_smul, hn, hkill n hmem, smul_zero, add_zero]
  · intro n hn
    have hmem : n ∈ (⨅ i : ℕ, Ideal.span {f} ^ i • ⊤ : Submodule T N) := by
      refine Submodule.mem_iInf _ |>.mpr fun k ↦ ?_
      obtain ⟨d, rfl⟩ := hn k
      rw [Ideal.span_singleton_pow]
      exact Submodule.smul_mem_smul (Ideal.mem_span_singleton_self _) trivial
    obtain ⟨⟨r, hr⟩, hrn⟩ := (Ideal.mem_iInf_smul_pow_eq_bot_iff _ n).mp hmem
    refine ⟨1 - r, fun h ↦ hfu ?_, ?_⟩
    · rw [← Ideal.span_singleton_eq_top, Ideal.eq_top_iff_one, sub_eq_zero.mp h]
      exact hr
    · rw [sub_smul, one_smul, sub_eq_zero]
      exact hrn.symm

end Translates

/-! ### Main results -/

variable {T Q V : Type*} [CommRing T] [Group Q] [AddCommGroup V] [Module T V]
  {ρ : Representation T Q V} {n : ℕ} {K : Subgroup Q}

private theorem stable_of_trivial (hK : ∀ k ∈ K, ρ k = 1) (N : Submodule T V) : Stable ρ K N := by
  intro k hk v hv
  rwa [hK k hk, one_apply_eq_self]

/-- **Ascending chain condition on subrepresentations.** Let `T` be a commutative Noetherian ring
and `ρ` a representation of a group `Q` on a `T`-module `V`, generated as a representation by a
finitely generated submodule `S`: the translates of `S` span `V`. If a subgroup `K` of `Q` that acts
trivially on `V` has a central chain (`CentralChain`), then every ascending chain of
subrepresentations of `V` is eventually constant. -/
theorem wellFoundedGT_subrepresentation_of_centralChain [IsNoetherianRing T]
    (h : CentralChain n K) (hK : ∀ k ∈ K, ρ k = 1) {S : Submodule T V} (hS : S.FG)
    (hgen : ⨆ g : Q, S.map (ρ g) = ⊤) : WellFoundedGT (Subrepresentation ρ) := by
  have hacc := acc_iSup_map h (stable_of_trivial hK S) (acc_of_fg hS)
  rw [hgen] at hacc
  refine wellFoundedGT_iff_monotone_chain_condition.mpr fun a ↦ ?_
  obtain ⟨m, hm⟩ := wellFoundedGT_iff_monotone_chain_condition.mp hacc
    ⟨fun i ↦ ⟨(a i).toSubmodule, le_top, fun g _ _ hv ↦ (a i).apply_mem_toSubmodule g hv⟩,
      fun i j hij ↦ a.monotone hij⟩
  exact ⟨m, fun k hk ↦ Subrepresentation.toSubmodule_injective (congrArg Subtype.val (hm k hk))⟩

/-- **Separation by powers of almost every scalar.** Let `T` be a Noetherian domain and `ρ` a
representation of a group `Q` on a `T`-module `V`, generated as a representation by a finitely
generated submodule `S`: the translates of `S` span `V`. If a subgroup `K` of `Q` that acts
trivially on `V` has a central chain (`CentralChain`), then there is a nonzero `g : T` such that,
for every nonzero non-unit `f` coprime to `g`, multiplication by `f` is injective on `V` and every
vector divisible by all powers of `f` is killed by a nonzero element of `T`. -/
theorem exists_separating_of_centralChain [IsDomain T] [IsNoetherianRing T] (h : CentralChain n K)
    (hK : ∀ k ∈ K, ρ k = 1) {S : Submodule T V} (hS : S.FG)
    (hgen : ⨆ g : Q, S.map (ρ g) = ⊤) :
    ∃ g : T, g ≠ 0 ∧ ∀ f ≠ 0, IsCoprime f g → ¬ IsUnit f → (∀ v : V, f • v = 0 → v = 0) ∧
      ∀ v : V, (∀ k : ℕ, ∃ w, v = f ^ k • w) → ∃ t : T, t ≠ 0 ∧ t • v = 0 := by
  have hbase : Generic ρ K S := by
    intro B hB _
    have : Module.Finite T S := Module.Finite.iff_fg.mpr hS
    obtain ⟨g, hg₀, hg⟩ := exists_separating_of_finite (T := T) (S ⧸ B.comap S.subtype)
    refine ⟨g, hg₀, fun f hf₀ hf hfu ↦ ⟨fun c hc hfc ↦ ?_, fun c hc hk ↦ ?_⟩⟩
    · have h0 := (hg f hf₀ hf hfu).1 (Submodule.Quotient.mk ⟨c, hc⟩) (by
        rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero]
        exact hfc)
      exact (Submodule.Quotient.mk_eq_zero (B.comap S.subtype)).mp h0
    · obtain ⟨t, ht₀, ht⟩ := (hg f hf₀ hf hfu).2 (Submodule.Quotient.mk ⟨c, hc⟩) fun k ↦ by
        obtain ⟨d, hd, hcd⟩ := hk k
        refine ⟨Submodule.Quotient.mk ⟨d, hd⟩, ?_⟩
        rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.eq]
        exact hcd
      rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero] at ht
      exact ⟨t, ht₀, ht⟩
  have hgeneric := generic_iSup_map h (stable_of_trivial hK S) (acc_of_fg hS) hbase
  rw [hgen] at hgeneric
  obtain ⟨g, hg₀, hg⟩ := hgeneric ⊥ bot_le fun g _ v hv ↦ by
    rw [(Submodule.mem_bot T).mp hv, map_zero]
    exact zero_mem _
  refine ⟨g, hg₀, fun f hf₀ hf hfu ↦ ⟨fun v hv ↦ ?_, fun v hv ↦ ?_⟩⟩
  · exact (Submodule.mem_bot T).mp ((hg f hf₀ hf hfu).1 v trivial ((Submodule.mem_bot T).mpr hv))
  · obtain ⟨t, ht₀, ht⟩ := (hg f hf₀ hf hfu).2 v trivial fun k ↦ by
      obtain ⟨w, hw⟩ := hv k
      exact ⟨w, trivial, (Submodule.mem_bot T).mpr (sub_eq_zero.mpr hw)⟩
    exact ⟨t, ht₀, (Submodule.mem_bot T).mp ht⟩

end MathlibExt.RepresentationTheory
