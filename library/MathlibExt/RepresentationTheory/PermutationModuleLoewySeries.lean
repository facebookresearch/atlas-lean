/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.CharP.Defs
public import Mathlib.Algebra.Module.Pi
public import Mathlib.GroupTheory.PGroup
public import Mathlib.LinearAlgebra.Span.Defs
import Mathlib.Algebra.CharP.Algebra
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.GroupTheory.Nilpotent
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.LinearAlgebra.Matrix.Dual
import Mathlib.Tactic.Ring

/-!
# Loewy series of transitive permutation modules of finite `p`-groups

For a finite `p`-group `G` acting transitively on a finite set `Ω` and a field `F` of
characteristic `p`, the radical series and the socle series of the permutation module `FΩ` coincide:
`permutationModuleLoewySeriesCoincide_holds`. This answers Kourovka Problem 8.49 affirmatively.

`FΩ` is realized as `Ω → F` with `g` acting by `(g · m)(ω) = m(g⁻¹ ω)`. For a finite `p`-group in
characteristic `p` the Jacobson radical `J` of `FG` is the augmentation ideal, spanned by the
elements `g - 1`, and for modules over the Artinian ring `FG` the radical of a module `M` is `J M`
and its socle is the annihilator of `J` in `M`. So the descending Loewy series is `Jᵏ FΩ`
(`radicalLayer`) and the ascending one is the annihilators of `Jᵏ` (`socleLayer`). They coincide
when, for the Loewy length `L`, `Jᵏ FΩ = soc^{L - k}(FΩ)` for every `k ≤ L`.

Source: E. I. Khukhro and V. D. Mazurov (eds.), Unsolved Problems in Group Theory: The Kourovka
Notebook, 21st issue (2026), Archive of Solved Problems, Problem 8.49 (P. M. Neumann) (not read;
unverified). UnsolvedMath record UM-00700499 (`KOU-8.49`), dataset ulamai/UnsolvedMath v1.8.0,
CC BY 4.0. The proof is derived here.
-/

namespace MathlibExt.Algebra.PermutationModuleLoewySeriesKourovka8Problem49Wanted

@[expose] public section

/-- The permutation module `FΩ`, realized as `Ω → F`, with `g` acting by `(g · m)(ω) = m(g⁻¹ ω)`. -/
def permAct {G Ω F : Type*} [Group G] [MulAction G Ω] (g : G) (m : Ω → F) : Ω → F :=
  fun ω => m (g⁻¹ • ω)

/-- The radical series `Jᵏ · FΩ`, where `J` is the augmentation ideal of `FG`, spanned by the
elements `g - 1`: `J⁰ · FΩ = FΩ` and `Jᵏ⁺¹ · FΩ` is spanned by the `g · m - m`, `m ∈ Jᵏ · FΩ`. -/
def radicalLayer (G Ω F : Type*) [Group G] [MulAction G Ω] [Field F] : ℕ → Submodule F (Ω → F)
  | 0 => ⊤
  | k + 1 => Submodule.span F {v | ∃ g : G, ∃ m ∈ radicalLayer G Ω F k, v = permAct g m - m}

/-- The socle series: the elements of `FΩ` annihilated by `Jᵏ`; `soc⁰ = 0` and `m ∈ socᵏ⁺¹`
exactly when `g · m - m ∈ socᵏ` for every `g`. -/
def socleLayer (G Ω F : Type*) [Group G] [MulAction G Ω] [Field F] : ℕ → Submodule F (Ω → F)
  | 0 => ⊥
  | k + 1 =>
    { carrier := {m | ∀ g : G, permAct g m - m ∈ socleLayer G Ω F k}
      add_mem' := fun {a b} ha hb g => by
        have := (socleLayer G Ω F k).add_mem (ha g) (hb g)
        convert this using 1
        funext ω
        simp [permAct]
        ring
      zero_mem' := fun g => by
        convert (socleLayer G Ω F k).zero_mem using 1
        funext ω
        simp [permAct]
      smul_mem' := fun c m hm g => by
        convert (socleLayer G Ω F k).smul_mem c (hm g) using 1
        funext ω
        simp [permAct]
        ring }

/-- Kourovka 8.49 (P. M. Neumann): for a finite `p`-group `G` acting transitively on a finite set
`Ω` and a field `F` of characteristic `p`, the radical (descending Loewy) series and the socle
(ascending Loewy) series of the permutation module `FΩ` coincide: for the Loewy length `L`,
`Jᵏ · FΩ = soc^{L - k}(FΩ)` for every `k ≤ L`. -/
def permutationModuleLoewySeriesCoincide : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (G : Type) [Group G] [Finite G], IsPGroup p G →
    ∀ (Ω : Type) [MulAction G Ω] [Finite Ω], MulAction.IsPretransitive G Ω →
    ∀ (F : Type) [Field F] [CharP F p], ∃ L : ℕ, radicalLayer G Ω F L = ⊥ ∧
      ∀ k ≤ L, radicalLayer G Ω F k = socleLayer G Ω F (L - k)

end

open Module

/-! ### The socle series -/

section Socle

variable {G Ω F : Type*} [Group G] [MulAction G Ω] [Field F]

private lemma socleLayer_zero : socleLayer G Ω F 0 = ⊥ := rfl

private lemma mem_socleLayer_zero {m : Ω → F} : m ∈ socleLayer G Ω F 0 ↔ m = 0 := Iff.rfl

private lemma socleLayer_mono : Monotone (socleLayer G Ω F) :=
  monotone_nat_of_le_succ fun n => n.rec bot_le fun _ ih _ hm g => ih (hm g)

private lemma natCast_mem_socleLayer (n : ℕ) : (n : Ω → F) ∈ socleLayer G Ω F 1 := fun g => by
  rw [mem_socleLayer_zero]
  ext ω
  simp [permAct]

-- The socle series is multiplicative for the pointwise product of functions.
private lemma mul_mem_socleLayer {i j : ℕ} {a b : Ω → F} (ha : a ∈ socleLayer G Ω F i)
    (hb : b ∈ socleLayer G Ω F (j + 1)) : a * b ∈ socleLayer G Ω F (i + j) := by
  induction i generalizing a b j with
  | zero => simp [mem_socleLayer_zero.mp ha]
  | succ i ihi =>
    have key (b : Ω → F) (g : G) : permAct g (a * b) - a * b =
        (permAct g a - a) * permAct g b + a * (permAct g b - b) := by
      ext ω
      simp only [permAct, Pi.sub_apply, Pi.mul_apply, Pi.add_apply]
      ring
    rw [Nat.add_right_comm]
    induction j generalizing b with
    | zero =>
      intro g
      have hg := mem_socleLayer_zero.mp (hb g)
      rw [key, hg, mul_zero, add_zero, sub_eq_zero.mp hg]
      exact ihi (ha g) hb
    | succ j ihj =>
      intro g
      rw [key]
      refine add_mem (ihi (ha g) ?_) (ihj (hb g))
      simpa using add_mem (socleLayer_mono (Nat.le_succ _) (hb g)) hb

end Socle

/-! ### Functions on the group, invariant under right multiplication by a subgroup -/

section Regular

variable {G F : Type*} [Group G] [Field F]

/-- The functions on `G` invariant under right multiplication by the subgroup `H`. -/
private def rightInvariant (F : Type*) [Field F] (H : Subgroup G) : Submodule F (G → F) where
  carrier := {m | ∀ x, ∀ h ∈ H, m (x * h) = m x}
  add_mem' ha hb x h hh := by simp [ha x h hh, hb x h hh]
  zero_mem' _ _ _ := rfl
  smul_mem' c m hm x h hh := by simp [hm x h hh]

/-- The difference operator `m ↦ (x ↦ m (x z) - m x)`. -/
private def rightDiff (F : Type*) [Field F] (z : G) : Module.End F (G → F) :=
  LinearMap.funLeft F F (· * z) - 1

variable {H : Subgroup G} {z : G} {m : G → F}

private lemma rightDiff_apply (x : G) : rightDiff F z m x = m (x * z) - m x := rfl

private lemma permAct_rightDiff (g : G) :
    permAct g (rightDiff F z m) - rightDiff F z m = rightDiff F z (permAct g m - m) := by
  ext x
  simp only [permAct, rightDiff_apply, Pi.sub_apply, smul_eq_mul, mul_assoc]
  ring

private lemma natCast_mem_rightInvariant (n : ℕ) : (n : G → F) ∈ rightInvariant F H :=
  fun _ _ _ => rfl

private lemma mul_mem_rightInvariant {a b : G → F} (ha : a ∈ rightInvariant F H)
    (hb : b ∈ rightInvariant F H) : a * b ∈ rightInvariant F H := fun x h hh => by
  rw [Pi.mul_apply, Pi.mul_apply, ha x h hh, hb x h hh]

private lemma permAct_sub_mem_rightInvariant (hm : m ∈ rightInvariant F H) (g : G) :
    permAct g m - m ∈ rightInvariant F H := by
  refine sub_mem (fun x h hh => ?_) hm
  simp only [permAct, smul_eq_mul, ← mul_assoc]
  exact hm _ h hh

private lemma rightDiff_mem_rightInvariant (hz : z ∈ Subgroup.normalizer (H : Set G))
    (hm : m ∈ rightInvariant F H) : rightDiff F z m ∈ rightInvariant F H := fun x h hh => by
  have h1 : x * h * z = x * z * (z⁻¹ * h * z) := by group
  rw [rightDiff_apply, rightDiff_apply, hm x h hh, h1,
    hm _ _ ((Subgroup.mem_normalizer_iff''.mp hz h).mp hh)]

private lemma rightInvariant_sup_zpowers :
    rightInvariant F (H ⊔ Subgroup.zpowers z) = rightInvariant F H ⊓ (rightDiff F z).ker := by
  ext m
  let K : Subgroup G :=
    { carrier := {h | ∀ x, m (x * h) = m x}
      mul_mem' := fun {a b} ha hb x => by rw [← mul_assoc, hb, ha]
      one_mem' := fun x => by rw [mul_one]
      inv_mem' := fun {a} ha x => by rw [← ha (x * a⁻¹), inv_mul_cancel_right] }
  have h1 (H' : Subgroup G) : m ∈ rightInvariant F H' ↔ H' ≤ K :=
    ⟨fun h x hx g => h g x hx, fun h g x hx => h hx g⟩
  have h2 : m ∈ (rightDiff F z).ker ↔ z ∈ K := by
    rw [LinearMap.mem_ker, funext_iff]
    exact forall_congr' fun x => sub_eq_zero
  rw [Submodule.mem_inf, h1, h1, h2, sup_le_iff, Subgroup.zpowers_le]

private lemma rightInvariant_le_ker_pow (p : ℕ) [Fact p.Prime] [CharP F p] (hzp : z ^ p ∈ H) :
    rightInvariant F H ≤ (rightDiff F z ^ p).ker := fun m hm => by
  have h1 (n : ℕ) : LinearMap.funLeft F F (· * z) ^ n = LinearMap.funLeft F F (· * z ^ n) := by
    induction n with
    | zero => ext; simp [LinearMap.funLeft]
    | succ n ih =>
      ext m x
      simp [pow_succ', ih, LinearMap.funLeft_apply, mul_assoc]
  have : CharP (Module.End F (G → F)) p :=
    charP_of_injective_algebraMap (FaithfulSMul.algebraMap_injective F _) p
  rw [LinearMap.mem_ker, rightDiff, sub_pow_char_of_commute _ (Commute.one_right _), h1, one_pow]
  ext x
  simpa [LinearMap.funLeft_apply, sub_eq_zero] using hm x _ hzp

/-! ### Adjoining one element of the normalizer -/

variable {c L : ℕ}

private lemma rightDiff_mem_socleLayer
    (hc : rightInvariant F H ⊓ socleLayer G G F c ≤ (rightDiff F z).ker) {n : ℕ}
    (hm : m ∈ rightInvariant F H) (hmn : m ∈ socleLayer G G F n) :
    rightDiff F z m ∈ socleLayer G G F (n - c) := by
  induction n generalizing m with
  | zero => simp [mem_socleLayer_zero.mp hmn]
  | succ n ih =>
    by_cases h : n + 1 ≤ c
    · rw [LinearMap.mem_ker.mp (hc ⟨hm, socleLayer_mono h hmn⟩)]
      exact zero_mem _
    · rw [show n + 1 - c = n - c + 1 by omega]
      intro g
      rw [permAct_rightDiff]
      exact ih (permAct_sub_mem_rightInvariant hm g) (hmn g)

private lemma rightDiff_pow_mem (hz : z ∈ Subgroup.normalizer (H : Set G))
    (hc : rightInvariant F H ⊓ socleLayer G G F c ≤ (rightDiff F z).ker) {n : ℕ}
    (hm : m ∈ rightInvariant F H ⊓ socleLayer G G F n) (i : ℕ) :
    (rightDiff F z ^ i) m ∈ rightInvariant F H ⊓ socleLayer G G F (n - i * c) := by
  induction i with
  | zero => simpa using hm
  | succ i ih =>
    rw [pow_succ', mul_apply_eq_comp, add_mul, one_mul, ← Nat.sub_sub]
    exact ⟨rightDiff_mem_rightInvariant hz ih.1, rightDiff_mem_socleLayer hc ih.1 ih.2⟩

private lemma mem_socleLayer_of_rightDiff
    (hL : rightInvariant F H ⊓ (rightDiff F z).ker ≤ socleLayer G G F L) {n : ℕ}
    (hm : m ∈ rightInvariant F H) (hn : rightDiff F z m ∈ socleLayer G G F n) :
    m ∈ socleLayer G G F (n + L) := by
  induction n generalizing m with
  | zero => simpa using hL ⟨hm, hn⟩
  | succ n ih =>
    rw [Nat.add_right_comm]
    refine fun g => ih (permAct_sub_mem_rightInvariant hm g) ?_
    rw [← permAct_rightDiff]
    exact hn g

private lemma mem_socleLayer_of_rightDiff_pow (hz : z ∈ Subgroup.normalizer (H : Set G))
    (hL : rightInvariant F H ⊓ (rightDiff F z).ker ≤ socleLayer G G F L) {i : ℕ}
    (hm : m ∈ rightInvariant F H) (hi : (rightDiff F z ^ i) m = 0) :
    m ∈ socleLayer G G F (i * L) := by
  induction i generalizing m with
  | zero => simpa [mem_socleLayer_zero] using hi
  | succ i ih =>
    rw [add_mul, one_mul]
    exact mem_socleLayer_of_rightDiff hL hm (ih (rightDiff_mem_rightInvariant hz hm) hi)

-- The first socle layer on which right multiplication by `z` is not the identity contains a
-- function `f` with `f (x z) = f x + 1`.
private lemma exists_coordinate (hzH : z ∉ H) {n : ℕ}
    (hn : rightInvariant F H ≤ socleLayer G G F n) :
    ∃ c, rightInvariant F H ⊓ socleLayer G G F c ≤ (rightDiff F z).ker ∧
      ∃ f ∈ rightInvariant F H ⊓ socleLayer G G F (c + 1), ∀ x, f (x * z) = f x + 1 := by
  classical
  have hP : ∃ n, ¬ rightInvariant F H ⊓ socleLayer G G F n ≤ (rightDiff F z).ker := by
    refine ⟨n, fun h => ?_⟩
    have h1 : (fun x => if x ∈ H then (1 : F) else 0) ∈ rightInvariant F H := fun x h hh => by
      simp only [H.mul_mem_cancel_right hh]
    simpa [rightDiff_apply, hzH, H.one_mem] using congrFun (LinearMap.mem_ker.mp (h ⟨h1, hn h1⟩)) 1
  obtain ⟨c, hcP⟩ : ∃ c, Nat.find hP = c + 1 := by
    refine Nat.exists_eq_succ_of_ne_zero fun h0 => (h0 ▸ Nat.find_spec hP) fun m hm => ?_
    rw [mem_socleLayer_zero.mp hm.2]
    exact zero_mem _
  have hc := not_not.mp (Nat.find_min hP (m := c) (by omega))
  obtain ⟨m, hm, hne⟩ := Set.not_subset.mp (hcP ▸ Nat.find_spec hP)
  have hconst (x : G) : rightDiff F z m x = rightDiff F z m 1 := by
    have h1 := congrFun (LinearMap.mem_ker.mp
      (hc ⟨permAct_sub_mem_rightInvariant hm.1 x⁻¹, hm.2 x⁻¹⟩)) 1
    rw [← permAct_rightDiff] at h1
    simpa [permAct, sub_eq_zero] using h1
  have h0 : rightDiff F z m 1 ≠ 0 := fun h => hne (funext fun x => (hconst x).trans h)
  refine ⟨c, hc, (rightDiff F z m 1)⁻¹ • m, Submodule.smul_mem _ _ hm, fun x => ?_⟩
  have h1 : m (x * z) = m x + rightDiff F z m 1 := by rw [← hconst x, rightDiff_apply]; ring
  rw [Pi.smul_apply, Pi.smul_apply, h1, smul_add, smul_eq_mul _ (rightDiff F z m 1),
    inv_mul_cancel₀ h0]

/-- The falling factorial `f (f - 1) ⋯ (f - i + 1)` of a function `f`. -/
private def falling (f : G → F) : ℕ → G → F
  | 0 => 1
  | i + 1 => falling f i * (f - (i : G → F))

private lemma falling_mem {f : G → F} (hf : f ∈ rightInvariant F H ⊓ socleLayer G G F (c + 1))
    (i : ℕ) : falling f i ∈ rightInvariant F H ⊓ socleLayer G G F (i * c + 1) := by
  induction i with
  | zero =>
    have h1 := natCast_mem_socleLayer (G := G) (Ω := G) (F := F) 1
    rw [Nat.cast_one] at h1
    rw [zero_mul]
    exact ⟨fun _ _ _ => rfl, h1⟩
  | succ i ih =>
    rw [add_mul, one_mul, Nat.add_right_comm]
    exact ⟨mul_mem_rightInvariant ih.1 (sub_mem hf.1 (natCast_mem_rightInvariant i)),
      mul_mem_socleLayer ih.2 (sub_mem hf.2
        (socleLayer_mono (Nat.le_add_left 1 c) (natCast_mem_socleLayer i)))⟩

private lemma falling_apply_mul {f : G → F} (hfz : ∀ x, f (x * z) = f x + 1) (i : ℕ) (x : G) :
    falling f (i + 1) (x * z) = (f x + 1) * falling f i x := by
  induction i with
  | zero => simp [falling, hfz]
  | succ i ih =>
    rw [falling, Pi.mul_apply, ih, falling]
    simp only [Pi.mul_apply, Pi.sub_apply, Pi.natCast_apply, hfz]
    push_cast
    ring

private lemma rightDiff_pow_falling_mul {f u : G → F} (hfz : ∀ x, f (x * z) = f x + 1)
    (hu : rightDiff F z u = 0) (i : ℕ) :
    (rightDiff F z ^ i) (falling f i * u) = (i.factorial : F) • u := by
  induction i with
  | zero => simp [falling]
  | succ i ih =>
    have h1 : rightDiff F z (falling f (i + 1) * u) = ((i + 1 : ℕ) : F) • (falling f i * u) := by
      ext x
      have hux : u (x * z) = u x := sub_eq_zero.mp (congrFun hu x)
      rw [rightDiff_apply, Pi.mul_apply, Pi.mul_apply, falling_apply_mul hfz, hux, falling]
      simp only [Pi.mul_apply, Pi.sub_apply, Pi.natCast_apply, Pi.smul_apply, smul_eq_mul]
      push_cast
      ring
    rw [pow_succ, mul_apply_eq_comp, h1, map_smul, ih, smul_smul, ← Nat.cast_mul,
      Nat.factorial_succ]

section Coordinate

variable {p : ℕ} [Fact p.Prime] [CharP F p] {f : G → F}
  (hz : z ∈ Subgroup.normalizer (H : Set G))
  (hc : rightInvariant F H ⊓ socleLayer G G F c ≤ (rightDiff F z).ker)
  (hf : f ∈ rightInvariant F H ⊓ socleLayer G G F (c + 1)) (hfz : ∀ x, f (x * z) = f x + 1)

include hz hc hf hfz

private lemma map_rightDiff_pow (n : ℕ) {i : ℕ} (hi : i < p) :
    (rightInvariant F H ⊓ socleLayer G G F n ⊓ (rightDiff F z ^ (i + 1)).ker).map
        (rightDiff F z ^ i) =
      rightInvariant F (H ⊔ Subgroup.zpowers z) ⊓ socleLayer G G F (n - i * c) := by
  rw [rightInvariant_sup_zpowers]
  apply le_antisymm
  · rintro _ ⟨m, ⟨hm, hk⟩, rfl⟩
    have h1 := rightDiff_pow_mem hz hc hm i
    have h2 : rightDiff F z ((rightDiff F z ^ i) m) = 0 := by
      rw [← mul_apply_eq_comp, ← pow_succ']
      exact hk
    exact ⟨⟨h1.1, h2⟩, h1.2⟩
  · rintro u ⟨⟨hu, hk : rightDiff F z u = 0⟩, hn : u ∈ socleLayer G G F (n - i * c)⟩
    rcases hj : n - i * c with _ | j
    · rw [hj, mem_socleLayer_zero] at hn
      exact hn ▸ zero_mem _
    · rw [hj] at hn
      have h0 : (i.factorial : F) ≠ 0 := by
        rw [Ne, CharP.cast_eq_zero_iff F p, (Fact.out : p.Prime).dvd_factorial]
        omega
      have h1 : (rightDiff F z ^ i) ((i.factorial : F)⁻¹ • (falling f i * u)) = u := by
        rw [map_smul, rightDiff_pow_falling_mul hfz hk, smul_smul, inv_mul_cancel₀ h0, one_smul]
      have h2 := falling_mem hf i
      have h3 := mul_mem_socleLayer h2.2 hn
      rw [show i * c + 1 + j = n by omega] at h3
      refine ⟨_, ⟨Submodule.smul_mem _ _ ⟨mul_mem_rightInvariant h2.1 hu, h3⟩, ?_⟩, h1⟩
      change (rightDiff F z ^ (i + 1)) _ = 0
      rw [pow_succ', mul_apply_eq_comp, h1, hk]

private lemma finrank_inf_ker_pow [Finite G] (n : ℕ) {i : ℕ} (hi : i ≤ p) :
    finrank F ↥(rightInvariant F H ⊓ socleLayer G G F n ⊓ (rightDiff F z ^ i).ker) =
      ∑ j ∈ Finset.range i,
        finrank F ↥(rightInvariant F (H ⊔ Subgroup.zpowers z) ⊓ socleLayer G G F (n - j * c)) := by
  induction i with
  | zero =>
    have h1 : (rightDiff F z ^ 0).ker = ⊥ := LinearMap.ker_id
    rw [h1, inf_bot_eq, finrank_bot, Finset.sum_range_zero]
  | succ i ih =>
    have h1 : (rightDiff F z ^ i).ker ≤ (rightDiff F z ^ (i + 1)).ker := by
      rw [pow_succ']
      exact LinearMap.ker_le_ker_comp _ _
    have h2 := LinearMap.rank_map_add_rank_inf_ker (rightDiff F z ^ i)
      (rightInvariant F H ⊓ socleLayer G G F n ⊓ (rightDiff F z ^ (i + 1)).ker)
    rw [map_rightDiff_pow hz hc hf hfz n hi, inf_assoc _ _ (rightDiff F z ^ i).ker,
      inf_eq_right.mpr h1] at h2
    simp only [← finrank_eq_rank] at h2
    rw [add_comm] at h2
    rw [Finset.sum_range_succ, ← ih (by omega)]
    exact_mod_cast h2.symm

end Coordinate

/-- The dimensions of the socle layers `n` and `L - n` of the functions invariant under `H` add up
to the dimension of the space of all these functions. -/
private def IsSymmetric (F : Type*) [Field F] (H : Subgroup G) (L : ℕ) : Prop :=
  ∀ n, finrank F ↥(rightInvariant F H ⊓ socleLayer G G F n) +
    finrank F ↥(rightInvariant F H ⊓ socleLayer G G F (L - n)) = finrank F (rightInvariant F H)

private lemma IsSymmetric.finrank_eq (h : IsSymmetric F H L) {n : ℕ} (hn : L ≤ n) :
    finrank F ↥(rightInvariant F H ⊓ socleLayer G G F n) = finrank F (rightInvariant F H) := by
  have h1 := h n
  rwa [Nat.sub_eq_zero_of_le hn, socleLayer_zero, inf_bot_eq, finrank_bot, add_zero] at h1

private lemma IsSymmetric.le [Finite G] (h : IsSymmetric F H L) :
    rightInvariant F H ≤ socleLayer G G F L :=
  inf_eq_left.mp (Submodule.eq_of_le_of_finrank_eq inf_le_left (h.finrank_eq le_rfl))

private lemma isSymmetric_top : IsSymmetric F (⊤ : Subgroup G) 1 := by
  have h1 {n : ℕ} (hn : 1 ≤ n) : rightInvariant F (⊤ : Subgroup G) ≤ socleLayer G G F n := by
    refine fun m hm => socleLayer_mono hn fun g => ?_
    rw [mem_socleLayer_zero]
    ext x
    simpa [permAct, sub_eq_zero, mul_assoc] using hm x (x⁻¹ * g⁻¹ * x) trivial
  rintro (_ | n)
  · rw [socleLayer_zero, inf_bot_eq, finrank_bot, zero_add, inf_eq_left.mpr (h1 le_rfl)]
  · rw [Nat.sub_eq_zero_of_le (Nat.le_add_left 1 n), socleLayer_zero, inf_bot_eq, finrank_bot,
      add_zero, inf_eq_left.mpr (h1 (Nat.le_add_left 1 n))]

private lemma IsSymmetric.of_sup [Finite G] {p : ℕ} [Fact p.Prime] [CharP F p]
    (hz : z ∈ Subgroup.normalizer (H : Set G)) (hzH : z ∉ H) (hzp : z ^ p ∈ H)
    (h : IsSymmetric F (H ⊔ Subgroup.zpowers z) L) : ∃ L', IsSymmetric F H L' := by
  have hker := rightInvariant_le_ker_pow (F := F) p hzp
  have hL : rightInvariant F H ≤ socleLayer G G F (p * L) := fun m hm =>
    mem_socleLayer_of_rightDiff_pow hz (rightInvariant_sup_zpowers.ge.trans h.le) hm (hker hm)
  obtain ⟨c, hc, f, hf, hfz⟩ := exists_coordinate hzH hL
  have key (n : ℕ) : finrank F ↥(rightInvariant F H ⊓ socleLayer G G F n) =
      ∑ j ∈ Finset.range p, finrank F
        ↥(rightInvariant F (H ⊔ Subgroup.zpowers z) ⊓ socleLayer G G F (n - j * c)) := by
    rw [← finrank_inf_ker_pow hz hc hf hfz n le_rfl, inf_eq_left.mpr (inf_le_left.trans hker)]
  have hd : finrank F (rightInvariant F H) =
      ∑ _j ∈ Finset.range p, finrank F (rightInvariant F (H ⊔ Subgroup.zpowers z)) := by
    rw [← inf_eq_left.mpr (hL.trans (socleLayer_mono (Nat.le_add_right _ (p * c)))), key]
    refine Finset.sum_congr rfl fun j hj => h.finrank_eq ?_
    have h1 : j * c ≤ p * c := Nat.mul_le_mul_right c (Finset.mem_range.mp hj).le
    have h2 : L ≤ p * L := Nat.le_mul_of_pos_left L (Fact.out : p.Prime).pos
    omega
  refine ⟨L + (p - 1) * c, fun n => ?_⟩
  rw [key, key, ← Finset.sum_range_reflect _ p, ← Finset.sum_add_distrib, hd]
  refine Finset.sum_congr rfl fun j hj => ?_
  have h1 : (p - 1 - j) * c + j * c = (p - 1) * c := by
    rw [← add_mul, Nat.sub_add_cancel (Nat.le_sub_one_of_lt (Finset.mem_range.mp hj))]
  rcases le_total n ((p - 1 - j) * c) with hn | hn
  · rw [Nat.sub_eq_zero_of_le hn, socleLayer_zero, inf_bot_eq, finrank_bot, zero_add,
      h.finrank_eq (by omega)]
  · rw [show L + (p - 1) * c - n - j * c = L - (n - (p - 1 - j) * c) by omega]
    exact h _

-- In a finite `p`-group, each proper subgroup `H` is normalized by some `z ∉ H` with `z ^ p ∈ H`.
private lemma exists_mem_normalizer [Finite G] {p : ℕ} [Fact p.Prime] (hG : IsPGroup p G)
    (hH : H ≠ ⊤) : ∃ z ∈ Subgroup.normalizer (H : Set G), z ∉ H ∧ z ^ p ∈ H := by
  classical
  have := hG.isNilpotent
  obtain ⟨y, hy, hyH⟩ := IsConcreteLE.exists_of_lt
    (Group.normalizerCondition_of_isNilpotent H (lt_top_iff_ne_top.mpr hH))
  have hP : ∃ k, y ^ p ^ k ∈ H := (hG y).imp fun k hk => by rw [hk]; exact H.one_mem
  obtain ⟨k, hk⟩ : ∃ k, Nat.find hP = k + 1 := by
    refine Nat.exists_eq_succ_of_ne_zero fun h0 => hyH ?_
    have h1 := Nat.find_spec hP
    rwa [h0, pow_zero, pow_one] at h1
  refine ⟨y ^ p ^ k, pow_mem hy _, Nat.find_min hP (by omega), ?_⟩
  rw [← pow_mul, ← pow_succ, ← hk]
  exact Nat.find_spec hP

private lemma exists_isSymmetric [Finite G] {p : ℕ} [Fact p.Prime] [CharP F p] (hG : IsPGroup p G)
    (H : Subgroup G) : ∃ L, IsSymmetric F H L := by
  induction H using WellFoundedGT.induction with
  | ind H ih =>
    by_cases hH : H = ⊤
    · exact ⟨1, hH ▸ isSymmetric_top⟩
    · obtain ⟨z, hz, hzH, hzp⟩ := exists_mem_normalizer hG hH
      obtain ⟨L, hL⟩ := ih (H ⊔ Subgroup.zpowers z) (left_lt_sup.mpr fun h =>
        hzH (h (Subgroup.mem_zpowers z)))
      exact hL.of_sup hz hzH hzp

end Regular

/-! ### Transitive permutation modules -/

section Transitive

variable {G Ω F : Type*} [Group G] [MulAction G Ω] [Field F]

/-- The pullback of functions on `Ω` to `G` along the orbit map `x ↦ x • ω₀`. -/
private def orbitPullback (G F : Type*) {Ω : Type*} [Group G] [MulAction G Ω] [Field F] (ω₀ : Ω) :
    (Ω → F) →ₗ[F] (G → F) := LinearMap.funLeft F F (· • ω₀)

private lemma orbitPullback_injective [MulAction.IsPretransitive G Ω] (ω₀ : Ω) :
    Function.Injective (orbitPullback G F ω₀) :=
  LinearMap.funLeft_injective_of_surjective F F _ (MulAction.surjective_smul G ω₀)

private lemma range_orbitPullback [MulAction.IsPretransitive G Ω] (ω₀ : Ω) :
    (orbitPullback G F ω₀).range = rightInvariant F (MulAction.stabilizer G ω₀) := by
  have hs := MulAction.surjective_smul G ω₀
  refine le_antisymm ?_ fun u hu => ⟨fun ω => u (Function.surjInv hs ω), ?_⟩
  · rintro _ ⟨m, rfl⟩ x h hh
    have h1 : (x * h) • ω₀ = x • ω₀ := by rw [mul_smul, MulAction.mem_stabilizer_iff.mp hh]
    exact congrArg m h1
  · ext x
    have h1 : Function.surjInv hs (x • ω₀) • ω₀ = x • ω₀ := Function.surjInv_eq hs _
    have h2 := hu x (x⁻¹ * Function.surjInv hs (x • ω₀)) (by
      rw [MulAction.mem_stabilizer_iff, mul_smul, h1, inv_smul_smul])
    rwa [mul_inv_cancel_left] at h2

private lemma comap_orbitPullback [MulAction.IsPretransitive G Ω] (ω₀ : Ω) (n : ℕ) :
    (socleLayer G G F n).comap (orbitPullback G F ω₀) = socleLayer G Ω F n := by
  induction n with
  | zero => exact LinearMap.ker_eq_bot.mpr (orbitPullback_injective ω₀)
  | succ n ih =>
    ext m
    refine forall_congr' fun g => ?_
    have h1 : permAct g (orbitPullback G F ω₀ m) = orbitPullback G F ω₀ (permAct g m) := by
      ext x
      simp [orbitPullback, permAct, LinearMap.funLeft_apply, mul_smul]
    rw [← ih, Submodule.mem_comap, map_sub, h1]

private lemma finrank_socleLayer [MulAction.IsPretransitive G Ω] (ω₀ : Ω) (n : ℕ) :
    finrank F (socleLayer G Ω F n) =
      finrank F ↥(rightInvariant F (MulAction.stabilizer G ω₀) ⊓ socleLayer G G F n) := by
  rw [← range_orbitPullback, ← Submodule.map_comap_eq, comap_orbitPullback]
  exact (Submodule.equivMapOfInjective _ (orbitPullback_injective ω₀) _).finrank_eq

-- The socle series is the annihilator of the radical series for the dot product.
private lemma mem_socleLayer_iff [Fintype Ω] {n : ℕ} {m : Ω → F} :
    m ∈ socleLayer G Ω F n ↔ ∀ r ∈ radicalLayer G Ω F n, m ⬝ᵥ r = 0 := by
  induction n generalizing m with
  | zero => simpa [radicalLayer, mem_socleLayer_zero] using dotProduct_eq_zero_iff.symm
  | succ n ih =>
    have key (g : G) (r : Ω → F) : (permAct g m - m) ⬝ᵥ r = m ⬝ᵥ (permAct g⁻¹ r - r) := by
      rw [sub_dotProduct, dotProduct_sub]
      congr 1
      exact Fintype.sum_equiv (MulAction.toPerm g⁻¹) _ _ fun ω => by simp [permAct]
    refine ⟨fun h r hr => ?_, fun h g => ih.mpr fun r hr => ?_⟩
    · induction hr using Submodule.span_induction with
      | mem v hv =>
        obtain ⟨g, r, hr, rfl⟩ := hv
        rw [← inv_inv g, ← key]
        exact ih.mp (h g⁻¹) r hr
      | zero => exact dotProduct_zero m
      | add v w _ _ hv hw => rw [dotProduct_add, hv, hw, add_zero]
      | smul a v _ hv => rw [dotProduct_smul, hv, smul_zero]
    · rw [key]
      exact h _ (Submodule.subset_span ⟨g⁻¹, r, hr, rfl⟩)

private lemma finrank_radicalLayer_add [Finite Ω] (n : ℕ) :
    finrank F (radicalLayer G Ω F n) + finrank F (socleLayer G Ω F n) = finrank F (Ω → F) := by
  classical
  have := Fintype.ofFinite Ω
  have h1 : ((radicalLayer G Ω F n).map
      (dotProductEquiv F Ω : (Ω → F) →ₗ[F] Dual F (Ω → F))).dualCoannihilator =
        socleLayer G Ω F n := by
    ext m
    rw [Submodule.mem_dualCoannihilator, mem_socleLayer_iff]
    refine ⟨fun h r hr => ?_, ?_⟩
    · exact (dotProduct_comm m r).trans (h _ (Submodule.mem_map_of_mem hr))
    · rintro h _ ⟨r, hr, rfl⟩
      exact (dotProduct_comm r m).trans (h r hr)
  rw [← h1, ← LinearEquiv.finrank_map_eq (dotProductEquiv F Ω) (radicalLayer G Ω F n)]
  exact Subspace.finrank_add_finrank_dualCoannihilator_eq _

private lemma radicalLayer_le_socleLayer {n k : ℕ} (h : radicalLayer G Ω F (n + k) = ⊥) :
    radicalLayer G Ω F n ≤ socleLayer G Ω F k := by
  induction k generalizing n with
  | zero => exact h.le
  | succ k ih =>
    exact fun m hm g => ih (n := n + 1) (by rwa [Nat.add_right_comm])
      (Submodule.subset_span ⟨g, m, hm, rfl⟩)

end Transitive

/--
**Alperin's theorem on Loewy series of transitive permutation modules.** Let `p` be a prime, `G` a
finite `p`-group acting transitively on a finite set `Ω`, and `F` a field of characteristic `p`.
Then the radical series and the socle series of the permutation module `FΩ` coincide: for some `L`,
`Jᴸ · FΩ = 0` and `Jᵏ · FΩ = soc^{L - k}(FΩ)` for every `k ≤ L`. This is the proposition
`permutationModuleLoewySeriesCoincide`, so Kourovka Problem 8.49 has a positive answer.

Source: E. I. Khukhro and V. D. Mazurov (eds.), Unsolved Problems in Group Theory: The Kourovka
Notebook, 21st issue (2026), Archive of Solved Problems, Problem 8.49 (P. M. Neumann) (not read;
unverified); resolution: J. L. Alperin, Loewy structure of permutation modules for p-groups, Quart.
J. Math. Oxford (2) 39 (1988), 129-133, main theorem as stated in the zbMATH review Zbl 0657.20004,
https://doi.org/10.1093/qmath/39.2.129 (not read; unverified).
-/
public theorem permutationModuleLoewySeriesCoincide_holds :
    permutationModuleLoewySeriesCoincide := by
  intro p _ G _ _ hG Ω _ _ _ F _ _
  rcases isEmpty_or_nonempty Ω with _ | ⟨⟨ω₀⟩⟩
  · exact ⟨0, Subsingleton.elim _ _, fun k _ => Subsingleton.elim _ _⟩
  obtain ⟨L, hL⟩ := exists_isSymmetric (F := F) hG (MulAction.stabilizer G ω₀)
  have key (n : ℕ) :
      finrank F (radicalLayer G Ω F n) = finrank F (socleLayer G Ω F (L - n)) := by
    have h1 := finrank_radicalLayer_add (G := G) (Ω := Ω) (F := F) n
    have h2 := hL n
    rw [← finrank_socleLayer, ← finrank_socleLayer, ← range_orbitPullback,
      LinearMap.finrank_range_of_inj (orbitPullback_injective ω₀)] at h2
    omega
  have hbot : radicalLayer G Ω F L = ⊥ := by
    rw [← Submodule.finrank_eq_zero, key, Nat.sub_self]
    exact finrank_bot F _
  exact ⟨L, hbot, fun k hk => Submodule.eq_of_le_of_finrank_eq
    (radicalLayer_le_socleLayer (by rwa [Nat.add_sub_cancel' hk])) (key k)⟩

end MathlibExt.Algebra.PermutationModuleLoewySeriesKourovka8Problem49Wanted
