/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.GroupTheory.Nilpotent
public import MathlibExt.GroupTheory.TorsionFreeUpperCentralQuotientKourovka2Problem15.Internal.Stage

import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Data.Set.Finite.List
import Mathlib.GroupTheory.FreeGroup.CyclicallyReduced
import MathlibExt.GroupTheory.FreeGroupHyperbolic

/-!
# The limit of the stages

This file constructs the first stage, for `Γ = F₂ × ℤ` acting on the free group `F₂` with its word
metric, and the limit of a sequence of stages. It proves `target_of_geoStep`: if, for some constants
with `D ≥ 2`, `C ≥ 10`, `ρ ≥ 1` and `n > 0`, every group with a central element admits the geometric
step, then there is a torsion-free group with a proper term of its upper central series that
contains all `e`-th powers, for some `e > 0`.
-/

@[expose] public section

open Subgroup

namespace MathlibExt.GroupTheory.PeriodicCentralQuotient.Internal

open SmallCancellation.Internal

variable {Γ : Type} [Group Γ]

/-- A torsion-free, non-commutative group whose `e`-th powers are central, for some `e > 0`, is an
example for the target, with the first term of the upper central series. -/
private theorem target_of_central (G : Type) [Group G] (e : ℕ) (he : 0 < e)
    (tf : ∀ g : G, g ≠ 1 → ¬ IsOfFinOrder g) (a b : G) (hab : a * b ≠ b * a)
    (hc : ∀ g : G, g ^ e ∈ center G) :
    ∃ (G : Type) (_ : Group G) (n : ℕ), (∀ g : G, g ≠ 1 → ¬ IsOfFinOrder g) ∧
      Subgroup.upperCentralSeries G n ≠ ⊤ ∧
      ∃ e : ℕ, 0 < e ∧ ∀ g : G, g ^ e ∈ Subgroup.upperCentralSeries G n := by
  refine ⟨G, inferInstance, 1, tf, ?_, e, he, fun g => ?_⟩
  · rw [Subgroup.upperCentralSeries_one]
    intro h
    have ha : a ∈ center G := h ▸ mem_top a
    exact hab ((mem_center_iff.mp ha b).symm)
  · rw [Subgroup.upperCentralSeries_one]; exact hc g

private theorem half_iter (m : ℕ) (f : ℕ → ℕ) (h : ∀ i, f (i + 1) ≤ (f i + 1) / 2)
    (h0 : f 0 ≤ m + 1) : ∀ i, f i ≤ (m - i) + 1 := by
  intro i
  induction i with
  | zero => simpa using h0
  | succ i ih => have := h i; omega

/-- If `z` is central, `n > 0`, and `Γ` has a first stage on the trivial subgroup such that the
commutator of two elements that do not commute moves the base point by at most `4`, then the uniform
step gives a torsion-free group as in the target. -/
private theorem target_of_step (z : Γ) (hz : ∀ g, z * g = g * z) (δ D ρ n C : ℕ) (hn : 0 < n)
    (S₀ : GSpace Γ δ) (x₀ : S₀.V) (h₀ : Stage z δ D ρ n C ⊥ S₀ x₀) (a b : Γ)
    (hab : a * b ≠ b * a) (ha : S₀.d x₀ (S₀.act (a * b * a⁻¹ * b⁻¹) x₀) ≤ 4)
    (step : Step z δ D ρ n C) :
    ∃ (G : Type) (_ : Group G) (n : ℕ), (∀ g : G, g ≠ 1 → ¬ IsOfFinOrder g) ∧
      Subgroup.upperCentralSeries G n ≠ ⊤ ∧
      ∃ e : ℕ, 0 < e ∧ ∀ g : G, g ^ e ∈ Subgroup.upperCentralSeries G n := by
  classical
  let T := {p : Subgroup Γ × (Σ S : GSpace Γ δ, S.V) // Stage z δ D ρ n C p.1 p.2.1 p.2.2}
  choose N' S' x' hs hle hhalf hkill hinj using step
  let nx : T → T := fun p => ⟨(N' _ _ _ p.2, ⟨S' _ _ _ p.2, x' _ _ _ p.2⟩), hs _ _ _ p.2⟩
  let s : ℕ → T := fun i => nx^[i] ⟨(⊥, ⟨S₀, x₀⟩), h₀⟩
  have ss : ∀ i, s (i + 1) = nx (s i) := fun i => Function.iterate_succ_apply' _ _ _
  let M : ℕ → Subgroup Γ := fun i => (s i).1.1
  let L : ℕ → Γ → ℕ := fun i g => (s i).1.2.1.d (s i).1.2.2 ((s i).1.2.1.act g (s i).1.2.2)
  have hM1 : ∀ i, M i ≤ M (i + 1) := by
    intro i; change _ ≤ (s (i + 1)).1.1; rw [ss]; exact hle _ _ _ (s i).2
  have hMm : Monotone M := monotone_nat_of_le_succ hM1
  have hL : ∀ i g, L (i + 1) g ≤ (L i g + 1) / 2 := by
    intro i g; change (s (i + 1)).1.2.1.d _ _ ≤ _; rw [ss]; exact hhalf _ _ _ (s i).2 g
  have hK : ∀ i g, L i g ≤ 1 → g ^ n ∈ M (i + 1) ⊔ zpowers z := by
    intro i g h; change _ ∈ (s (i + 1)).1.1 ⊔ _; rw [ss]; exact hkill _ _ _ (s i).2 g h
  have hI : ∀ i g, L i g ≤ 4 → g ∈ M (i + 1) → g ∈ M i := by
    intro i g h hg; change g ∈ (s (i + 1)).1.1 at hg; rw [ss] at hg
    exact hinj _ _ _ (s i).2 g h hg
  let U : Subgroup Γ := ⨆ i, M i
  have hU : ∀ g, g ∈ U ↔ ∃ i, g ∈ M i := fun g => mem_iSup_of_directed hMm.directed_le
  have hUn : U.Normal := ⟨fun g hg c => by
    obtain ⟨i, hi⟩ := (hU g).1 hg
    exact (hU _).2 ⟨i, (s i).2.normal.conj_mem g hi c⟩⟩
  have hc4 : ∀ i, L i (a * b * a⁻¹ * b⁻¹) ≤ 4 := by
    intro i
    induction i with
    | zero => exact ha
    | succ i ih => have := hL i (a * b * a⁻¹ * b⁻¹); omega
  have hcn : ∀ i, a * b * a⁻¹ * b⁻¹ ∉ M i := by
    intro i
    induction i with
    | zero =>
      intro h
      have h1 : a * b * a⁻¹ * b⁻¹ = 1 := h
      apply hab
      have := mul_inv_eq_one.mp h1
      exact mul_inv_eq_iff_eq_mul.mp this
    | succ i ih => exact fun h => ih (hI i _ (hc4 i) h)
  refine target_of_central (Γ ⧸ U) n hn ?_ (a : Γ ⧸ U) (b : Γ ⧸ U) ?_ ?_
  · intro g
    induction g using QuotientGroup.induction_on with
    | H g =>
      intro hg hfin
      obtain ⟨k, hk, hk1⟩ := isOfFinOrder_iff_pow_eq_one.mp hfin
      rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff] at hk1
      obtain ⟨i, hi⟩ := (hU _).1 hk1
      exact hg ((QuotientGroup.eq_one_iff g).2 ((hU _).2 ⟨i, (s i).2.isolated g k hk hi⟩))
  · intro h
    have h1 : ((a * b * a⁻¹ * b⁻¹ : Γ) : Γ ⧸ U) = 1 := by
      have : (a : Γ ⧸ U) * b * (a : Γ ⧸ U)⁻¹ * (b : Γ ⧸ U)⁻¹ = 1 := by rw [h]; group
      exact_mod_cast this
    obtain ⟨i, hi⟩ := (hU _).1 ((QuotientGroup.eq_one_iff _).1 h1)
    exact hcn i hi
  · intro g
    induction g using QuotientGroup.induction_on with
    | H g =>
      have hi : L (L 0 g) g ≤ 1 := by
        have := half_iter (L 0 g) (fun i => L i g) (fun i => hL i g) (Nat.le_succ _) (L 0 g)
        simpa using this
      have hmem := hK _ _ hi
      have hnorm : (M (L 0 g + 1)).Normal := (s (L 0 g + 1)).2.normal
      obtain ⟨u, hu, w, hw, huw⟩ := mem_sup_of_normal_left.1 hmem
      obtain ⟨m, rfl⟩ := mem_zpowers_iff.1 hw
      rw [mem_center_iff]
      intro x
      induction x using QuotientGroup.induction_on with
      | H x =>
        have hu1 : (u : Γ ⧸ U) = 1 := (QuotientGroup.eq_one_iff u).2 ((hU _).2 ⟨_, hu⟩)
        have hgn : (g : Γ ⧸ U) ^ n = ((z ^ m : Γ) : Γ ⧸ U) := by
          rw [← QuotientGroup.mk_pow, ← huw, QuotientGroup.mk_mul, hu1, one_mul]
        rw [hgn, ← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul]
        have : Commute z x := hz x
        exact congrArg _ (this.zpow_left m).eq.symm

section Base
open FreeGroup

private abbrev F2 := FreeGroup (Fin 2)

private abbrev G0 := F2 × Multiplicative ℤ

private def z0 : G0 := (1, Multiplicative.ofAdd 1)

/-- The free basis of `F₂`, as a generating family. -/
private abbrev P0 : Group.Generators F2 (Fin 2) := ⟨of, closure_range_of _⟩

/-- The word metric of `F₂`. -/
private noncomputable def d0 (x y : F2) : ℕ := P0.wordLength (x⁻¹ * y)

/-- `F₂ × ℤ` acts on `F₂` through `F₂`. -/
private def act0 (g : G0) (x : F2) : F2 := g.1 * x

private theorem d0_comm (x y : F2) : d0 x y = d0 y x := by
  rw [d0, d0, ← P0.wordLength_inv]; simp

/-- The word metric of `F₂` satisfies the four-point condition with constant `0`. -/
private theorem d0_four (x y u v : F2) :
    d0 x y + d0 u v ≤ max (d0 x u + d0 y v) (d0 x v + d0 y u) := by
  let _ := P0.normedGroup
  have hd : ∀ a b : F2, dist a b = (d0 a b : ℝ) := fun a b => dist_eq_norm_inv_mul a b
  have h := (HyperbolicGroupWanted.freeGroup_isDeltaHyperbolic_zero (Fin 2)).four_point x u y v
  simp only [Metric.gromovProduct_eq, sub_zero, min_le_iff] at h
  rw [hd, hd, hd, hd, hd, hd, d0_comm u y] at h
  rw [le_max_iff]
  rcases h with h | h
  · right
    have : (d0 x y + d0 u v : ℝ) ≤ d0 x v + d0 y u := by linarith
    exact_mod_cast this
  · left
    have : (d0 x y + d0 u v : ℝ) ≤ d0 x u + d0 y v := by linarith
    exact_mod_cast this

private theorem norm_le_wordLength (x : F2) : x.norm ≤ P0.wordLength x := by
  obtain ⟨w, hw, rfl⟩ := P0.exists_isGeodesic x
  rw [hw.eq, show P0.wordProd w = mk w from lift_of_apply _]
  exact norm_mk_le

/-- For `g ≠ 1` in `F₂` and `k : ℕ`, the reduced word of `g ^ k` has length at least `k`. -/
private theorem norm_pow_ge (g : F2) (hg : g ≠ 1) (k : ℕ) : k ≤ (g ^ k).norm := by
  cases k with
  | zero => simp
  | succ k =>
    rw [FreeGroup.norm, toWord_pow]
    have h := reduceCyclically.reduce_flatten_replicate_succ (isReduced_toWord (x := g)) k
    rw [h]
    have hne : reduceCyclically g.toWord ≠ [] := by
      intro h0
      have := reduceCyclically.conj_conjugator_reduceCyclically g.toWord
      rw [h0] at this
      apply hg
      rw [← mk_toWord (x := g), ← this]
      simp [← mul_mk, ← inv_mk]
    have hp : 1 ≤ (reduceCyclically g.toWord).length := List.length_pos_iff.2 hne
    simp only [List.length_append, List.length_flatten, List.map_replicate, List.sum_replicate,
      smul_eq_mul]
    nlinarith

/-- `F₂` with its word metric and with `F₂ × ℤ` acting through `F₂`. -/
private noncomputable abbrev S0 (δ : ℕ) : GSpace G0 δ where
  V := F2
  d := d0
  act := act0
  d_self x := by simp [d0]
  d_comm := d0_comm
  d_tri x y w := by
    have := P0.wordLength_mul_le (x⁻¹ * y) (y⁻¹ * w)
    simpa [d0, mul_assoc] using this
  d_geod x y k hk := by
    simp only [d0] at hk ⊢
    obtain ⟨l, hl, e⟩ := P0.exists_isGeodesic (x⁻¹ * y)
    have hl' := hl.eq
    rw [e] at hl'
    have h1 := P0.wordLength_wordProd_le (l.take k)
    have h2 := P0.wordLength_wordProd_le (l.drop k)
    have h3 : P0.wordProd (l.take k) * P0.wordProd (l.drop k) = x⁻¹ * y := by
      rw [← P0.wordProd_append, List.take_append_drop, e]
    have h4 := P0.wordLength_mul_le (P0.wordProd (l.take k)) (P0.wordProd (l.drop k))
    rw [h3] at h4
    rw [List.length_take] at h1
    rw [List.length_drop] at h2
    refine ⟨x * P0.wordProd (l.take k), ?_, ?_⟩
    · rw [inv_mul_cancel_left]; omega
    · rw [show (x * P0.wordProd (l.take k))⁻¹ * y = P0.wordProd (l.drop k) by
        rw [mul_inv_rev, mul_assoc, inv_mul_eq_iff_eq_mul, h3]]
      omega
  hyp x y u v := le_trans (d0_four x y u v) (Nat.le_add_right _ _)
  act_one x := by simp [act0]
  act_mul g h x := by simp [act0, mul_assoc]
  act_iso g x y := by simp [d0, act0, mul_assoc]

private theorem mem_z0 (g : G0) : g ∈ (⊥ : Subgroup G0) ⊔ zpowers z0 ↔ g.1 = 1 := by
  rw [bot_sup_eq, mem_zpowers_iff]
  constructor
  · rintro ⟨k, rfl⟩; simp [z0]
  · intro h
    refine ⟨Multiplicative.toAdd g.2, Prod.ext ?_ ?_⟩
    · simp [z0, h]
    · simp [z0, ← ofAdd_zsmul]

private theorem stage0 (δ D ρ n C : ℕ) (hD : 2 ≤ D) (hC : 10 ≤ C) (hρ : 1 ≤ ρ) (hn : 0 < n) :
    Stage z0 δ D ρ n C ⊥ (S0 δ) (1 : F2) where
  normal := inferInstance
  isolated g k hk h := by
    rw [mem_bot] at h ⊢
    have h1 : g.1 ^ k = 1 := congrArg Prod.fst h
    have h2 : g.2 ^ k = 1 := congrArg Prod.snd h
    exact Prod.ext ((pow_eq_one_iff_left hk.ne').1 h1) ((pow_eq_one_iff_left hk.ne').1 h2)
  zinf j h := by
    rw [mem_bot] at h
    have h2 : (z0 ^ j).2 = 1 := congrArg Prod.snd h
    simp only [z0, Prod.pow_snd] at h2
    have h3 : Multiplicative.toAdd ((Multiplicative.ofAdd (1 : ℤ)) ^ j) = 0 := by rw [h2]; rfl
    simpa using h3
  triv g hg x := by
    rw [mem_z0] at hg
    simp [act0, hg]
  zero_iff g := by
    rw [mem_z0]
    simp [d0, act0]
  gap g := by
    by_cases h : g.1 = 1
    · left; rw [mem_z0]; simp [h]
    · right; intro k
      have := (norm_pow_ge g.1 h k).trans (norm_le_wordLength _)
      simp only [d0, act0, inv_one, one_mul, mul_one, Prod.pow_fst]
      exact this.trans (Nat.le_mul_of_pos_left _ hρ)
  comm x y g h hd := by
    obtain ⟨p, hp⟩ := (S0 0).commutator_mid x y g h (by
      nlinarith)
    simp only [d0, act0] at hp
    have h0 : (g.1 * (h.1 * p))⁻¹ * (h.1 * (g.1 * p)) = 1 :=
      P0.wordLength_eq_zero_iff.1 (by omega)
    rw [mem_bot]
    refine Prod.ext ?_ ?_
    · have h1 : g.1 * (h.1 * p) = h.1 * (g.1 * p) := inv_mul_eq_one.1 h0
      have h2 : g.1 * h.1 = h.1 * g.1 := by
        apply mul_right_cancel (b := p); rw [mul_assoc, h1, mul_assoc]
      simp [h2]
    · simp
  rot x y g h1 h2 := by
    rw [mem_z0] at h1 h2
    exact absurd ((pow_eq_one_iff_left hn.ne').1 h1) h2
  proper R := by
    have hfin : Set.Finite {w : F2 | w.norm ≤ R} := by
      have h1 : Set.Finite {l : List (Fin 2 × Bool) | l.length ≤ R} := List.finite_length_le _ _
      exact (h1.preimage (FreeGroup.toWord_injective.injOn)).subset (fun w hw => hw)
    refine ((hfin.image (fun w : F2 => ((w, 1) : G0))).image
      (fun g : G0 => (g : G0 ⧸ ((⊥ : Subgroup G0) ⊔ zpowers z0)))).subset ?_
    rintro _ ⟨g, hg, rfl⟩
    refine ⟨(g.1, 1), ⟨g.1, ?_, rfl⟩, ?_⟩
    · have : P0.wordLength g.1 ≤ R := by simpa [d0, act0] using hg
      exact (norm_le_wordLength g.1).trans this
    · apply QuotientGroup.eq.2
      rw [mem_z0]
      simp
  cocpt v := ⟨(v, 1), by simp [d0, act0]⟩

private theorem noncomm0 : ((of 0, 1) : G0) * (of 1, 1) ≠ (of 1, 1) * (of 0, 1) := by
  intro h
  have h1 : (of 0 : F2) * of 1 = of 1 * of 0 := congrArg Prod.fst h
  exact absurd (eq_of_commute_of_of h1) (by decide)

/-- If, for some constants with `D ≥ 2`, `C ≥ 10`, `ρ ≥ 1` and `n > 0`, every group with a central
element admits the uniform step, then there is a torsion-free group as in the target. -/
private theorem target_of_uniform_step (h : ∃ δ D ρ n C : ℕ, 2 ≤ D ∧ 10 ≤ C ∧ 1 ≤ ρ ∧ 0 < n ∧
      ∀ (Γ : Type) [Group Γ] (z : Γ), (∀ g, z * g = g * z) → Step z δ D ρ n C) :
    ∃ (G : Type) (_ : Group G) (n : ℕ), (∀ g : G, g ≠ 1 → ¬ IsOfFinOrder g) ∧
      Subgroup.upperCentralSeries G n ≠ ⊤ ∧
      ∃ e : ℕ, 0 < e ∧ ∀ g : G, g ^ e ∈ Subgroup.upperCentralSeries G n := by
  obtain ⟨δ, D, ρ, n, C, hD, hC, hρ, hn, step⟩ := h
  have hz : ∀ g, z0 * g = g * z0 := fun g => Prod.ext (by simp [z0]) (mul_comm _ _)
  refine target_of_step z0 hz δ D ρ n C hn (S0 δ) (1 : F2) (stage0 δ D ρ n C hD hC hρ hn) (of 0, 1)
    (of 1, 1) noncomm0 ?_ (step _ z0 hz)
  simp only [d0, act0, Prod.fst_mul, Prod.fst_inv, inv_one, one_mul, mul_one]
  have h := P0.wordLength_wordProd_le [(0, true), (1, true), (0, false), (1, false)]
  simpa [Group.Generators.wordProd, mul_assoc] using h

/-- If, for some constants with `D ≥ 2`, `C ≥ 10`, `ρ ≥ 1` and `n > 0`, every group with a central
element `z` admits the geometric step, then there are a torsion-free group `G` and numbers `m` and
`e > 0` such that the `m`-th term of the upper central series of `G` is not `G` and contains all
`e`-th powers. -/
theorem target_of_geoStep (h : ∃ δ D ρ n C : ℕ, 2 ≤ D ∧ 10 ≤ C ∧ 1 ≤ ρ ∧ 0 < n ∧
      ∀ (Γ : Type) [Group Γ] (z : Γ), (∀ g, z * g = g * z) → GeoStep z δ D ρ n C) :
    ∃ (G : Type) (_ : Group G) (n : ℕ), (∀ g : G, g ≠ 1 → ¬ IsOfFinOrder g) ∧
      Subgroup.upperCentralSeries G n ≠ ⊤ ∧
      ∃ e : ℕ, 0 < e ∧ ∀ g : G, g ^ e ∈ Subgroup.upperCentralSeries G n := by
  obtain ⟨δ, D, ρ, n, C, hD, hC, hρ, hn, step⟩ := h
  exact target_of_uniform_step ⟨δ, D, ρ, n, C, hD, hC, hρ, hn, fun Γ _ z hz =>
    step_of_geoStep hz hn (step Γ z hz)⟩

end Base

end MathlibExt.GroupTheory.PeriodicCentralQuotient.Internal
