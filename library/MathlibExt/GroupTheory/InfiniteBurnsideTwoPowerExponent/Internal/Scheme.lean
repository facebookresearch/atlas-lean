/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.BoundedBurnsideProblem
public import MathlibExt.GroupTheory.InfiniteBurnsideTwoPowerExponent.Internal.Algebra
import Mathlib.Tactic

/-!
# Infinite finitely generated groups of exponent `2 ^ n`

Assuming `EvenTower`, there is an infinite finitely generated group `G` and an `n` with
`g ^ (2 ^ n) = 1` for all `g`.

## Main definitions

* `ContractingSystem G N`: a nonempty family of isometric `G`-actions on nonempty pseudometric
  spaces with infinite-index displacement kernels. Each stage admits an equivariant `c`-Lipschitz
  map to a stage whose kernel contains the old kernel and the `N`-th powers of elements moving
  some point of the old stage by at most `ε`, for fixed `0 ≤ c < 1` and `ε > 0`.
* `PeriodicScheme G N`: a nonempty family of normal subgroups of `G` with infinite quotients.
  For each member `K` and each `g : G`, some member `K' ≥ K` contains `g ^ N`.

## Main results

* `exists_chain_of_periodicScheme`: a periodic scheme on a countable group gives an increasing
  chain of normal subgroups with infinite quotients whose union contains every `N`-th power.
* `ContractingSystem.periodicScheme`: the displacement kernels of a contracting system form a
  periodic scheme.
* `exists_infinite_fg_two_power_exponent_of_tower`: the main statement, given the even tower.
-/

@[expose] public section

namespace MathlibExt.GroupTheory.InfiniteBurnsideTwoPowerExponent

open MathlibExt.GroupTheory.BoundedBurnside (LHyp)
open MathlibExt.GroupTheory.BoundedBurnsideProblem (wd index_eq_zero_of_tower)

/-! ### From a chain of normal subgroups to the group -/

/-- In a finitely generated group, the union of an increasing chain of subgroups of infinite
index has infinite index. -/
private theorem infinite_quotient_iSup {G : Type*} [Group G] [Group.FG G] (K : ℕ → Subgroup G)
    (hK : Monotone K) (hinf : ∀ i, Infinite (G ⧸ K i)) :
    Infinite (G ⧸ (⨆ i, K i)) :=
  Subgroup.index_eq_zero_iff_infinite.mp (index_eq_zero_of_tower _ K hK
    (le_iSup K) (fun _ hx => (Subgroup.mem_iSup_of_directed hK.directed_le).mp hx)
    (fun i => Subgroup.index_eq_zero_iff_infinite.mpr (hinf i)))

/-- An increasing chain of normal subgroups of a finitely generated group with infinite
quotients, whose union contains every `2 ^ n`-th power, gives the main statement. -/
private theorem exists_of_chain (n : ℕ) {G : Type} [Group G] [Group.FG G] (K : ℕ → Subgroup G)
    (hK : Monotone K) (hn : ∀ i, (K i).Normal) (hinf : ∀ i, Infinite (G ⧸ K i))
    (htor : ∀ g : G, ∃ i, g ^ (2 ^ n) ∈ K i) :
    ∃ (n : ℕ) (G : Type) (_ : Group G), Group.FG G ∧ Infinite G ∧ ∀ g : G, g ^ (2 ^ n) = 1 := by
  have hmem : ∀ x : G, x ∈ (⨆ i, K i) ↔ ∃ i, x ∈ K i := fun x =>
    Subgroup.mem_iSup_of_directed hK.directed_le
  have hN : (⨆ i, K i).Normal := by
    refine ⟨fun x hx g => ?_⟩
    obtain ⟨i, hi⟩ := (hmem x).1 hx
    exact (hmem _).2 ⟨i, (hn i).conj_mem x hi g⟩
  refine ⟨n, G ⧸ (⨆ i, K i), inferInstance, inferInstance, infinite_quotient_iSup K hK hinf, ?_⟩
  intro g
  induction g using QuotientGroup.induction_on with
  | H g =>
    rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff]
    obtain ⟨i, hi⟩ := htor g
    exact (hmem _).2 ⟨i, hi⟩

/-! ### Periodic schemes -/

/-- A nonempty family of normal subgroups of `G` with infinite quotients. For each good subgroup
`K` and each `g : G`, there is a good subgroup `K' ≥ K` containing `g ^ N`. -/
private structure PeriodicScheme (G : Type*) [Group G] (N : ℕ) where
  /-- The good subgroups. -/
  Good : Subgroup G → Prop
  exists_good : ∃ K, Good K
  normal : ∀ K, Good K → K.Normal
  infinite : ∀ K, Good K → Infinite (G ⧸ K)
  step : ∀ K, Good K → ∀ g : G, ∃ K', K ≤ K' ∧ Good K' ∧ g ^ N ∈ K'

/-- A periodic scheme on a countable group gives an increasing chain of normal subgroups with
infinite quotients whose union contains every `N`-th power. -/
private theorem exists_chain_of_periodicScheme {G : Type*} [Group G] [Countable G] {N : ℕ}
    (S : PeriodicScheme G N) :
    ∃ K : ℕ → Subgroup G, Monotone K ∧ (∀ i, (K i).Normal) ∧ (∀ i, Infinite (G ⧸ K i)) ∧
      ∀ g : G, ∃ i, g ^ N ∈ K i := by
  obtain ⟨e, he⟩ := exists_surjective_nat G
  obtain ⟨K₀, hK₀⟩ := S.exists_good
  choose next hle hgood hpow using S.step
  let chain : ℕ → {K : Subgroup G // S.Good K} := fun i =>
    Nat.rec ⟨K₀, hK₀⟩ (fun j K => ⟨next K.1 K.2 (e j), hgood K.1 K.2 (e j)⟩) i
  refine ⟨fun i => (chain i).1, monotone_nat_of_le_succ fun i => hle _ _ _,
    fun i => S.normal _ (chain i).2, fun i => S.infinite _ (chain i).2, fun g => ?_⟩
  obtain ⟨j, rfl⟩ := he g
  exact ⟨j + 1, hpow _ _ _⟩

/-! ### Contracting systems -/

/-- The elements of `G` moving every point of `X` by `0`. -/
private def dispKer (G X : Type*) [Group G] [PseudoMetricSpace X] [MulAction G X]
    [IsIsometricSMul G X] : Subgroup G where
  carrier := {g | ∀ x : X, dist (g • x) x = 0}
  one_mem' := by intro x; simp
  mul_mem' := by
    intro a b ha hb x
    have h1 := dist_triangle ((a * b) • x) (a • x) x
    rw [mul_smul, dist_smul] at h1
    have h2 := ha x
    have h3 := hb x
    change dist ((a * b) • x) x = 0
    rw [mul_smul]
    exact le_antisymm (by linarith) dist_nonneg
  inv_mem' := by
    intro a ha x
    have h := ha (a⁻¹ • x)
    rw [smul_inv_smul, dist_comm] at h
    exact h

/-- The displacement kernel is a normal subgroup. -/
private theorem dispKer_normal (G X : Type*) [Group G] [PseudoMetricSpace X] [MulAction G X]
    [IsIsometricSMul G X] : (dispKer G X).Normal := by
  refine ⟨fun g hg h x => ?_⟩
  have := hg (h⁻¹ • x)
  rw [← dist_smul h, smul_inv_smul] at this
  simpa [mul_smul] using this

/-- A contracting system of exponent `N` on `G`: isometric actions of `G` on nonempty pseudometric
spaces (the stages) with infinite quotients by their displacement kernels, such that every stage
maps, by a `G`-equivariant `c`-Lipschitz map, to a stage whose kernel contains the kernel of the
first and the `N`-th power of every element moving some point by at most `ε`. The family has a
base stage, `0 ≤ c < 1` and `ε > 0`. -/
private structure ContractingSystem (G : Type) [Group G] (N : ℕ) where
  /-- The index type of the stages. -/
  ι : Type 1
  /-- The space of each stage. -/
  X : ι → Type
  [metric : ∀ i, PseudoMetricSpace (X i)]
  [action : ∀ i, MulAction G (X i)]
  [isometric : ∀ i, IsIsometricSMul G (X i)]
  nonempty : ∀ i, Nonempty (X i)
  /-- The contraction factor. -/
  c : ℝ
  c_nonneg : 0 ≤ c
  c_lt_one : c < 1
  /-- The shortness threshold. -/
  ε : ℝ
  ε_pos : 0 < ε
  base : ι
  infinite : ∀ i, Infinite (G ⧸ dispKer G (X i))
  step : ∀ i, ∃ j, dispKer G (X i) ≤ dispKer G (X j) ∧
    ∃ f : X i → X j, (∀ (g : G) (x : X i), f (g • x) = g • f x) ∧
      (∀ x y, dist (f x) (f y) ≤ c * dist x y) ∧
      ∀ (g : G) (x : X i), dist (g • x) x ≤ ε → g ^ N ∈ dispKer G (X j)

attribute [instance] ContractingSystem.metric ContractingSystem.action
  ContractingSystem.isometric

/-- For each stage with kernel `K` and each `g : G`, some stage has a kernel `K' ≥ K`
containing `g ^ N`. -/
private theorem ContractingSystem.exists_pow_mem {G : Type} [Group G] {N : ℕ}
    (S : ContractingSystem G N) (i : S.ι) (g : G) :
    ∃ j, dispKer G (S.X i) ≤ dispKer G (S.X j) ∧ g ^ N ∈ dispKer G (S.X j) := by
  have key : ∀ m : ℕ, ∀ (i : S.ι) (x : S.X i), S.c ^ m * dist (g • x) x ≤ S.ε →
      ∃ j, dispKer G (S.X i) ≤ dispKer G (S.X j) ∧ g ^ N ∈ dispKer G (S.X j) := by
    intro m
    induction m with
    | zero =>
      intro i x hx
      obtain ⟨j, hle, f, -, -, hkill⟩ := S.step i
      exact ⟨j, hle, hkill g x (by simpa using hx)⟩
    | succ m ih =>
      intro i x hx
      obtain ⟨j, hle, f, hf, hlip, -⟩ := S.step i
      have hd : dist (g • f x) (f x) ≤ S.c * dist (g • x) x := by
        rw [← hf]; exact hlip _ _
      obtain ⟨k, hle', hk⟩ := ih j (f x) (by
        calc S.c ^ m * dist (g • f x) (f x) ≤ S.c ^ m * (S.c * dist (g • x) x) :=
              mul_le_mul_of_nonneg_left hd (pow_nonneg S.c_nonneg m)
          _ = S.c ^ (m + 1) * dist (g • x) x := by ring
          _ ≤ S.ε := hx)
      exact ⟨k, hle.trans hle', hk⟩
  obtain ⟨x⟩ := S.nonempty i
  have h0 : 0 ≤ dist (g • x) x := dist_nonneg
  have h1 : 0 < dist (g • x) x + 1 := by linarith
  have hε := S.ε_pos
  obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one (div_pos hε h1) S.c_lt_one
  refine key m i x ?_
  have h2 := (lt_div_iff₀ h1).1 hm
  nlinarith [pow_nonneg S.c_nonneg m]

/-- A contracting system gives a periodic scheme. -/
private def ContractingSystem.periodicScheme {G : Type} [Group G] {N : ℕ}
    (S : ContractingSystem G N) : PeriodicScheme G N where
  Good K := ∃ i, dispKer G (S.X i) = K
  exists_good := ⟨_, S.base, rfl⟩
  normal := by rintro K ⟨i, rfl⟩; exact dispKer_normal _ _
  infinite := by rintro K ⟨i, rfl⟩; exact S.infinite i
  step := by
    rintro K ⟨i, rfl⟩ g
    obtain ⟨j, hle, hg⟩ := S.exists_pow_mem i g
    exact ⟨_, hle, ⟨j, rfl⟩, hg⟩

/-! ### Even-exponent stages -/

variable {Γ : Type*} [Group Γ] in
/-- A stage with parameter `n`: a left-invariant `2`-hyperbolic pseudometric, coarse geodesics,
unboundedness, two short noncommuting elements, and the bound `τ * m ≤ d q (h ^ m * q)` for every
point `q` and natural `m` when `h ^ n ≠ 1`. -/
structure EStage (n : ℕ) (L Δ τ : ℝ) (d : Γ → Γ → ℝ) : Prop where
  lhyp : LHyp d 2
  geo : ∀ (x y : Γ) (t : ℝ), 0 ≤ t → t ≤ d x y → ∃ m, |d x m - t| ≤ 1 ∧
    d x m + d m y ≤ d x y + 1
  unbounded : ∀ R : ℝ, ∃ g : Γ, R < d 1 g
  nonab : ∃ a b : Γ, d 1 a ≤ 1 ∧ d 1 b ≤ 1 ∧ ¬ Commute a b
  lox : ∀ h : Γ, h ^ n = 1 ∨ ∀ (q : Γ) (m : ℕ), τ * m ≤ d q (h ^ m * q)
/-! ### Stage data and the even tower -/

/-- Data of a stage of the even induction: a quotient `Γ` of the free group on two generators
with a pseudometric `d` satisfying `EStage`. -/
structure EvenData (n : ℕ) (L Δ τ : ℝ) : Type 1 where
  /-- The group of the stage. -/
  Γ : Type
  [group : Group Γ]
  /-- The quotient map. -/
  π : FreeGroup (Fin 2) →* Γ
  surjective : Function.Surjective π
  /-- The pseudometric. -/
  d : Γ → Γ → ℝ
  stage : EStage n L Δ τ d

attribute [instance] EvenData.group

namespace EvenData

variable {n : ℕ} {L Δ τ : ℝ}

/-- The pseudometric space of a stage: its group with the pseudometric `d`. -/
private abbrev Space (D : EvenData n L Δ τ) : Type := D.Γ

/-- The pseudometric of a stage. -/
private instance instPseudoMetricSpace (D : EvenData n L Δ τ) : PseudoMetricSpace D.Space where
  dist := D.d
  dist_self := D.stage.lhyp.hyp.self
  dist_comm := D.stage.lhyp.hyp.symm
  dist_triangle := D.stage.lhyp.hyp.tri

/-- The free group acts on a stage by left multiplication through the quotient map. -/
private instance instMulAction (D : EvenData n L Δ τ) : MulAction (FreeGroup (Fin 2)) D.Space where
  smul w x := (D.π w * x : D.Γ)
  one_smul x := by
    change D.π 1 * (x : D.Γ) = x
    rw [map_one, one_mul]
  mul_smul a b x := by
    change D.π (a * b) * (x : D.Γ) = D.π a * (D.π b * x)
    rw [map_mul, mul_assoc]

/-- The action of the free group on a stage. -/
private theorem smul_def (D : EvenData n L Δ τ) (w : FreeGroup (Fin 2)) (x : D.Space) :
    w • x = (D.π w * x : D.Γ) := rfl

/-- The distance of a stage. -/
private theorem dist_def (D : EvenData n L Δ τ) (x y : D.Space) : dist x y = D.d x y := rfl

/-- The free group acts on a stage by isometries. -/
private instance instIsIsometricSMul (D : EvenData n L Δ τ) :
    IsIsometricSMul (FreeGroup (Fin 2)) D.Space :=
  ⟨fun w => Isometry.of_dist_eq fun x y => by
    rw [dist_def, dist_def, smul_def, smul_def]
    exact D.stage.lhyp.inv _ _ _⟩

/-- The free group on two generators is infinite modulo the displacement kernel of its action on
the stage. -/
private theorem infinite (D : EvenData n L Δ τ) :
    Infinite (FreeGroup (Fin 2) ⧸ dispKer (FreeGroup (Fin 2)) D.Space) := by
  by_contra hfin
  rw [not_infinite_iff_finite] at hfin
  set K := dispKer (FreeGroup (Fin 2)) D.Space
  have hwd : ∀ a b : FreeGroup (Fin 2), (QuotientGroup.leftRel K) a b →
      D.d 1 (D.π a) = D.d 1 (D.π b) := by
    intro a b hab
    rw [QuotientGroup.leftRel_apply] at hab
    have h0 : D.d (D.π b) (D.π a) = 0 := by
      have hk := hab (1 : D.Space)
      rw [dist_def, smul_def, mul_one] at hk
      have e : D.π b = D.π a * D.π (a⁻¹ * b) := by
        rw [map_mul, map_inv, mul_inv_cancel_left]
      have hinv := D.stage.lhyp.inv (D.π a) (D.π (a⁻¹ * b)) 1
      rw [mul_one] at hinv
      rw [e, hinv]
      exact hk
    have t1 := D.stage.lhyp.hyp.tri 1 (D.π a) (D.π b)
    have t2 := D.stage.lhyp.hyp.tri 1 (D.π b) (D.π a)
    rw [D.stage.lhyp.hyp.symm (D.π a) (D.π b)] at t1
    linarith
  let F : FreeGroup (Fin 2) ⧸ K → ℝ := Quotient.lift (fun w => D.d 1 (D.π w)) hwd
  have : Fintype (FreeGroup (Fin 2) ⧸ K) := Fintype.ofFinite _
  obtain ⟨M, hM⟩ : ∃ M, ∀ q, F q ≤ M :=
    ⟨Finset.univ.sup' Finset.univ_nonempty F, fun q => Finset.le_sup' F (Finset.mem_univ q)⟩
  obtain ⟨g, hg⟩ := D.stage.unbounded M
  obtain ⟨w, rfl⟩ := D.surjective g
  exact absurd (hM (QuotientGroup.mk w)) (not_le.2 hg)

end EvenData

/-- **The even-exponent tower.** For some exponent `2 ^ n`, constants `L, Δ, τ` with `0 < τ ≤ 1`
and a factor `0 < c < 1`, there is a property of stage data, held by the free stage, such that
every stage with the property maps onto another one with the property by a homomorphism compatible
with the quotient maps from the free group, contracting the pseudometric by `c`. -/
def EvenTower : Prop := ∃ (n : ℕ) (L Δ τ c : ℝ), (0 < τ ∧ τ ≤ 1) ∧ 0 < c ∧ c < 1 ∧
    ∃ (h : EStage (2 ^ n) L Δ τ wd) (P : EvenData (2 ^ n) L Δ τ → Prop),
      P ⟨FreeGroup (Fin 2), MonoidHom.id _, Function.surjective_id, wd, h⟩ ∧
      ∀ D, P D → ∃ (D' : EvenData (2 ^ n) L Δ τ) (φ : D.Γ →* D'.Γ), P D' ∧
        D'.π = φ.comp D.π ∧ ∀ x y, D'.d (φ x) (φ y) ≤ c * D.d x y

/-- The even tower gives a contracting system. -/
private theorem exists_contractingSystem_of_tower (hT : EvenTower) :
    ∃ n : ℕ, Nonempty (ContractingSystem (FreeGroup (Fin 2)) (2 ^ n)) := by
  obtain ⟨n, L, Δ, τ, c, ⟨hτ, -⟩, hc0, hc1, _, P, hD₀, hstep⟩ := hT
  refine ⟨n, ⟨{
    ι := {D : EvenData (2 ^ n) L Δ τ // P D}
    X := fun D => D.1.Space
    nonempty := fun D => ⟨(1 : D.1.Γ)⟩
    c := c
    c_nonneg := hc0.le
    c_lt_one := hc1
    ε := τ / (2 * c)
    ε_pos := by positivity
    base := ⟨_, hD₀⟩
    infinite := fun D => D.1.infinite
    step := fun D => by
      obtain ⟨D', φ, hP', hπ, hlip⟩ := hstep D.1 D.2
      refine ⟨⟨D', hP'⟩, ?_, fun x => (φ x : D'.Γ), ?_, ?_, ?_⟩
      · intro w hw x
        obtain ⟨v, hv⟩ := D'.surjective (x : D'.Γ)
        have hx : (x : D'.Γ) = φ (D.1.π v) := by rw [← hv, hπ, MonoidHom.comp_apply]
        have h0 := hw (D.1.π v : D.1.Space)
        change D.1.d (D.1.π w * D.1.π v) (D.1.π v) = 0 at h0
        change D'.d (D'.π w * x) x = 0
        rw [hx, hπ, MonoidHom.comp_apply, ← map_mul]
        have h1 := hlip (D.1.π w * D.1.π v) (D.1.π v)
        rw [h0, mul_zero] at h1
        have h2 := D'.stage.lhyp.hyp.tri (φ (D.1.π w * D.1.π v)) (φ (D.1.π v))
          (φ (D.1.π w * D.1.π v))
        rw [D'.stage.lhyp.hyp.self, D'.stage.lhyp.hyp.symm (φ (D.1.π v))] at h2
        linarith
      · intro w x
        change φ (D.1.π w * x) = D'.π w * φ x
        rw [map_mul, hπ, MonoidHom.comp_apply]
      · intro x y
        exact hlip x y
      · intro w x hx
        change D.1.d (D.1.π w * x) x ≤ τ / (2 * c) at hx
        intro x'
        change D'.d (D'.π (w ^ 2 ^ n) * x') x' = 0
        rcases D'.stage.lox (D'.π w) with h | h
        · rw [map_pow, h, one_mul, D'.stage.lhyp.hyp.self]
        · exfalso
          have h1 := h (φ x) 1
          rw [pow_one, Nat.cast_one, mul_one, D'.stage.lhyp.hyp.symm, hπ, MonoidHom.comp_apply,
            ← map_mul] at h1
          have h2 := hlip (D.1.π w * x) x
          have h3 : c * D.1.d (D.1.π w * x) x ≤ c * (τ / (2 * c)) :=
            mul_le_mul_of_nonneg_left hx hc0.le
          have h4 : c * (τ / (2 * c)) = τ / 2 := by field_simp
          linarith }⟩⟩

/-- Given the even tower, the free group on two generators carries a periodic scheme of some
exponent `2 ^ n`. -/
private theorem exists_periodicScheme_of_tower (hT : EvenTower) :
    ∃ n : ℕ, Nonempty (PeriodicScheme (FreeGroup (Fin 2)) (2 ^ n)) := by
  obtain ⟨n, ⟨S⟩⟩ := exists_contractingSystem_of_tower hT
  exact ⟨n, ⟨S.periodicScheme⟩⟩

/-- Given the even tower, there is an infinite finitely generated group `G` and an `n` with
`g ^ (2 ^ n) = 1` for all `g : G`. -/
theorem exists_infinite_fg_two_power_exponent_of_tower (hT : EvenTower) :
    ∃ (n : ℕ) (G : Type) (_ : Group G), Group.FG G ∧ Infinite G ∧ ∀ g : G, g ^ (2 ^ n) = 1 := by
  obtain ⟨n, ⟨S⟩⟩ := exists_periodicScheme_of_tower hT
  obtain ⟨K, hK, hn, hinf, htor⟩ := exists_chain_of_periodicScheme S
  exact exists_of_chain n K hK hn hinf htor

end MathlibExt.GroupTheory.InfiniteBurnsideTwoPowerExponent
