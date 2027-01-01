/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Computability.RE
public import Mathlib.GroupTheory.FreeGroup.Basic
public import Mathlib.GroupTheory.Solvable
import CSLibExt.Computability.Decidability.PCPUndecidable
import Mathlib.Algebra.Ring.Prod
import Mathlib.GroupTheory.SemidirectProduct
import Mathlib.Tactic.Group
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# The universal theory of soluble groups is undecidable (Kourovka Notebook Problem 1.30)

The main result is `solubleGroupsUniversalTheoryDecidable_refuted`: no algorithm decides which
universal sentences of the language of groups hold in every soluble group.

Universal sentences are coded in conjunctive normal form over literals `w = 1` and `w ≠ 1`;
decidability does not depend on the coding. Soluble means finite derived length
(`Group.IsSolvable`); groups are taken in `Type`.

Source: E. I. Khukhro and V. D. Mazurov (eds.), Unsolved Problems in Group Theory: The Kourovka
Notebook, 21st issue (2026), Archive of Solved Problems, Problem 1.30 (M. I. Kargapolov)
(not read; unverified).
UnsolvedMath record UM-00700025 (`KOU-1.30`), dataset ulamai/UnsolvedMath v1.8.0,
CC BY 4.0.
-/

namespace MathlibExt.GroupTheory.UniversalTheorySolubleGroupsKourovka1Problem30Wanted

@[expose] public section

/-- A group word in the variables `x₀, x₁, …`, as a list of letters `(i, b)` read through
`FreeGroup.mk` (the letter `(i, true)` is `xᵢ`, the letter `(i, false)` is `xᵢ⁻¹`). -/
abbrev Word := List (ℕ × Bool)

/-- The value of a word in a group `G` under the assignment `x : ℕ → G`. -/
def evalWord {G : Type} [Group G] (x : ℕ → G) (w : Word) : G :=
  FreeGroup.lift x (FreeGroup.mk w)

/-- A universal sentence of the language of groups in conjunctive normal form: the universal
closure of a conjunction of clauses, each a disjunction of literals `(true, w)` (`w = 1`) or
`(false, w)` (`w ≠ 1`). -/
abbrev UniversalSentence := List (List (Bool × Word))

/-- A universal sentence holds in the group `G`. -/
def UniversalSentence.HoldsIn (φ : UniversalSentence) (G : Type) [Group G] : Prop :=
  ∀ x : ℕ → G, ∀ c ∈ φ, ∃ l ∈ c, (evalWord x l.2 = 1 ↔ l.1 = true)

/-- The universal theory of the class of soluble groups: the universal sentences that hold in every
soluble group. -/
def solubleGroupsUniversalTheory (φ : UniversalSentence) : Prop :=
  ∀ (G : Type) [Group G], Group.IsSolvable G → φ.HoldsIn G

/-- **Decidability of the universal theory of soluble groups.** Code a universal sentence of the
language of groups in conjunctive normal form, as a finite list of clauses, each a finite list of
literals $w = 1$ and $w \ne 1$, with $w$ a word in the variables $x_0, x_1, \dots$ and their
inverses. The sentence holds in a group when, for all values of the variables, each clause has a
true literal. The proposition says that the set of codes of the sentences that hold in every soluble
group, that is, in every group of finite derived length, is computable. It is false, by the theorem
that the universal theory of soluble groups is undecidable.

Source: E. I. Khukhro and V. D. Mazurov (eds.), Unsolved Problems in Group Theory: The Kourovka
Notebook, 21st issue (2026), Archive of Solved Problems, Problem 1.30 (M. I. Kargapolov)
(not read; unverified). -/
def solubleGroupsUniversalTheoryDecidable : Prop :=
  ComputablePred solubleGroupsUniversalTheory

end

open Cslib.Decidability.Rewriting Multiplicative SemidirectProduct
open Encodable (encode decode encodek encode_injective)
open Relation (EqvGen)

/-! ### Semidirect products of soluble groups -/

/-- A power of a soluble group, over any index type, is soluble. -/
private theorem isSolvable_pi {Ω H : Type*} [Group H] [Group.IsSolvable H] :
    Group.IsSolvable (Ω → H) := by
  obtain ⟨n, hn⟩ := Group.IsSolvable.solvable (G := H)
  refine ⟨n, (Subgroup.eq_bot_iff_forall _).2 fun f hf ↦ funext fun ω ↦ ?_⟩
  have h := Subgroup.map_derivedSeries_le_derivedSeries (Pi.evalMonoidHom (fun _ : Ω ↦ H) ω) n
    (Subgroup.mem_map_of_mem _ hf)
  rwa [hn, Subgroup.mem_bot] at h

/-- A semidirect product of soluble groups is soluble. -/
private theorem isSolvable_semidirectProduct {N Q : Type*} [Group N] [Group Q]
    (φ : Q →* MulAut N) [Group.IsSolvable N] [Group.IsSolvable Q] :
    Group.IsSolvable (N ⋊[φ] Q) :=
  Group.isSolvable_of_ker_le_range inl rightHom range_inl_eq_ker_rightHom.ge

section Functions

variable {Q Ω H : Type*} [Group Q] [MulAction Q Ω] [Group H]

/-- Conjugation by `g` moves a function supported at `ω` to the point `g • ω`. -/
private theorem conj_mulSingle [DecidableEq Ω] (g : Q) (ω : Ω) (σ : H) :
    (inr g * inl (Pi.mulSingle ω σ) * (inr g)⁻¹ : (Ω → H) ⋊[mulAutArrow] Q) =
      inl (Pi.mulSingle (g • ω) σ) := by
  rw [← map_inv, ← inl_aut]
  congr 1
  funext v
  change (Pi.mulSingle ω σ : Ω → H) (g⁻¹ • v) = _
  simp only [Pi.mulSingle_apply, inv_smul_eq_iff]

/-- A function supported at `ω` commutes with `f` exactly when its value at `ω` commutes with
`f ω`. -/
private theorem commute_mulSingle_iff [DecidableEq Ω] (ω : Ω) (σ : H) (f : Ω → H) :
    Commute (inl (Pi.mulSingle ω σ) : (Ω → H) ⋊[mulAutArrow] Q) (inl f) ↔ Commute σ (f ω) := by
  rw [commute_iff_eq, ← map_mul, ← map_mul, inl_inj]
  refine ⟨fun h ↦ show σ * f ω = f ω * σ by simpa using congrFun h ω, fun h ↦ funext fun v ↦ ?_⟩
  by_cases hv : v = ω
  · subst hv
    simpa using h.eq
  · simp [Pi.mulSingle_eq_of_ne hv]

/-- A function invariant under `g` commutes with `g`. -/
private theorem commute_inl_inr {f : Ω → H} {g : Q} (h : ∀ ω, f (g • ω) = f ω) :
    Commute (inl f : (Ω → H) ⋊[mulAutArrow] Q) (inr g) := by
  have hf : inl f = (inr g * inl f * (inr g)⁻¹ : (Ω → H) ⋊[mulAutArrow] Q) := by
    rw [← map_inv, ← inl_aut]
    congr 1
    funext v
    change f v = f (g⁻¹ • v)
    rw [← h (g⁻¹ • v), smul_inv_smul]
  exact eq_mul_inv_iff_mul_eq.1 hf

end Functions

/-! ### Moves of points in soluble groups -/

section Moves

variable (W X : Type) [Group W] [MulAction W X]

/-- Two copies of `W` act on pairs of points, one on each coordinate. -/
@[instance_reducible]
private def pairMulAction : MulAction (W × W) (X × X) where
  smul g p := (g.1 • p.1, g.2 • p.2)
  one_smul p := Prod.ext (one_smul W p.1) (one_smul W p.2)
  mul_smul g h p := Prod.ext (mul_smul g.1 h.1 p.1) (mul_smul g.2 h.2 p.2)

attribute [local instance] pairMulAction

/-- The extension of `W × W` by the integer functions on pairs of points. -/
private abbrev FunctionGroup := (X × X → Multiplicative ℤ) ⋊[mulAutArrow] (W × W)

/-- The group `FunctionGroup W X` acts on pairs `(x, f)` of a point and an integer function: the
first copy of `W` moves `x`, the second copy moves `f`, and a function `h` on pairs of points adds
`h (x, ·)` to `f`. -/
@[instance_reducible]
private def functionGroupMulAction : MulAction (FunctionGroup W X) (X × (X → ℤ)) where
  smul g p := (g.right.1 • p.1,
    fun v ↦ (g.left (g.right.1 • p.1, v)).toAdd + p.2 (g.right.2⁻¹ • v))
  one_smul p := by
    refine Prod.ext (one_smul W p.1) (funext fun v ↦ ?_)
    change ((1 : FunctionGroup W X).left _).toAdd + p.2 ((1 : W)⁻¹ • v) = _
    simp
  mul_smul g h p := by
    refine Prod.ext (mul_smul g.right.1 h.right.1 p.1) (funext fun v ↦ ?_)
    change (g.left ((g.right.1 * h.right.1) • p.1, v) *
        h.left (g.right.1⁻¹ • (g.right.1 * h.right.1) • p.1, g.right.2⁻¹ • v)).toAdd +
        p.2 ((g.right.2 * h.right.2)⁻¹ • v) =
      (g.left (g.right.1 • h.right.1 • p.1, v)).toAdd +
        ((h.left (h.right.1 • p.1, g.right.2⁻¹ • v)).toAdd +
          p.2 (h.right.2⁻¹ • g.right.2⁻¹ • v))
    simp [mul_smul, add_assoc]

attribute [local instance] functionGroupMulAction

variable {W X}

private theorem functionGroup_smul (g : FunctionGroup W X) (p : X × (X → ℤ)) :
    g • p = (g.right.1 • p.1,
      fun v ↦ (g.left (g.right.1 • p.1, v)).toAdd + p.2 (g.right.2⁻¹ • v)) := rfl

open Classical in
/-- Let a soluble nonabelian group `W` act on `X`, let `s : L → W` be a homomorphism, `o` a point,
and let `α i` in `W` carry `s (P i k)` to `s (m i k)` by conjugation, for all `k`, and the point
`s (t i) • o` to `s (t' i) • o`. For every set `S` of points there are a soluble group `G`, a
homomorphism `r : L → G` and elements `a`, `q` and `g i` of `G` such that

* `g i` carries `r (P i k)` to `r (m i k)` by conjugation, for all `k`, and commutes with `q`;
* if `s (t i + P i k) • o` and `s (t' i + m i k) • o` are both in `S` or both outside `S`, for each
  `k`, then `g i` carries the conjugate of `a` by `r (t i)` to the conjugate of `a` by `r (t' i)`;
* the conjugate of `a` by `r u` commutes with `q` exactly when `s u • o` is not in `S`. -/
private theorem exists_isSolvable_moves {ι L : Type} [AddCommGroup L] [Group.IsSolvable W]
    {σ z : W} (hσz : ¬ Commute σ z) (s : Multiplicative L →* W) (o : X) (α : ι → W)
    (t t' : ι → L) (P m : ι → L →+ L)
    (hα : ∀ i k, SemiconjBy (α i) (s (ofAdd (P i k))) (s (ofAdd (m i k))))
    (ht : ∀ i, α i • s (ofAdd (t i)) • o = s (ofAdd (t' i)) • o) (S : Set X) :
    ∃ (G : Type) (_ : Group G), Group.IsSolvable G ∧
      ∃ (r : Multiplicative L →* G) (a q : G) (g : ι → G),
        (∀ i k, SemiconjBy (g i) (r (ofAdd (P i k))) (r (ofAdd (m i k)))) ∧
        (∀ i, Commute q (g i)) ∧
        (∀ i, (∀ k, s (ofAdd (t i + P i k)) • o ∈ S ↔ s (ofAdd (t' i + m i k)) • o ∈ S) →
          SemiconjBy (g i) (r (ofAdd (t i)) * a * (r (ofAdd (t i)))⁻¹)
            (r (ofAdd (t' i)) * a * (r (ofAdd (t' i)))⁻¹)) ∧
        ∀ u, Commute (r (ofAdd u) * a * (r (ofAdd u))⁻¹) q ↔ s (ofAdd u) • o ∉ S := by
  -- `φ` is the indicator of `S`, and `h i` records its change under `α i`; `κ` is the function on
  -- pairs `(x, f)` that the lifts `g₀ i` of the elements `α i` leave invariant.
  let φ : X → ℤ := fun x ↦ if x ∈ S then 1 else 0
  let h : ι → X × X → Multiplicative ℤ := fun i p ↦ ofAdd
    (if ∃ k, (α i)⁻¹ • p.2 = s (ofAdd (P i k)) • (α i)⁻¹ • p.1 then
      φ p.2 - φ ((α i)⁻¹ • p.2) else 0)
  let r₀ : Multiplicative L →* FunctionGroup W X := inr.comp ((MonoidHom.inl W W).comp s)
  let g₀ : ι → FunctionGroup W X := fun i ↦ ⟨h i, (α i, α i)⟩
  let κ : X × (X → ℤ) → ℤ := fun ω ↦ φ ω.1 - ω.2 ω.1
  have hr₀ (u : L) : r₀ (ofAdd u) • (o, (0 : X → ℤ)) = (s (ofAdd u) • o, 0) := by
    rw [functionGroup_smul]
    refine Prod.ext rfl (funext fun v ↦ ?_)
    simp [r₀]
  have h₁ (i : ι) (k : L) : g₀ i * r₀ (ofAdd (P i k)) = r₀ (ofAdd (m i k)) * g₀ i := by
    refine SemidirectProduct.ext (funext fun p ↦ ?_)
      (Prod.ext (hα i k) (by simp [g₀, r₀]))
    have hinv (x : X) : (α i)⁻¹ • (s (ofAdd (m i k)))⁻¹ • x =
        (s (ofAdd (P i k)))⁻¹ • (α i)⁻¹ • x := by
      rw [smul_smul, smul_smul, ← mul_inv_rev, ← mul_inv_rev, (hα i k).eq]
    change h i p * 1 = 1 * h i ((s (ofAdd (m i k)))⁻¹ • p.1, (1 : W)⁻¹ • p.2)
    rw [mul_one, one_mul, inv_one, one_smul]
    simp only [h, hinv]
    congr 2
    refine propext ⟨fun ⟨j, hj⟩ ↦ ⟨j + k, ?_⟩, fun ⟨j, hj⟩ ↦ ⟨j - k, ?_⟩⟩
    · rw [hj, map_add, ofAdd_add, map_mul, mul_smul, smul_inv_smul]
    · rw [hj, map_sub, ofAdd_sub, map_div, div_eq_mul_inv, mul_smul]
  have h₂ (i : ι) (ω : X × (X → ℤ)) : κ (g₀ i • ω) = κ ω := by
    have hω : ∃ k, ω.1 = s (ofAdd (P i k)) • ω.1 := ⟨0, by simp⟩
    simp only [functionGroup_smul, κ, g₀, h, inv_smul_smul, hω, ite_true, toAdd_ofAdd]
    ring
  have h₃ (i : ι) (hi : ∀ k, s (ofAdd (t i + P i k)) • o ∈ S ↔
      s (ofAdd (t' i + m i k)) • o ∈ S) :
      g₀ i • r₀ (ofAdd (t i)) • (o, (0 : X → ℤ)) = r₀ (ofAdd (t' i)) • (o, 0) := by
    rw [hr₀, hr₀, functionGroup_smul]
    refine Prod.ext (ht i) (funext fun v ↦ ?_)
    simp only [g₀, h, inv_smul_smul, toAdd_ofAdd, Pi.zero_apply, add_zero]
    split_ifs with hv
    · obtain ⟨k, hk⟩ := hv
      have hk' : (α i)⁻¹ • v = s (ofAdd (t i + P i k)) • o := by
        rw [hk, smul_smul, ← map_mul, ← ofAdd_add, add_comm]
      have hv' : v = s (ofAdd (t' i + m i k)) • o := by
        rw [inv_smul_eq_iff] at hk
        rw [hk, smul_smul, (hα i k).eq, mul_smul, ht, smul_smul, ← map_mul, ← ofAdd_add, add_comm]
      rw [hk', hv', sub_eq_zero]
      exact if_congr (hi k).symm rfl rfl
    · rfl
  have := isSolvable_pi (Ω := X × X) (H := Multiplicative ℤ)
  have : Group.IsSolvable (FunctionGroup W X) := isSolvable_semidirectProduct _
  have := isSolvable_pi (Ω := X × (X → ℤ)) (H := W)
  refine ⟨(X × (X → ℤ) → W) ⋊[mulAutArrow] FunctionGroup W X, inferInstance,
    isSolvable_semidirectProduct _, inr.comp r₀, inl (Pi.mulSingle (o, 0) σ),
    inl fun ω ↦ z ^ κ ω, fun i ↦ inr (g₀ i), fun i k ↦ ?_,
    fun i ↦ commute_inl_inr fun ω ↦ by rw [h₂], fun i hi ↦ ?_, fun u ↦ ?_⟩
  · simp only [SemiconjBy, MonoidHom.comp_apply, ← map_mul, h₁]
  · simp only [MonoidHom.comp_apply]
    rw [conj_mulSingle, conj_mulSingle, ← h₃ i hi, ← conj_mulSingle (g₀ i)]
    exact SemiconjBy.conj_mk _ _
  · simp only [MonoidHom.comp_apply]
    rw [conj_mulSingle, commute_mulSingle_iff, hr₀]
    by_cases hu : s (ofAdd u) • o ∈ S <;> simp [κ, φ, hu, hσz]

end Moves

/-! ### Moves of lattice points -/

section Lattice

/-- The affine group of a commutative ring: `⟨b, a⟩` is the map `x ↦ b + a * x`. -/
private abbrev AffineGroup (A : Type) [CommRing A] :=
  Multiplicative A ⋊[(MulAutMultiplicative A).symm.toMonoidHom.comp
    (DistribMulAction.toAddAut Aˣ A)] Aˣ

/-- The affine group acts on the ring. -/
@[instance_reducible]
private def affineGroupMulAction (A : Type) [CommRing A] : MulAction (AffineGroup A) A where
  smul g x := g.left.toAdd + g.right • x
  one_smul x := by
    change (0 : A) + (1 : Aˣ) • x = x
    simp
  mul_smul g h x := by
    change (g.left.toAdd + g.right • h.left.toAdd) + (g.right * h.right) • x =
      g.left.toAdd + g.right • (h.left.toAdd + h.right • x)
    rw [smul_add, mul_smul, add_assoc]

attribute [local instance] affineGroupMulAction

private theorem affineGroup_smul {A : Type} [CommRing A] (g : AffineGroup A) (x : A) :
    g • x = g.left.toAdd + g.right • x := rfl

/-- Consider moves of lattice points, the move `i` pairing `t i + P i * k` with `t' i + m i * k` for
each `k`, where `P i` and `m i` have nonzero coordinates. For every set `S` of lattice points there
are a soluble group `G`, a homomorphism `r` from the lattice to `G` and elements `a`, `q` and `g i`
of `G` such that

* `g i` carries `r (P i * k)` to `r (m i * k)` by conjugation, for all `k`, and commutes with `q`;
* if `S` is invariant under the move `i`, then `g i` carries the conjugate of `a` by `r (t i)` to
  the conjugate of `a` by `r (t' i)`;
* the conjugate of `a` by `r u` commutes with `q` exactly when `u` is not in `S`. -/
private theorem exists_isSolvable_latticeMoves {ι : Type} (t t' P m : ι → ℤ × ℤ)
    (hP : ∀ i, (P i).1 ≠ 0 ∧ (P i).2 ≠ 0) (hm : ∀ i, (m i).1 ≠ 0 ∧ (m i).2 ≠ 0)
    (S : Set (ℤ × ℤ)) :
    ∃ (G : Type) (_ : Group G), Group.IsSolvable G ∧
      ∃ (r : Multiplicative (ℤ × ℤ) →* G) (a q : G) (g : ι → G),
        (∀ i k, SemiconjBy (g i) (r (ofAdd (P i * k))) (r (ofAdd (m i * k)))) ∧
        (∀ i, Commute q (g i)) ∧
        (∀ i, (∀ k, t i + P i * k ∈ S ↔ t' i + m i * k ∈ S) →
          SemiconjBy (g i) (r (ofAdd (t i)) * a * (r (ofAdd (t i)))⁻¹)
            (r (ofAdd (t' i)) * a * (r (ofAdd (t' i)))⁻¹)) ∧
        ∀ u, Commute (r (ofAdd u) * a * (r (ofAdd u))⁻¹) q ↔ u ∉ S := by
  let c : ℤ × ℤ →+* ℚ × ℚ := (Int.castRingHom ℚ).prodMap (Int.castRingHom ℚ)
  have hc : Function.Injective c := Int.cast_injective.prodMap Int.cast_injective
  let s : Multiplicative (ℤ × ℤ) →* AffineGroup (ℚ × ℚ) :=
    inl.comp (AddMonoidHom.toMultiplicative (c : ℤ × ℤ →+ ℚ × ℚ))
  have hs (u : ℤ × ℤ) (x : ℚ × ℚ) : s (ofAdd u) • x = c u + x := by
    change c u + (1 : (ℚ × ℚ)ˣ) • x = c u + x
    rw [one_smul]
  have hu (p : ℤ × ℤ) (hp : p.1 ≠ 0 ∧ p.2 ≠ 0) : IsUnit (c p) :=
    Prod.isUnit_iff.2 ⟨(Int.cast_ne_zero.2 hp.1).isUnit, (Int.cast_ne_zero.2 hp.2).isUnit⟩
  let e (i : ι) : (ℚ × ℚ)ˣ := (hu _ (hm i)).unit / (hu _ (hP i)).unit
  have he (i : ι) (k : ℤ × ℤ) : e i • c (P i * k) = c (m i * k) := by
    rw [map_mul, ← (hu _ (hP i)).unit_spec, ← smul_eq_mul, ← Units.smul_def, smul_smul,
      div_mul_cancel, Units.smul_def, IsUnit.unit_spec, smul_eq_mul, map_mul]
  let α (i : ι) : AffineGroup (ℚ × ℚ) := ⟨ofAdd (c (t' i) - e i • c (t i)), e i⟩
  have : Group.IsSolvable (AffineGroup (ℚ × ℚ)) := isSolvable_semidirectProduct _
  have hσz : ¬ Commute (s (ofAdd (1, 0))) (inr (-1)) := fun h ↦ by
    have h := congrArg (· • (0 : ℚ × ℚ)) h.eq
    simp only [mul_smul, hs] at h
    norm_num [affineGroup_smul, c] at h
  obtain ⟨G, _, hG, r, a, q, g, h₁, h₂, h₃, h₄⟩ := exists_isSolvable_moves hσz s 0 α t t'
    (fun i ↦ AddMonoidHom.mulLeft (P i)) (fun i ↦ AddMonoidHom.mulLeft (m i))
    (fun i k ↦ SemidirectProduct.ext (by
      change (α i).left.toAdd + e i • c (P i * k) = c (m i * k) + (1 : (ℚ × ℚ)ˣ) • _
      rw [he, one_smul, add_comm]) (mul_comm _ _))
    (fun i ↦ by simp only [hs, add_zero, affineGroup_smul, α, toAdd_ofAdd, sub_add_cancel])
    (c '' S)
  simp only [hs, add_zero, hc.mem_set_image, AddMonoidHom.coe_mulLeft] at h₁ h₃ h₄
  exact ⟨G, _, hG, r, a, q, g, h₁, h₂, h₃, h₄⟩

end Lattice

/-! ### Words as numbers -/

section Code

variable {α : Type} [Encodable α]

/-- The number whose digits in base `p`, lowest first, are one more than the codes of the letters
of a word. -/
private def wordCode (p : ℕ) (w : List α) : ℕ := w.foldr (fun a n ↦ encode a + 1 + p * n) 0

private theorem wordCode_append (p : ℕ) (u v : List α) :
    wordCode p (u ++ v) = wordCode p u + p ^ u.length * wordCode p v := by
  induction u with
  | nil => simp [wordCode]
  | cons a u ih =>
    change encode a + 1 + p * wordCode p (u ++ v) = encode a + 1 + p * wordCode p u + _
    rw [ih, List.length_cons, pow_succ]
    ring

/-- In a base above all digits, a word whose number is that of `l` plus `p ^ l.length` times an
integer `k` starts with `l`, and the rest has number `k`. -/
private theorem exists_eq_append_of_wordCode_eq {p : ℕ} (hp : ∀ a : α, encode a + 1 < p)
    (l v : List α) (k : ℤ) (h : (wordCode p v : ℤ) = wordCode p l + p ^ l.length * k) :
    ∃ w, v = l ++ w ∧ (wordCode p w : ℤ) = k := by
  have hmod (a : α) (n : ℤ) : (encode a + 1 + p * n) % p = encode a + 1 := by
    have := hp a
    rw [Int.add_mul_emod_self_left, Int.emod_eq_of_lt (by omega) (by omega)]
  have hcons (a : α) (w : List α) : (wordCode p (a :: w) : ℤ) = encode a + 1 + p * wordCode p w :=
    by simp [wordCode]
  induction l generalizing v with
  | nil => exact ⟨v, rfl, by simpa [wordCode] using h⟩
  | cons a l ih =>
    replace h : (wordCode p v : ℤ) = encode a + 1 + p * (wordCode p l + p ^ l.length * k) := by
      rw [h, hcons, List.length_cons, pow_succ]
      ring
    have h' := congrArg (· % (p : ℤ)) h
    cases v with
    | nil =>
      simp only [hmod] at h'
      simp only [wordCode, List.foldr_nil, Nat.cast_zero, Int.zero_emod] at h'
      omega
    | cons b v =>
      rw [hcons] at h
      simp only [hcons, hmod] at h'
      obtain rfl : b = a := encode_injective (by omega)
      have hp₀ : (p : ℤ) ≠ 0 := by
        have := hp b
        omega
      obtain ⟨w, rfl, hw⟩ := ih v (mul_left_cancel₀ hp₀ (add_left_cancel h))
      exact ⟨w, rfl, hw⟩

private theorem wordCode_injective {p : ℕ} (hp : ∀ a : α, encode a + 1 < p) :
    Function.Injective (wordCode p : List α → ℕ) := fun v l h ↦ by
  obtain ⟨w, rfl, hw⟩ := exists_eq_append_of_wordCode_eq hp l v 0 (by rw [h]; simp)
  cases w with
  | nil => simp
  | cons a w =>
    change ((encode a + 1 + p * wordCode p w : ℕ) : ℤ) = 0 at hw
    omega

end Code

/-! ### Two-stack rules -/

section StackRules

variable {α : Type} [Fintype α] {R : List (Rule α)}

/-- The rule `((l₁, l₂), (r₁, r₂))` replaces the top `l₁` of a first stack by `r₁` and the top `l₂`
of a second stack by `r₂`. -/
private abbrev StackRule (α : Type) := (List α × List α) × (List α × List α)

/-- The two-stack rules of a rewriting system `R`: move a letter from the first stack to the second,
or apply a rule of `R` at the top of the second stack. The first stack holds the left part of a
word, last letter on top, and the second stack holds the right part. -/
private noncomputable def stackRules (R : List (Rule α)) : List (StackRule α) :=
  (Finset.univ : Finset α).toList.map (fun a ↦ (([a], []), ([], [a]))) ++
    R.map fun r ↦ (([], r.1), ([], r.2))

private theorem forall_mem_stackRules {D : StackRule α → Prop} :
    (∀ e ∈ stackRules R, D e) ↔ (∀ a, D (([a], []), ([], [a]))) ∧
      ∀ r ∈ R, D (([], r.1), ([], r.2)) := by
  rw [stackRules, List.forall_mem_append, List.forall_mem_map, List.forall_mem_map]
  simp only [Finset.mem_toList, Finset.mem_univ, true_imp_iff]

/-- A property of two stacks that no rule of `stackRules R` changes takes the same value at any two
words equivalent under `R`, each word on the second stack with the first stack empty. -/
private theorem iff_of_eqvGen {D : List α → List α → Prop}
    (hD : ∀ e ∈ stackRules R, ∀ u v, D (e.1.1 ++ u) (e.1.2 ++ v) ↔ D (e.2.1 ++ u) (e.2.2 ++ v))
    {w w' : List α} (h : EqvGen (Step R) w w') : D [] w ↔ D [] w' := by
  obtain ⟨hs, hr⟩ := forall_mem_stackRules.1 hD
  have key (u x v : List α) : D x (u ++ v) ↔ D (u.reverse ++ x) v := by
    induction u generalizing x with
    | nil => rfl
    | cons a u ih =>
      rw [List.reverse_cons, List.append_assoc, List.cons_append]
      exact (hs a x (u ++ v)).symm.trans (ih _)
  induction h with
  | rel x y h =>
    obtain ⟨u, v, h⟩ := h
    rw [List.append_assoc, List.append_assoc, key u, key u]
    exact hr _ h _ _
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

end StackRules

/-! ### Relations for the two-stack rules -/

section Relations

variable {α : Type} [Encodable α] {G : Type} [Group G]

/-- The numbers of the words on two stacks. -/
private def codes (p : ℕ) (s : List α × List α) : ℕ × ℕ := (wordCode p s.1, wordCode p s.2)

/-- The powers of `p` whose exponents are the heights of two stacks. -/
private def weights (p : ℕ) (s : List α × List α) : ℕ × ℕ := (p ^ s.1.length, p ^ s.2.length)

private theorem codes_append (p : ℕ) (s u : List α × List α) :
    codes p (s.1 ++ u.1, s.2 ++ u.2) = codes p s + weights p s * codes p u :=
  Prod.ext (wordCode_append p s.1 u.1) (wordCode_append p s.2 u.2)

/-- The translation by `u`, in the variables `x₂` and `x₃`. -/
private def translation (x : ℕ → G) (u : ℕ × ℕ) : G := x 2 ^ u.1 * x 3 ^ u.2

/-- The conjugate of the variable `x₀` by the translation by `u`. -/
private def latticePoint (x : ℕ → G) (u : ℕ × ℕ) : G :=
  translation x u * x 0 * (translation x u)⁻¹

/-- The relations for the two-stack rule `e`, whose own variable has index `encode e + 4`. -/
private structure RuleRelations (p : ℕ) (x : ℕ → G) (e : StackRule α) : Prop where
  fst : SemiconjBy (x (encode e + 4)) (x 2 ^ (weights p e.1).1) (x 2 ^ (weights p e.2).1)
  snd : SemiconjBy (x (encode e + 4)) (x 3 ^ (weights p e.1).2) (x 3 ^ (weights p e.2).2)
  base : SemiconjBy (x (encode e + 4)) (latticePoint x (codes p e.1)) (latticePoint x (codes p e.2))
  comm : Commute (x 1) (x (encode e + 4))

private theorem translation_add {x : ℕ → G} (h : Commute (x 2) (x 3)) (u v : ℕ × ℕ) :
    translation x (u + v) = translation x v * translation x u := by
  simp only [translation, add_comm u v, Prod.fst_add, Prod.snd_add, pow_add]
  exact ((h.symm.pow_pow v.2 u.1).mul_mul_mul_comm _ _).symm

/-- Under the relations for a two-stack rule `e`, applying `e` to two stacks does not change whether
the lattice point of their numbers commutes with `x₁`. -/
private theorem RuleRelations.commute_iff {p : ℕ} {x : ℕ → G} {e : StackRule α}
    (he : RuleRelations p x e) (h : Commute (x 2) (x 3)) (u v : List α) :
    Commute (latticePoint x (codes p (e.1.1 ++ u, e.1.2 ++ v))) (x 1) ↔
      Commute (latticePoint x (codes p (e.2.1 ++ u, e.2.2 ++ v))) (x 1) := by
  have ht : SemiconjBy (x (encode e + 4)) (translation x (weights p e.1 * codes p (u, v)))
      (translation x (weights p e.2 * codes p (u, v))) := by
    simp only [translation, Prod.fst_mul, Prod.snd_mul, pow_mul]
    exact (he.fst.pow_right _).mul_right (he.snd.pow_right _)
  have hp (s : List α × List α) : latticePoint x (codes p (s.1 ++ u, s.2 ++ v)) =
      translation x (weights p s * codes p (u, v)) * latticePoint x (codes p s) *
        (translation x (weights p s * codes p (u, v)))⁻¹ := by
    rw [codes_append p s (u, v), latticePoint, latticePoint, translation_add h]
    group
  have hs := (ht.mul_right he.base).mul_right ht.inv_right
  rw [← hp, ← hp] at hs
  rw [← Commute.conj_iff (x (encode e + 4)), mul_inv_eq_of_eq_mul hs.eq,
    mul_inv_eq_of_eq_mul he.comm.symm.eq]

end Relations

/-! ### The sentences -/

section Sentences

variable {G : Type} [Group G]

private theorem evalWord_append (x : ℕ → G) (v w : Word) :
    evalWord x (v ++ w) = evalWord x v * evalWord x w := by
  simp only [evalWord, ← FreeGroup.mul_mk, map_mul]

private theorem evalWord_replicate (x : ℕ → G) (i n : ℕ) (b : Bool) :
    evalWord x (List.replicate n (i, b)) = (cond b (x i) (x i)⁻¹) ^ n := by
  simp [evalWord, FreeGroup.lift_mk]

private theorem evalWord_singleton (x : ℕ → G) (i : ℕ) (b : Bool) :
    evalWord x [(i, b)] = cond b (x i) (x i)⁻¹ := by
  simpa using evalWord_replicate x i 1 b

private theorem evalWord_invRev (x : ℕ → G) (w : Word) :
    evalWord x (FreeGroup.invRev w) = (evalWord x w)⁻¹ := by
  rw [evalWord, ← FreeGroup.inv_mk, map_inv, evalWord]

/-- A word that is trivial exactly when conjugation by the variable of index `i` carries `v` to
`w`. -/
private def conjWord (i : ℕ) (v w : Word) : Word :=
  [(i, true)] ++ v ++ [(i, false)] ++ FreeGroup.invRev w

private theorem evalWord_conjWord (x : ℕ → G) (i : ℕ) (v w : Word) :
    evalWord x (conjWord i v w) = 1 ↔ SemiconjBy (x i) (evalWord x v) (evalWord x w) := by
  simp only [conjWord, evalWord_append, evalWord_singleton, evalWord_invRev, Bool.cond_true,
    Bool.cond_false]
  rw [mul_inv_eq_one, mul_inv_eq_iff_eq_mul]
  rfl

/-- A word with value `latticePoint x u`. -/
private def pointWord (u : ℕ × ℕ) : Word :=
  List.replicate u.1 (2, true) ++ List.replicate u.2 (3, true) ++ [(0, true)] ++
    (List.replicate u.2 (3, false) ++ List.replicate u.1 (2, false))

private theorem evalWord_pointWord (x : ℕ → G) (u : ℕ × ℕ) :
    evalWord x (pointWord u) = latticePoint x u := by
  simp only [pointWord, evalWord_append, evalWord_replicate, evalWord_singleton, Bool.cond_true,
    Bool.cond_false, latticePoint, translation, mul_inv_rev, inv_pow]

/-- A word that is trivial exactly when the lattice point `(0, n)` commutes with `x₁`. -/
private def testWord (n : ℕ) : Word := conjWord 1 (pointWord (0, n)) (pointWord (0, n))

private theorem evalWord_testWord (x : ℕ → G) (n : ℕ) :
    evalWord x (testWord n) = 1 ↔ Commute (latticePoint x (0, n)) (x 1) := by
  rw [testWord, evalWord_conjWord, evalWord_pointWord]
  exact Commute.symm_iff

variable {α : Type} [Encodable α]

/-- Words that are all trivial exactly when `RuleRelations p x e` holds. -/
private def ruleWords (p : ℕ) (e : StackRule α) : List Word :=
  [conjWord (encode e + 4) (List.replicate (weights p e.1).1 (2, true))
      (List.replicate (weights p e.2).1 (2, true)),
    conjWord (encode e + 4) (List.replicate (weights p e.1).2 (3, true))
      (List.replicate (weights p e.2).2 (3, true)),
    conjWord (encode e + 4) (pointWord (codes p e.1)) (pointWord (codes p e.2)),
    conjWord 1 [(encode e + 4, true)] [(encode e + 4, true)]]

private theorem forall_mem_ruleWords {p : ℕ} {e : StackRule α} {x : ℕ → G} :
    (∀ w ∈ ruleWords p e, evalWord x w = 1) ↔ RuleRelations p x e := by
  simp only [ruleWords, List.forall_mem_cons, evalWord_conjWord, evalWord_replicate,
    evalWord_pointWord, evalWord_singleton, Bool.cond_true]
  exact ⟨fun h ↦ ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩,
    fun h ↦ ⟨h.fst, h.snd, h.base, h.comm, by simp⟩⟩

variable [Fintype α]

/-- Words that are all trivial exactly when `x₂` and `x₃` commute and the relations for every
two-stack rule of `R` hold. -/
private noncomputable def premises (p : ℕ) (R : List (Rule α)) : List Word :=
  conjWord 2 [(3, true)] [(3, true)] :: (stackRules R).flatMap (ruleWords p)

private theorem forall_mem_premises {p : ℕ} {R : List (Rule α)} {x : ℕ → G} :
    (∀ w ∈ premises p R, evalWord x w = 1) ↔
      Commute (x 2) (x 3) ∧ ∀ e ∈ stackRules R, RuleRelations p x e := by
  simp only [premises, List.forall_mem_cons, List.forall_mem_flatMap, forall_mem_ruleWords,
    evalWord_conjWord, evalWord_singleton, Bool.cond_true]
  rfl

/-- The universal sentence saying that, if all words of `premises p R` are trivial and the lattice
point of the number of `w'` commutes with `x₁`, then so does the lattice point of the number of
`w`. -/
private noncomputable def sentence (p : ℕ) (R : List (Rule α)) (w w' : List α) :
    UniversalSentence :=
  [(true, testWord (wordCode p w)) :: (false, testWord (wordCode p w')) ::
    (premises p R).map (Prod.mk false)]

private theorem holdsIn_iff (vs : List Word) (v w : Word) :
    UniversalSentence.HoldsIn [(true, w) :: (false, v) :: vs.map (Prod.mk false)] G ↔
      ∀ x : ℕ → G, (∀ u ∈ vs, evalWord x u = 1) → evalWord x v = 1 → evalWord x w = 1 := by
  constructor
  · intro h x hvs hv
    obtain ⟨l, hl, h⟩ := h x _ (List.mem_singleton.2 rfl)
    rcases List.mem_cons.1 hl with rfl | hl
    · exact h.2 rfl
    rcases List.mem_cons.1 hl with rfl | hl
    · exact absurd (h.1 hv) (by simp)
    obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hl
    exact absurd (h.1 (hvs u hu)) (by simp)
  · intro h x c hc
    rw [List.mem_singleton] at hc
    subst hc
    by_cases hvs : ∀ u ∈ vs, evalWord x u = 1
    · by_cases hv : evalWord x v = 1
      · exact ⟨(true, w), by simp, by simp [h x hvs hv]⟩
      · exact ⟨(false, v), by simp, by simp [hv]⟩
    · push Not at hvs
      obtain ⟨u, hu, hne⟩ := hvs
      exact ⟨(false, u), by simp [hu], by simp [hne]⟩

end Sentences

/-! ### Correctness of the reduction -/

section Reduction

variable {α : Type} [Encodable α]

/-- The sentence for two equivalent words holds in every soluble group. -/
private theorem holds_of_eqvGen [Fintype α] {p : ℕ} {R : List (Rule α)} {w w' : List α}
    (h : EqvGen (Step R) w w') : solubleGroupsUniversalTheory (sentence p R w w') := by
  intro G _ _
  rw [sentence, holdsIn_iff]
  intro x hx hw'
  rw [forall_mem_premises] at hx
  rw [evalWord_testWord] at hw' ⊢
  exact (iff_of_eqvGen (D := fun u v ↦ Commute (latticePoint x (codes p (u, v))) (x 1))
    (fun e he u v ↦ (hx.2 e he).commute_iff hx.1 u v) h).2 hw'

/-- A pair of naturals as a lattice point. -/
private def toLattice (u : ℕ × ℕ) : ℤ × ℤ := (u.1, u.2)

/-- The lattice points of the pairs of stacks with property `C`. -/
private def codeSet (p : ℕ) (C : List α → List α → Prop) : Set (ℤ × ℤ) :=
  {z | ∃ u v, C u v ∧ z = toLattice (codes p (u, v))}

/-- If `C` is kept when the tops `s` of two stacks are replaced by `s'`, then `codeSet p C` is kept
by the corresponding move of lattice points. -/
private theorem mem_codeSet_of_mem {p : ℕ} (hp : ∀ a : α, encode a + 1 < p)
    {C : List α → List α → Prop} {s s' : List α × List α}
    (h : ∀ u v, C (s.1 ++ u) (s.2 ++ v) → C (s'.1 ++ u) (s'.2 ++ v)) (k : ℤ × ℤ)
    (hk : toLattice (codes p s) + toLattice (weights p s) * k ∈ codeSet p C) :
    toLattice (codes p s') + toLattice (weights p s') * k ∈ codeSet p C := by
  obtain ⟨u, v, hC, hz⟩ := hk
  obtain ⟨u, rfl, hu⟩ := exists_eq_append_of_wordCode_eq hp s.1 u k.1 (by
    simpa [toLattice, codes, weights] using (congrArg Prod.fst hz).symm)
  obtain ⟨v, rfl, hv⟩ := exists_eq_append_of_wordCode_eq hp s.2 v k.2 (by
    simpa [toLattice, codes, weights] using (congrArg Prod.snd hz).symm)
  refine ⟨s'.1 ++ u, s'.2 ++ v, h _ _ hC, ?_⟩
  ext <;> simp [toLattice, codes, weights, wordCode_append, hu, hv]

/-- The sentence for two words that are not equivalent fails in some soluble group. -/
private theorem not_holds_of_not_eqvGen [Fintype α] {p : ℕ} (hp₀ : p ≠ 0)
    (hp : ∀ a : α, encode a + 1 < p) {R : List (Rule α)} {w w' : List α}
    (h : ¬ EqvGen (Step R) w w') : ¬ solubleGroupsUniversalTheory (sentence p R w w') := by
  let C (u v : List α) : Prop := EqvGen (Step R) (u.reverse ++ v) w
  have hC : ∀ e ∈ stackRules R, ∀ u v,
      C (e.1.1 ++ u) (e.1.2 ++ v) ↔ C (e.2.1 ++ u) (e.2.2 ++ v) := by
    refine forall_mem_stackRules.2 ⟨fun a u v ↦ by simp [C], fun r hr u v ↦ ?_⟩
    have hst : EqvGen (Step R) (u.reverse ++ (r.1 ++ v)) (u.reverse ++ (r.2 ++ v)) := by
      rw [← List.append_assoc, ← List.append_assoc]
      exact .rel _ _ (.mk _ _ hr)
    exact ⟨fun h ↦ .trans _ _ _ (.symm _ _ hst) h, fun h ↦ .trans _ _ _ hst h⟩
  have hpow (n : ℕ) : ((p ^ n : ℕ) : ℤ) ≠ 0 := Nat.cast_ne_zero.2 (pow_ne_zero n hp₀)
  obtain ⟨G, _, hG, r, a, q, g, h₁, h₂, h₃, h₄⟩ := exists_isSolvable_latticeMoves
    (fun e : StackRule α ↦ toLattice (codes p e.1)) (fun e ↦ toLattice (codes p e.2))
    (fun e ↦ toLattice (weights p e.1)) (fun e ↦ toLattice (weights p e.2))
    (fun e ↦ ⟨hpow _, hpow _⟩) (fun e ↦ ⟨hpow _, hpow _⟩) (codeSet p C)
  let x : ℕ → G
    | 0 => a
    | 1 => q
    | 2 => r (ofAdd (1, 0))
    | 3 => r (ofAdd (0, 1))
    | n + 4 => ((decode n : Option (StackRule α)).map g).getD 1
  have hx (e : StackRule α) : x (encode e + 4) = g e := by
    change ((decode (encode e) : Option (StackRule α)).map g).getD 1 = g e
    rw [encodek]
    rfl
  have hfst (n : ℕ) : x 2 ^ n = r (ofAdd (n, 0)) := by
    change r (ofAdd (1, 0)) ^ n = _
    rw [← map_pow, ← ofAdd_nsmul]
    simp
  have hsnd (n : ℕ) : x 3 ^ n = r (ofAdd (0, n)) := by
    change r (ofAdd (0, 1)) ^ n = _
    rw [← map_pow, ← ofAdd_nsmul]
    simp
  have hpt (u : ℕ × ℕ) : latticePoint x u =
      r (ofAdd (toLattice u)) * a * (r (ofAdd (toLattice u)))⁻¹ := by
    have : translation x u = r (ofAdd (toLattice u)) := by
      rw [translation, hfst, hsnd, ← map_mul, ← ofAdd_add]
      simp [toLattice]
    rw [latticePoint, this]
  intro hall
  have hw := hall G hG
  rw [sentence, holdsIn_iff] at hw
  have hw := hw x (forall_mem_premises.2 ⟨?_, fun e he ↦ ⟨?_, ?_, ?_, ?_⟩⟩) ?_
  · rw [evalWord_testWord, hpt] at hw
    exact (h₄ _).1 hw ⟨[], w, .refl _, rfl⟩
  · exact (Commute.all (ofAdd (1, 0)) (ofAdd (0, 1))).map r
  · rw [hx, hfst, hfst]
    simpa [toLattice] using h₁ e (1, 0)
  · rw [hx, hsnd, hsnd]
    simpa [toLattice] using h₁ e (0, 1)
  · rw [hx, hpt, hpt]
    exact h₃ e fun k ↦ ⟨mem_codeSet_of_mem hp (fun u v ↦ (hC e he u v).1) k,
      mem_codeSet_of_mem hp (fun u v ↦ (hC e he u v).2) k⟩
  · rw [hx]
    exact h₂ e
  · rw [evalWord_testWord, hpt]
    refine (h₄ _).2 ?_
    rintro ⟨u, v, huv, hz⟩
    obtain rfl : [] = u := wordCode_injective hp (Nat.cast_injective (congrArg Prod.fst hz))
    obtain rfl : w' = v := wordCode_injective hp (Nat.cast_injective (congrArg Prod.snd hz))
    exact h (.symm _ _ huv)

end Reduction

/-! ### Computability of the reduction -/

private theorem primrec_wordCode {α : Type} [Primcodable α] (p : ℕ) :
    Primrec (wordCode p : List α → ℕ) :=
  Primrec.list_foldr Primrec.id (Primrec.const 0) (Primrec.nat_add.comp
    (Primrec.succ.comp (Primrec.encode.comp (Primrec.fst.comp Primrec.snd)))
    (Primrec.nat_mul.comp (Primrec.const p) (Primrec.snd.comp Primrec.snd))).to₂

private theorem primrec_testWord : Primrec testWord := by
  have hr (c : ℕ × Bool) : Primrec fun n ↦ List.replicate n c :=
    (Primrec.list_map Primrec.list_range (Primrec.const c).to₂).of_eq fun n ↦ by simp
  have hpt : Primrec fun n ↦ pointWord (0, n) :=
    Primrec.list_append.comp (Primrec.list_append.comp (Primrec.list_append.comp
      (Primrec.const _) (hr _)) (Primrec.const _))
      (Primrec.list_append.comp (hr _) (Primrec.const _))
  exact Primrec.list_append.comp (Primrec.list_append.comp (Primrec.list_append.comp
    (Primrec.const _) hpt) (Primrec.const _)) (Primrec.list_reverse.comp
      (Primrec.list_map hpt (Primrec.pair (Primrec.fst.comp Primrec.snd)
        (Primrec.not.comp (Primrec.snd.comp Primrec.snd))).to₂))

private theorem primrec_sentence {α : Type} [Primcodable α] [Fintype α] (p : ℕ)
    (R : List (Rule α)) :
    Primrec fun w : List α × List α ↦ sentence p R w.1 w.2 := by
  have ht (b : Bool) {f : List α × List α → List α} (hf : Primrec f) :
      Primrec fun w ↦ (b, testWord (wordCode p (f w))) :=
    Primrec.pair (Primrec.const b) (primrec_testWord.comp ((primrec_wordCode p).comp hf))
  exact Primrec.list_cons.comp (Primrec.list_cons.comp (ht true Primrec.fst)
    (Primrec.list_cons.comp (ht false Primrec.snd) (Primrec.const _))) (Primrec.const [])

/-- **The universal theory of soluble groups is undecidable.** Code a universal sentence of the
language of groups in conjunctive normal form, as a finite list of clauses, each a finite list of
literals $w = 1$ and $w \ne 1$, with $w$ a word in the variables $x_0, x_1, \dots$ and their
inverses. The sentence holds in a group when, for all values of the variables, each clause has a
true literal. The set of codes of the sentences that hold in every soluble group, that is, in every
group of finite derived length, is not computable: no algorithm decides, from the code of a
universal sentence, whether the sentence holds in all soluble groups.

Sources:
- E. I. Khukhro and V. D. Mazurov (eds.), Unsolved Problems in Group Theory: The Kourovka Notebook,
  21st issue (2026), Archive of Solved Problems, Problem 1.30 (M. I. Kargapolov)
  (not read; unverified).
- O. G. Kharlampovich, A finitely presented solvable group with unsolvable word problem,
  *Math. USSR-Izv.* 19 (1982), 151-169. -/
public theorem solubleGroupsUniversalTheoryDecidable_refuted :
    ¬ solubleGroupsUniversalTheoryDecidable := by
  intro h
  obtain ⟨α, _, _, R, hR⟩ := Cslib.Decidability.exists_not_tm2Decidable_eqvGen
  let p : ℕ := (Finset.univ : Finset α).sup encode + 2
  have hp (a : α) : encode a + 1 < p := by
    have := Finset.le_sup (f := encode) (Finset.mem_univ a)
    omega
  refine hR (Cslib.Decidability.tm2Decidable_iff_computablePred.2
    (ComputablePred.computable_of_manyOneReducible
      ⟨fun w ↦ sentence p R w.1 w.2, (primrec_sentence p R).to_comp,
        fun w ↦ ⟨holds_of_eqvGen, fun hw ↦ ?_⟩⟩ h))
  by_contra hn
  exact not_holds_of_not_eqvGen (by omega) hp hn hw

end MathlibExt.GroupTheory.UniversalTheorySolubleGroupsKourovka1Problem30Wanted
