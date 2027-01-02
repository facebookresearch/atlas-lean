/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Brauer's splitting field theorem

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.

Attribution and modification notice (Apache License 2.0, Section 4):
taken from leanprover/lean-eval at commit
38361be884302c7edce1908c4aef8296eb2cb27e, module
`LeanEval.RepresentationTheory.BrauerSplittingField` — brauer_splitting_field (manifest
`manifests/problems/brauer_splitting_field.toml`, rev 1, submitter Kim Morrison, status archived)
—
distributed under the Apache License, Version 2.0. lean-eval ships no
`NOTICE` file. Changes made: converted each `@[eval_problem]` theorem
into a Batteries `theorem_wanted` (data/instance holes into
`def_wanted`), replaced `EvalTools.Markers` with
`Batteries.Util.ProofWanted`, inlined any `LeanEval` helper modules,
and placed the declarations in the `MathlibExt.GroupTheory.BrauerSplittingFieldWanted` namespace.
Mathematical
statements are unchanged. Source: R. Brauer, On the representation of a group of order g in the
field of g-th roots of unity, Amer. J. Math. 67 (1945), 461–471.
-/
module

public import Mathlib.RepresentationTheory.Character
public import Mathlib.NumberTheory.Cyclotomic.Basic
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.RepresentationTheory.Maschke
import MathlibExt.RepresentationTheory.BaseChange
import MathlibExt.RepresentationTheory.BrauerInduction
import MathlibExt.RepresentationTheory.InducedCharacter

/-!
# Brauer's splitting field theorem

Brauer induction gives `χ_V = χ_P - χ_N`, where `P` and `N` are realized over `K = ℚ(ζₙ)`:
the linear characters used in the induction formula take values among the roots of unity in `K`.
For a simple summand `S` of `N`, the character pairing gives
`dim Hom(S, P) - dim Hom(S, N) = dim Hom(ℂ ⊗ S, V) ≥ 0`. Thus `S` also embeds in `P`.
Maschke's theorem splits off `S` on both sides; induction embeds all of `N` in `P`.
The complement is a `K`-model of `V`, since its complexification has character `χ_V`.
-/

namespace MathlibExt.GroupTheory.BrauerSplittingFieldWanted.RepresentationTheory

open Representation Module
open scoped TensorProduct MatrixGroups

noncomputable section

variable {G K : Type} [Group G] [Fintype G] [Field K] [CharZero K] [Algebra K ℂ]

private def characters (K G : Type) [Field K] [Group G] [Algebra K ℂ] : AddSubmonoid (G → ℂ) where
  carrier := {χ | ∃ (W : Type) (_ : AddCommGroup W) (_ : Module K W) (_ : FiniteDimensional K W)
    (σ : Representation K G W), ∀ g, algebraMap K ℂ (σ.character g) = χ g}
  zero_mem' := by
    refine ⟨Fin 0 → K, inferInstance, inferInstance, inferInstance,
      Representation.trivial K G _, ?_⟩
    intro g
    simp [Representation.character, Representation.trivial]
  add_mem' := by
    rintro χ ψ ⟨W, _, _, _, σ, hσ⟩ ⟨U, _, _, _, τ, hτ⟩
    refine ⟨W × U, inferInstance, inferInstance, inferInstance, σ.prod τ, fun g ↦ ?_⟩
    change algebraMap K ℂ (LinearMap.trace K _ ((σ g).prodMap (τ g))) = χ g + ψ g
    rw [LinearMap.trace_prodMap', map_add, ← hσ, ← hτ]
    rfl

open scoped Classical in
private theorem induced_mem (H : Subgroup G) (ψ : H →* ℂˣ)
    (hroot : ∀ z : ℂ, z ^ Monoid.exponent G = 1 → z ∈ (algebraMap K ℂ).range) :
    ClassFunction.induced H (fun x ↦ if hx : x ∈ H then (ψ ⟨x, hx⟩ : ℂ) else 0) ∈
      characters K G := by
  have hp (x : H) : x ^ Monoid.exponent G = 1 := Subtype.ext (Monoid.pow_exponent_eq_one (x : G))
  have hval (x : H) : (ψ x : ℂ) ∈ (algebraMap K ℂ).range := by
    apply hroot
    rw [← Units.val_pow_eq_pow_val, ← map_pow, hp, map_one, Units.val_one]
  choose f hf using hval
  let θ : H →* K := {
    toFun := f
    map_one' := (algebraMap K ℂ).injective (by simp [hf])
    map_mul' := fun x y ↦ (algebraMap K ℂ).injective (by simp [hf]) }
  let τ : Representation K H K := (algebraMap K (Module.End K K)).toMonoidHom.comp θ
  have ht (x : H) : algebraMap K ℂ (τ.character x) = (ψ x : ℂ) := by
    change algebraMap K ℂ (LinearMap.trace K K (θ x • LinearMap.id)) = _
    simpa [θ] using hf x
  let _ := Fintype.ofFinite (InducedCharacter.RightCosets H)
  refine ⟨IndV H.subtype τ, inferInstance, inferInstance, (finrank_ind_and_character τ).1,
    ind H.subtype τ, fun g ↦ ?_⟩
  rw [InducedCharacter.character_ind_eq_induced, ClassFunction.induced_apply,
    ClassFunction.induced_apply, map_mul, map_inv₀, map_natCast, map_sum]
  congr 1
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  split_ifs <;> first | exact ht _ | exact map_zero _

omit [Fintype G] in
private theorem virtual_character [Finite G] {V : Type} [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V]
    (ρ : Representation ℂ G V)
    (hroot : ∀ z : ℂ, z ^ Monoid.exponent G = 1 → z ∈ (algebraMap K ℂ).range) :
    ∃ P ∈ characters K G, ∃ N ∈ characters K G, ρ.character + N = P := by
  classical
  let _ := Fintype.ofFinite G
  let b := Module.finBasis ℂ V
  let R := ((LinearMap.toMatrixAlgEquiv b).toMonoidHom.comp ρ).toHomUnits
  obtain ⟨k, H, ψ, a, h⟩ := BrauerInduction.exists_trace_eq_sum_zsmul_induced R
  let χ (i : Fin k) := ClassFunction.induced (H i)
    (fun x ↦ if hx : x ∈ H i then (ψ i ⟨x, hx⟩ : ℂ) else 0)
  have hχ (i) : χ i ∈ characters K G := induced_mem (H i) (ψ i) hroot
  refine ⟨∑ i, (a i).toNat • χ i, (characters K G).sum_mem fun i _ ↦
    (characters K G).nsmul_mem (hχ i) _, ∑ i, (-a i).toNat • χ i,
    (characters K G).sum_mem fun i _ ↦ (characters K G).nsmul_mem (hχ i) _, ?_⟩
  funext g
  have he := h g
  change (LinearMap.toMatrix b b (ρ g)).trace = ∑ i, (a i : ℂ) * χ i g at he
  rw [← LinearMap.trace_eq_matrix_trace] at he
  change ρ.character g + _ = _
  rw [show ρ.character g = _ from he]
  simp only [Finset.sum_apply, nsmul_eq_mul, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  change (a i : ℂ) * χ i g + ((-a i).toNat : ℂ) * χ i g = ((a i).toNat : ℂ) * χ i g
  rw [← add_mul]
  congr 1
  exact_mod_cast (show a i + ((-a i).toNat : ℤ) = (a i).toNat by omega)

private abbrev GA (K G : Type) [Field K] := MonoidAlgebra K G

section Actions

variable {M N : Type} [AddCommGroup M] [Module K M] [Module (GA K G) M]
  [IsScalarTower K (GA K G) M] [AddCommGroup N] [Module K N] [Module (GA K G) N]
  [IsScalarTower K (GA K G) N]

private def actEquiv (e : M ≃ₗ[GA K G] N) :
    (ofModule' (k := K) (G := G) M).Equiv (ofModule' (k := K) (G := G) N) :=
  .mk (e.restrictScalars K) fun g ↦ LinearMap.ext fun x ↦ e.map_smul (MonoidAlgebra.of K G g) x

private def originalEquiv {X : Type} [AddCommGroup X] [Module K X] (σ : Representation K G X) :
    (ofModule' (k := K) (G := G) σ.asModule).Equiv σ :=
  .mk σ.asModuleEquiv fun g ↦ LinearMap.ext fun x ↦ by
    change σ.asModuleEquiv (MonoidAlgebra.of K G g • x) = _
    rw [Representation.asModuleEquiv_map_smul, Representation.asAlgebraHom_of]
    rfl

omit [Fintype G] [CharZero K] [Algebra K ℂ] in
private theorem finite_submodule [FiniteDimensional K M] (S : Submodule (GA K G) M) :
    FiniteDimensional K S :=
  FiniteDimensional.of_injective (S.subtype.restrictScalars K) S.subtype_injective

omit [Fintype G] [CharZero K] [Algebra K ℂ] in
private theorem split_character [FiniteDimensional K M] [FiniteDimensional K N]
    {P : Type} [AddCommGroup P] [Module K P] [Module (GA K G) P] [IsScalarTower K (GA K G) P]
    (e : (M × N) ≃ₗ[GA K G] P) (g : G) : (ofModule' (k := K) (G := G) P).character g =
      (ofModule' (k := K) (G := G) M).character g +
        (ofModule' (k := K) (G := G) N).character g := by
  rw [← char_iso (actEquiv e)]
  exact LinearMap.trace_prodMap'
    (ofModule' (k := K) (G := G) M g) (ofModule' (k := K) (G := G) N g)

end Actions

private theorem mapped_pair {X Y : Type} [AddCommGroup X] [Module K X] [FiniteDimensional K X]
    [AddCommGroup Y] [Module K Y] [FiniteDimensional K Y]
    (σ : Representation K G X) (τ : Representation K G Y) :
    (finrank K (σ.IntertwiningMap τ) : ℂ) = (Nat.card G : ℂ)⁻¹ *
      ∑ g, algebraMap K ℂ (τ.character g) * algebraMap K ℂ (σ.character g⁻¹) := by
  let _ := invertibleOfNonzero (Nat.cast_ne_zero.mpr Nat.card_pos.ne' : (Nat.card G : K) ≠ 0)
  simpa using congrArg (algebraMap K ℂ) (card_inv_mul_sum_char_mul_char_eq_finrank σ τ).symm

attribute [local instance] finite_submodule

section Cancellation

omit [Fintype G]
variable [Finite G]

private theorem rank_le {S N P V : Type} [AddCommGroup S] [Module K S] [FiniteDimensional K S]
    [AddCommGroup N] [Module K N] [FiniteDimensional K N]
    [AddCommGroup P] [Module K P] [FiniteDimensional K P]
    [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] (s : Representation K G S)
    (n : Representation K G N) (p : Representation K G P) (ρ : Representation ℂ G V)
    (h : ∀ g, algebraMap K ℂ (p.character g) = algebraMap K ℂ (n.character g) + ρ.character g) :
    finrank K (s.IntertwiningMap n) ≤ finrank K (s.IntertwiningMap p) := by
  let _ := Fintype.ofFinite G
  let _ := invertibleOfNonzero (Nat.cast_ne_zero.mpr Nat.card_pos.ne' : (Nat.card G : ℂ) ≠ 0)
  have hs (g : G) : (s.baseChange ℂ).character g = algebraMap K ℂ (s.character g) :=
    (finrank_baseChange_and_trace (L := ℂ) s).2 g
  have he : (finrank K (s.IntertwiningMap p) : ℂ) = (finrank K (s.IntertwiningMap n) : ℂ) +
      (finrank ℂ ((s.baseChange ℂ).IntertwiningMap ρ) : ℂ) := by
    rw [mapped_pair s p, mapped_pair s n, ← card_inv_mul_sum_char_mul_char_eq_finrank]
    simp only [h, hs, add_mul, Finset.sum_add_distrib, mul_add]
  exact Nat.le.intro (by exact_mod_cast he.symm)

private theorem embeds {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (ρ : Representation ℂ G V) (d : ℕ) : ∀ (N P : Type) [AddCommGroup N] [Module K N]
    [Module (GA K G) N] [IsScalarTower K (GA K G) N] [FiniteDimensional K N]
    [AddCommGroup P] [Module K P] [Module (GA K G) P] [IsScalarTower K (GA K G) P]
    [FiniteDimensional K P], finrank K N ≤ d →
    (∀ g, algebraMap K ℂ ((ofModule' (k := K) (G := G) P).character g) =
      algebraMap K ℂ ((ofModule' (k := K) (G := G) N).character g) + ρ.character g) →
    ∃ f : N →ₗ[GA K G] P, Function.Injective f := by
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    intro N P _ _ _ _ _ _ _ _ _ _ hd h
    rcases subsingleton_or_nontrivial N with hN | hN
    · exact ⟨0, fun _ _ _ ↦ Subsingleton.elim _ _⟩
    obtain ⟨S, hS⟩ := IsSemisimpleModule.exists_simple_submodule (GA K G) N
    have : Nontrivial S := IsSimpleModule.nontrivial (GA K G) S
    let s := ofModule' (k := K) (G := G) S
    let n := ofModule' (k := K) (G := G) N
    let p := ofModule' (k := K) (G := G) P
    let i : s.IntertwiningMap n :=
      ⟨S.subtype.restrictScalars K, fun _ ↦ LinearMap.ext fun _ ↦ rfl⟩
    have hi : i ≠ 0 := by
      obtain ⟨x, hx⟩ := exists_ne (0 : S)
      exact fun he ↦ hx (Subtype.ext (congrArg (fun t : s.IntertwiningMap n ↦ t x) he))
    have := nontrivial_of_ne i 0 hi
    have hp := (Module.finrank_pos (R := K) (M := s.IntertwiningMap n)).trans_le (rank_le s n p ρ h)
    have := (Module.finrank_pos_iff (R := K)).mp hp
    obtain ⟨j, hj⟩ := exists_ne (0 : s.IntertwiningMap p)
    let f : S →ₗ[GA K G] P := MonoidAlgebra.equivariantOfLinearOfComm j.toLinearMap
      (IntertwiningMap.isIntertwining _ _ j)
    have hf : Function.Injective f := by
      apply LinearMap.ker_eq_bot.mp
      rcases eq_bot_or_eq_top (LinearMap.ker f) with h₀ | h₁
      · exact h₀
      · exact (hj (IntertwiningMap.ext (LinearMap.ext fun x ↦
          LinearMap.congr_fun (LinearMap.ker_eq_top.mp h₁) x))).elim
    obtain ⟨N', hn⟩ := exists_isCompl S
    obtain ⟨P', hp'⟩ := exists_isCompl (LinearMap.range f)
    let en := Submodule.prodEquivOfIsCompl S N' hn
    let ep := ((LinearEquiv.ofInjective f hf).prodCongr (LinearEquiv.refl _ P')).trans
      (Submodule.prodEquivOfIsCompl _ P' hp')
    have hn' := (en.restrictScalars K).finrank_eq
    rw [Module.finrank_prod] at hn'
    have hs' : 0 < finrank K S := Module.finrank_pos
    obtain ⟨j', hj'⟩ := ih (finrank K N') (by omega) N' P' le_rfl fun g ↦ by
      have hg := h g
      rw [split_character ep, split_character en, map_add, map_add, add_assoc] at hg
      exact add_left_cancel hg
    let F := ep.toLinearMap ∘ₗ ((LinearMap.id (R := GA K G) (M := S)).prodMap j') ∘ₗ
      en.symm.toLinearMap
    exact ⟨F, ep.injective.comp ((Function.Injective.prodMap Function.injective_id hj').comp
      en.symm.injective)⟩

private theorem embed_reps {V X Y : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    [AddCommGroup X] [Module K X] [FiniteDimensional K X] [AddCommGroup Y] [Module K Y]
    [FiniteDimensional K Y] (ρ : Representation ℂ G V) (n : Representation K G X)
    (p : Representation K G Y) (h : ∀ g, algebraMap K ℂ (p.character g) =
      algebraMap K ℂ (n.character g) + ρ.character g) :
    ∃ f : n.asModule →ₗ[GA K G] p.asModule, Function.Injective f := by
  have := n.asModuleEquiv.symm.finiteDimensional
  have := p.asModuleEquiv.symm.finiteDimensional
  apply embeds ρ (finrank K n.asModule) _ _ le_rfl
  simpa only [char_iso (originalEquiv n), char_iso (originalEquiv p)] using h

private theorem equiv_of_chars {X Y : Type} [AddCommGroup X] [Module ℂ X] [FiniteDimensional ℂ X]
    [AddCommGroup Y] [Module ℂ Y] [FiniteDimensional ℂ Y] (s : Representation ℂ G X)
    (t : Representation ℂ G Y) (h : ∀ g, s.character g = t.character g) : Nonempty (s.Equiv t) := by
  let z := Representation.trivial ℂ G (Fin 0 → ℂ)
  have hz (g : G) : z.character g = 0 := by
    simp [z, Representation.character, Representation.trivial]
  obtain ⟨f, hf⟩ := embed_reps z s t fun g ↦ by simp [hz, h]
  have := s.asModuleEquiv.symm.finiteDimensional
  have := t.asModuleEquiv.symm.finiteDimensional
  have hdim : finrank ℂ s.asModule = finrank ℂ t.asModule := by
    rw [s.asModuleEquiv.finrank_eq, t.asModuleEquiv.finrank_eq]
    have he := h 1
    simpa only [Representation.char_one, Nat.cast_inj] using he
  have hsur := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mp
    (show Function.Injective (f.restrictScalars ℂ) from hf)
  exact ⟨(originalEquiv s).symm.trans ((actEquiv (LinearEquiv.ofBijective f ⟨hf, hsur⟩)).trans
    (originalEquiv t))⟩

private theorem effective {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (ρ : Representation ℂ G V) {P N : G → ℂ} (hP : P ∈ characters K G) (hN : N ∈ characters K G)
    (he : ρ.character + N = P) : ρ.character ∈ characters K G := by
  obtain ⟨X, _, _, _, s, hs⟩ := hN
  obtain ⟨Y, _, _, _, t, ht⟩ := hP
  have h (g : G) : algebraMap K ℂ (t.character g) = algebraMap K ℂ (s.character g) +
      ρ.character g := by rw [hs, ht, ← he, Pi.add_apply, add_comm]
  obtain ⟨f, hf⟩ := embed_reps ρ s t h
  have := s.asModuleEquiv.symm.finiteDimensional
  have := t.asModuleEquiv.symm.finiteDimensional
  obtain ⟨W, hW⟩ := exists_isCompl (LinearMap.range f)
  let e := ((LinearEquiv.ofInjective f hf).prodCongr (LinearEquiv.refl _ W)).trans
    (Submodule.prodEquivOfIsCompl _ W hW)
  refine ⟨W, inferInstance, inferInstance, inferInstance, ofModule' (k := K) (G := G) W, fun g ↦ ?_⟩
  have hg := congrArg (algebraMap K ℂ) (split_character e g)
  rw [char_iso (originalEquiv t), char_iso (originalEquiv s), map_add, h] at hg
  exact (add_left_cancel hg).symm

end Cancellation

set_option linter.unusedFintypeInType false in
/-- **Brauer's splitting field theorem.** Let $G$ be a finite group of exponent $n$, let
$K = \mathbb{Q}(\zeta_n)$ be the $n$-th cyclotomic field, and let $\rho$ be a representation of
$G$ on a finite-dimensional complex vector space $V$. Then there are a ring homomorphism
$\varphi \colon K \to \mathbb{C}$, a $K$-vector space $W$ with a representation $\sigma$ of $G$
on $W$, and a $\mathbb{C}$-linear isomorphism $f \colon \mathbb{C} \otimes_K W \to V$, where
$\mathbb{C}$ is regarded as a $K$-algebra via $\varphi$, such that
$f((\mathrm{id}_{\mathbb{C}} \otimes \sigma(g))(x)) = \rho(g)(f(x))$ for all $g \in G$ and all
$x \in \mathbb{C} \otimes_K W$.

Source: For the exponent form stated here, D. V. Pasechnik, *Splitting fields of real irreducible
representations of finite groups* (arXiv:2107.03452v2, Introduction, p. 1, pointing to
I. M. Isaacs, *Character Theory of Finite Groups*, Theorem 10.3). Historical origin (for the
group order rather than the exponent): R. Brauer, *On the Representation of a Group of Order g
in the Field of the g-Th Roots of Unity*, Amer. J. Math. 67 (1945), no. 4, 461–471 (p. 461 and
§7; DOI 10.2307/2371973). Via `leanprover/lean-eval@38361be`, problem
`brauer_splitting_field`. -/
public theorem brauer_splitting_field
    (G : Type) [Group G] [Fintype G]
    (V : Type) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (ρ : Representation ℂ G V) :
    ∃ (φ : CyclotomicField (Monoid.exponent G) ℚ →+* ℂ)
      (W : Type) (_ : AddCommGroup W)
      (_ : Module (CyclotomicField (Monoid.exponent G) ℚ) W)
      (σ : Representation (CyclotomicField (Monoid.exponent G) ℚ) G W),
      letI : Algebra (CyclotomicField (Monoid.exponent G) ℚ) ℂ := φ.toAlgebra
      ∃ (f : (ℂ ⊗[CyclotomicField (Monoid.exponent G) ℚ] W) ≃ₗ[ℂ] V),
        ∀ (g : G) (x : ℂ ⊗[CyclotomicField (Monoid.exponent G) ℚ] W),
          f ((σ g).baseChange ℂ x) = ρ g (f x) := by
  let n := Monoid.exponent G
  let K := CyclotomicField n ℚ
  let φ : K →+* ℂ := (IsAlgClosed.lift (R := ℚ)).toRingHom
  let _ := φ.toAlgebra
  obtain ⟨ζ, hζ⟩ := (CyclotomicField.isCyclotomicExtension n ℚ).exists_isPrimitiveRoot
    (Set.mem_singleton n) (NeZero.ne n)
  have hroot (z : ℂ) (hz : z ^ n = 1) : z ∈ (algebraMap K ℂ).range := by
    obtain ⟨i, -, rfl⟩ := (hζ.map_of_injective φ.injective).eq_pow_of_pow_eq_one hz
    exact ⟨_, map_pow φ ζ i⟩
  obtain ⟨P, hP, N, hN, h⟩ := virtual_character ρ hroot
  obtain ⟨W, _, _, _, σ, hs⟩ := effective ρ hP hN h
  obtain ⟨e⟩ := equiv_of_chars (σ.baseChange ℂ) ρ fun g ↦
    ((finrank_baseChange_and_trace (L := ℂ) σ).2 g).trans (hs g)
  exact ⟨φ, W, inferInstance, inferInstance, σ, e.toLinearEquiv,
    IntertwiningMap.isIntertwining _ _ e.toIntertwiningMap⟩

end

end MathlibExt.GroupTheory.BrauerSplittingFieldWanted.RepresentationTheory
