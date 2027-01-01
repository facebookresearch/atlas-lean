/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Shafarevich's relation-rank bound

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
38361be884302c7edce1908c4aef8296eb2cb27e, module `LeanEval.NumberTheory.ShafarevichRelationRank` —
shafarevich_relation_rank_bound (manifest
`manifests/problems/shafarevich_relation_rank_bound.toml`, rev 1, submitter Kim Morrison, status
active) —
distributed under the Apache License, Version 2.0. lean-eval ships no
`NOTICE` file. Changes made: converted each `@[eval_problem]` theorem
into a Batteries `theorem_wanted` (data/instance holes into
`def_wanted`), replaced `EvalTools.Markers` with
`Batteries.Util.ProofWanted`, inlined any `LeanEval` helper modules,
and placed the declarations in the `MathlibExt.NumberTheory.ShafarevichRelationRankWanted`
namespace. Mathematical
statements are unchanged. Source: D. C. Mayer, *New number fields with known p-class tower*, Tatra
Mt. Math. Publ. 64 (2015), 21–57 (Theorem 5.1, S=∅; arXiv:1510.00565); H. Koch, *Galois Theory of
p-Extensions*, Springer 2002 (Theorems 11.5 and 11.8); I. R. Shafarevich, *Extensions with
prescribed ramification points* (1963). Lean hypothesis:
https://github.com/logical-intelligence/erdos-unit-distance (Hyp_ShafarevichRelationRankBound).
Additional changes: moved the trusted definitions and statement to MathlibExt and supplied
a proof, retaining the original names and statements.
-/
module

public import MathlibExt.NumberTheory.ShafarevichRelationRank.CyclicNorm
import MathlibExt.NumberTheory.NumberField.SemilocalCoinduced

/-!
# Shafarevich's relation-rank bound
-/

/-! ## Counting continuous cohomology classes in degree two -/

section

namespace MathlibExt.NumberTheory.ShafarevichRelationRank

open CategoryTheory TopRep ContRepresentation

private lemma choose_cycles {k : Type} [CommRing k] [TopologicalSpace k]
    (K : CochainComplex (TopModuleCat k) ℕ) :
    ∃ z : K.homology 2 → K.X 2, (∀ c, (K.d 2 3).hom (z c) = 0) ∧
      ∀ c c' b, (K.d 1 2).hom b = z c - z c' → c = c' := by
  let S := K.sc' 1 2 3
  let D : S.LeftHomologyData :=
    ⟨_, _, _, _, _, TopModuleCat.isLimitKer _, by simp, TopModuleCat.isColimitCoker _⟩
  let e := K.homologyIsoSc' 1 2 3 (by simp) (by simp) ≪≫ D.homologyIso
  choose r hr using fun x : K.homology 2 => TopModuleCat.cokerπ_surjective
    ((TopModuleCat.isLimitKer S.g).lift (Limits.KernelFork.ofι S.f S.zero)) (e.hom.hom x)
  refine ⟨fun c => (r c).val, fun c => (r c).property, fun c c' b hb => ?_⟩
  apply (ConcreteCategory.bijective_of_isIso e.hom).injective
  change e.hom.hom c = e.hom.hom c'
  rw [← hr, ← hr c', TopModuleCat.hom_cokerπ, TopModuleCat.hom_cokerπ]
  exact (Submodule.Quotient.eq _).mpr ⟨b, Subtype.ext hb⟩

variable (p : ℕ) (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

private abbrev coeff := TopRep.of (ContRepresentation.trivial (ZMod p) G (ZMod p))

private lemma translate (z : (homogeneousCochains (coeff p G)).X 2) (x y w : G) :
    (z.1 x y w : ZMod p) = z.1 1 (x⁻¹ * y) (x⁻¹ * w) := by
  have h := (mem_invariants z.1).mp z.2 x
  have h' := DFunLike.congr_fun (DFunLike.congr_fun (DFunLike.congr_fun h x) y) w
  change (z.1 (x⁻¹ * x) (x⁻¹ * y) (x⁻¹ * w) : ZMod p) = z.1 x y w at h'
  rwa [inv_mul_cancel, eq_comm] at h'

private lemma cocycle (z : (homogeneousCochains (coeff p G)).X 2)
    (hz : ((homogeneousCochains (coeff p G)).d 2 3).hom z = 0) (x y w : G) :
    (z.1 1 x (x * y) : ZMod p) + z.1 1 (x * y) (x * y * w) =
      z.1 1 y (y * w) + z.1 1 x (x * (y * w)) := by
  rw [Subtype.ext_iff, homogeneousCochains.d_apply] at hz
  have h := DFunLike.congr_fun (DFunLike.congr_fun (DFunLike.congr_fun
    (DFunLike.congr_fun hz 1) x) (x * y)) (x * y * w)
  change (z.1 x (x * y) (x * y * w) : ZMod p) -
    (z.1 1 (x * y) (x * y * w) - (z.1 1 x (x * y * w) - z.1 1 x (x * y))) = 0 at h
  rw [translate p G z x, mul_assoc, inv_mul_cancel_left, inv_mul_cancel_left] at h
  rw [mul_assoc]
  linear_combination (norm := abel) -h

private lemma coboundary (z z' : (homogeneousCochains (coeff p G)).X 2)
    (b : C(G, ZMod p)) (hb : ∀ x y, (z.1 1 x (x * y) : ZMod p) - z'.1 1 x (x * y) =
      b x + b y - b (x * y)) :
    ∃ a, ((homogeneousCochains (coeff p G)).d 1 2).hom a = z - z' := by
  let a : C(G, C(G, ZMod p)) := ContinuousMap.curry
    ⟨fun t => b (t.1⁻¹ * t.2), b.continuous.comp (continuous_fst.inv.mul continuous_snd)⟩
  have ha : a ∈ ((coeff p G).resolution'X 1).ρ.invariants := by
    intro g
    ext x y
    change b ((g⁻¹ * x)⁻¹ * (g⁻¹ * y)) = b (x⁻¹ * y)
    simp [mul_assoc]
  refine ⟨⟨a, ha⟩, ?_⟩
  rw [Subtype.ext_iff, homogeneousCochains.d_apply]
  ext x y w
  change b (y⁻¹ * w) - (b (x⁻¹ * w) - b (x⁻¹ * y)) =
    (z.1 x y w : ZMod p) - z'.1 x y w
  have h := hb (x⁻¹ * y) (y⁻¹ * w)
  rw [mul_assoc, mul_inv_cancel_left] at h
  rw [translate p G z x, translate p G z' x, h]
  abel

variable [CompactSpace G]

private def DistinctClasses {ι : Type} (f : ι → G → G → ZMod p) : Prop :=
  ∀ i j, ∀ b : C(G, ZMod p), (∀ x y, f i x y - f j x y = b x + b y - b (x * y)) → i = j

private theorem exists_cocycles {ι : Type} (c : ι → continuousCohomology 2 (coeff p G))
    (hc : Function.Injective c) :
    ∃ f : ι → G → G → ZMod p, (∀ i, Continuous (Function.uncurry (f i))) ∧
      (∀ i x y w, f i x y + f i (x * y) w = f i y w + f i x (y * w)) ∧
      DistinctClasses p G f := by
  obtain ⟨z, hz, he⟩ := choose_cycles (homogeneousCochains (coeff p G))
  refine ⟨fun i x y => (z (c i)).1 1 x (x * y), fun i => ?_,
    fun i => cocycle p G _ (hz _), fun i j b hb => ?_⟩
  · let a : C(G, C(G, ZMod p)) := (z (c i)).1 1
    exact a.uncurry.continuous.comp (continuous_fst.prodMk (continuous_fst.mul continuous_snd))
  · obtain ⟨a, ha⟩ := coboundary p G (z (c i)) (z (c j)) b hb
    exact hc (he _ _ a ha)

private theorem exists_period [TotallyDisconnectedSpace G] {ι : Type} [Finite ι]
    (f : ι → G → G → ZMod p) (hf : ∀ i, Continuous (Function.uncurry (f i))) :
    ∃ U : OpenNormalSubgroup G, ∀ i x x' y y', x⁻¹ * x' ∈ U → y⁻¹ * y' ∈ U →
      f i x' y' = f i x y := by
  let s : Set ((G × G) × (G × G)) := {t | ∀ i, f i (t.1.1 * t.2.1) (t.1.2 * t.2.2) =
    f i t.1.1 t.1.2}
  have hs : IsOpen s := by
    simp only [s, Set.ofPred_forall]
    apply isOpen_iInter_of_finite
    intro i
    exact (isOpen_discrete {a : ZMod p × ZMod p | a.1 = a.2}).preimage
      (((hf i).comp (continuous_fst.mul continuous_snd)).prodMk ((hf i).comp continuous_fst))
  obtain ⟨u, v, -, hv, hu, h1, h⟩ := generalized_tube_lemma
    (isCompact_univ (X := G × G)) (isCompact_singleton (x := (1 : G × G))) hs (by
      rintro ⟨a, b⟩ ⟨_, hb⟩
      change b = 1 at hb
      subst b
      simp [s])
  obtain ⟨U, hU⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one
    ((hv.preimage (continuous_id.prodMk (continuous_const (y := (1 : G))))).inter
      (hv.preimage ((continuous_const (y := (1 : G))).prodMk continuous_id)))
    (show (1 : G) ∈ _ from ⟨h1 rfl, h1 rfl⟩)
  refine ⟨U, fun i x x' y y' hx hy => ?_⟩
  have H (a b r t : G) (hr : (r, (1 : G)) ∈ v) (ht : ((1 : G), t) ∈ v) :
      f i (a * r) (b * t) = f i a b := by
    have H₁ := h (show ((a, b), (r, 1)) ∈ u ×ˢ v from ⟨hu trivial, hr⟩) i
    have H₂ := h (show ((a * r, b), (1, t)) ∈ u ×ˢ v from ⟨hu trivial, ht⟩) i
    simp only [mul_one] at H₁ H₂
    exact H₂.trans H₁
  simpa only [id_eq, mul_inv_cancel_left] using H x y _ _ (hU hx).1 (hU hy).2

private theorem finite_rank_of_cocycle_count [Fact p.Prime] [TotallyDisconnectedSpace G] (d : ℕ)
    (h : ∀ (ι : Type) [Finite ι] (U : OpenNormalSubgroup G) (f : ι → G → G → ZMod p),
      (∀ i x x' y y', x⁻¹ * x' ∈ U → y⁻¹ * y' ∈ U → f i x' y' = f i x y) →
      (∀ i x y w, f i x y + f i (x * y) w = f i y w + f i x (y * w)) →
      DistinctClasses p G f → Nat.card ι ≤ p ^ d) :
    FiniteDimensional (ZMod p) (continuousCohomology 2 (coeff p G)) ∧
      Module.finrank (ZMod p) (continuousCohomology 2 (coeff p G)) ≤ d := by
  let V : Type := continuousCohomology 2 (coeff p G)
  have hcard (ι : Type) [Finite ι] (c : ι → V) (hc : Function.Injective c) :
      Nat.card ι ≤ p ^ d := by
    obtain ⟨f, hf, hz, he⟩ := exists_cocycles p G c hc
    obtain ⟨U, hU⟩ := exists_period p G f hf
    exact h ι U f hU hz he
  have hV : Finite V := by
    by_contra! hinf
    have hle := hcard (Fin (p ^ d + 1)) (fun i => Infinite.natEmbedding V i)
      ((Infinite.natEmbedding V).injective.comp Fin.val_injective)
    rw [Nat.card_fin] at hle
    exact (Nat.not_succ_le_self _) hle
  have hfin : FiniteDimensional (ZMod p) (continuousCohomology 2 (coeff p G)) :=
    Module.Finite.of_finite (M := V)
  refine ⟨hfin, ?_⟩
  have hle := hcard V id Function.injective_id
  rw [Module.natCard_eq_pow_finrank (K := ZMod p), Nat.card_zmod] at hle
  exact (Nat.pow_le_pow_iff_right (Fact.out : p.Prime).one_lt).mp hle

end MathlibExt.NumberTheory.ShafarevichRelationRank

end

/-! ## Descent of splitting cochains -/

section

namespace MathlibExt.NumberTheory.ShafarevichRelationRank

variable {p : ℕ} {H Q : Type} [Group H] [Group Q] {q : H →* Q} {b : H → ZMod p}

private theorem translates_of_split {f : Q → Q → ZMod p}
    (hb : ∀ x y, f (q x) (q y) = b x + b y - b (x * y)) : Translates q b := by
  intro x y hy
  have h₁ := hb x y
  have h₂ := hb y x
  rw [hy, ← map_one q, hb x 1, mul_one] at h₁
  rw [hy, ← map_one q, hb 1 x, one_mul] at h₂
  constructor
  · linear_combination (norm := abel) h₁
  · linear_combination (norm := abel) h₂

private theorem Translates.sub {c : H → ZMod p} (hb : Translates q b) (hc : Translates q c) :
    Translates q (fun x => b x - c x) := by
  intro x y hy
  constructor
  · linear_combination (hb x y hy).1 - (hc x y hy).1
  · linear_combination (hb x y hy).2 - (hc x y hy).2

private theorem Translates.add_char (hb : Translates q b) (χ : Additive H →+ ZMod p) :
    Translates q (fun x => b x + χ (Additive.ofMul x)) := by
  intro x y hy
  simp only [ofMul_mul, ofMul_one, map_zero, map_add]
  constructor
  · linear_combination (norm := abel) (hb x y hy).1
  · linear_combination (norm := abel) (hb x y hy).2

private def Translates.kernel (hb : Translates q b) : Subgroup H where
  carrier := {x | q x = 1 ∧ b x = b 1}
  one_mem' := ⟨map_one q, rfl⟩
  mul_mem' {x y} hx hy := by
    refine ⟨by rw [map_mul, hx.1, hy.1, one_mul], ?_⟩
    have h := (hb x y hy.1).1
    rw [hx.2, hy.2, sub_self] at h
    exact sub_eq_zero.mp h
  inv_mem' {x} hx := by
    refine ⟨by rw [map_inv, hx.1, inv_one], ?_⟩
    have h := (hb x⁻¹ x hx.1).1
    rw [inv_mul_cancel, hx.2, sub_self] at h
    exact (sub_eq_zero.mp h).symm

private instance Translates.kernelNormal (hb : Translates q b) : hb.kernel.Normal where
  conj_mem x hx g := ⟨by simp [hx.1], (hb.conj g x hx.1).trans hx.2⟩

private theorem Translates.pow_mem (hb : Translates q b) (x : H) (hx : q x = 1) :
    x ^ p ∈ hb.kernel := by
  have h (n : ℕ) : b (x ^ n) - b 1 = n • (b x - b 1) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ, add_smul, one_smul, ← ih]
      linear_combination (norm := abel) (hb (x ^ n) x hx).1
  refine ⟨by simp [hx], sub_eq_zero.mp ?_⟩
  rw [h, nsmul_eq_mul, ZMod.natCast_self, zero_mul]

private theorem Translates.isPGroup_quotient (hb : Translates q b) (hp : IsPGroup p Q) :
    IsPGroup p (H ⧸ hb.kernel) := by
  intro g
  obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective g
  obtain ⟨n, hn⟩ := hp (q x)
  refine ⟨n + 1, ?_⟩
  rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff, pow_succ, pow_mul]
  exact hb.pow_mem _ ((map_pow q x _).trans hn)

private theorem Translates.eq_of_mem (hb : Translates q b) (x y : H)
    (h : x⁻¹ * y ∈ hb.kernel) : b y = b x := by
  have e := (hb x _ h.1).1
  rw [mul_inv_cancel_left, h.2, sub_self] at e
  exact sub_eq_zero.mp e

end MathlibExt.NumberTheory.ShafarevichRelationRank

end

/-! ## Counting splitting cochains up to unramified characters -/

section

namespace MathlibExt.NumberTheory.ShafarevichRelationRank

variable {p : ℕ} [Fact p.Prime] {G : Type} [Group G] [TopologicalSpace G]
  {A H : Type} [Group A] [Group H] {ι : Type}

private theorem splitting_count [FiniteDimensional (ZMod p) (contHom p G)]
    (r : A →* G) (hr : Function.Surjective r) (s : A →* H) (hs : Function.Surjective s)
    (f : ι → G → G → ZMod p) (hf : DistinctClasses p G f)
    (b : ι → H → ZMod p) (hb : ∀ i x y, f i (r x) (r y) = b i (s x) + b i (s y) - b i (s (x * y)))
    (T : Finset (Additive H →+ ZMod p)) {Y : Type} [Finite Y] (u : ι × T → Y)
    (hu : ∀ i j (χ ψ : T), u (i, χ) = u (j, ψ) → ∃ c : C(G, ZMod p), ∀ x,
      c (r x) = (b i (s x) + χ.val (Additive.ofMul (s x))) -
        (b j (s x) + ψ.val (Additive.ofMul (s x)))) :
    Nat.card ι * T.card ≤ Nat.card Y * p ^ Module.finrank (ZMod p) (contHom p G) := by
  obtain ⟨D, hD, hsep⟩ := exists_finset_card_le_separating p G
  choose t ht using fun x => hr x
  let v : ι × T → Y × (D → ZMod p) := fun z =>
    (u z, fun x => b z.1 (s (t x)) + z.2.val (Additive.ofMul (s (t x))))
  have hv : Function.Injective v := by
    rintro ⟨i, χ⟩ ⟨j, ψ⟩ h
    obtain ⟨c, hc⟩ := hu i j χ ψ (congrArg Prod.fst h)
    have hδ (x y : G) : f i x y - f j x y = c x + c y - c (x * y) := by
      obtain ⟨a, rfl⟩ := hr x
      obtain ⟨a', rfl⟩ := hr y
      rw [hb, hb, ← map_mul, hc, hc, hc, map_mul s, ofMul_mul, map_add, map_add]
      abel
    obtain rfl := hf i j c hδ
    have hadd (x y : G) : c (x * y) = c x + c y :=
      (sub_eq_zero.mp ((hδ x y).symm.trans (sub_self _))).symm
    let κ : Additive G →+ ZMod p :=
      { toFun := fun x => c x.toMul
        map_zero' := by simpa using (hadd 1 1).symm
        map_add' x y := hadd x.toMul y.toMul }
    have hzero : κ = 0 := by
      refine hsep κ (mem_contHom.mpr c.continuous) ?_
      intro g hg
      have he := congrFun (congrArg Prod.snd h) ⟨g, hg⟩
      change c g = 0
      rw [← ht g, hc]
      exact sub_eq_zero.mpr he
    have hχ : χ = ψ := by
      apply Subtype.ext
      apply AddMonoidHom.ext
      intro x
      obtain ⟨a, ha⟩ := hs x.toMul
      have he : c (r a) = 0 := DFunLike.congr_fun hzero (Additive.ofMul (r a))
      rw [hc, sub_eq_zero, add_right_inj, ha] at he
      exact he
    rw [hχ]
  have hle := Nat.card_le_card_of_injective v hv
  rw [Nat.card_prod, Nat.card_prod, Nat.card_fun, Nat.card_zmod,
    Nat.card_eq_fintype_card (α := ↥T), Nat.card_eq_fintype_card (α := ↥D),
    Fintype.card_coe, Fintype.card_coe] at hle
  exact hle.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (Fact.out : p.Prime).pos hD))

end MathlibExt.NumberTheory.ShafarevichRelationRank

end

/-! ## Galois quotients unramified at finite primes -/

section

namespace MathlibExt.NumberTheory.ShafarevichRelationRank

open NumberField

variable (F M E : Type) [Field F] [Field M] [Field E] [NumberField F] [NumberField M]
  [NumberField E] [Algebra F M] [Algebra F E] [Algebra M E] [IsScalarTower F M E]
  [IsGalois F E]

omit [IsGalois F E] in
private lemma card_inertia (G : Type) [Group G] [Finite G] [MulSemiringAction G (𝓞 E)]
    [IsGaloisGroup G (𝓞 F) (𝓞 E)] (P : Ideal (𝓞 E)) [P.IsPrime] :
    Nat.card (P.inertia G) = P.ramificationIdx (𝓞 F) :=
  (Ideal.card_inertia_eq_ramificationIdxIn (P.under (𝓞 F)) P).trans
    (Ideal.ramificationIdxIn_eq_ramificationIdx (P.under (𝓞 F)) P G)

private theorem ramificationIdx_eq_one_of_fixes
    (h : ∀ (P : Ideal (𝓞 E)) [P.IsPrime], P ≠ ⊥ → ∀ σ ∈ P.inertia Gal(E/F),
      ∀ x : M, σ (algebraMap M E x) = algebraMap M E x)
    (Q : Ideal (𝓞 M)) [Q.IsPrime] (hQ : Q ≠ ⊥) : Q.ramificationIdx (𝓞 F) = 1 := by
  have : IsGaloisGroup Gal(E/F) (𝓞 F) (𝓞 E) := IsGaloisGroup.of_isFractionRing _ _ _ F E
  let N := fixingSubgroup Gal(E/F) (Set.range (algebraMap (𝓞 M) (𝓞 E)))
  have : IsGaloisGroup N (𝓞 M) (𝓞 E) :=
    IsGaloisGroup.of_isScalarTower Gal(E/F) (𝓞 F) (𝓞 E) (𝓞 M)
  obtain ⟨P, hP, eP⟩ := Ideal.exists_ideal_over_prime_of_isIntegral_of_isDomain (S := 𝓞 E) Q
    (by
      intro x hx
      have hx' : x = 0 := (FaithfulSMul.algebraMap_injective (𝓞 M) (𝓞 E))
        ((RingHom.mem_ker.mp hx).trans (map_zero _).symm)
      exact hx' ▸ Q.zero_mem)
  have : P.LiesOver Q := ⟨eP.symm⟩
  have hP' := Ideal.ne_bot_of_liesOver_of_ne_bot hQ P
  have hN : P.inertia Gal(E/F) ≤ N := by
    intro σ hσ
    rw [show N = _ from rfl, mem_fixingSubgroup_iff]
    rintro _ ⟨x, rfl⟩
    apply RingOfIntegers.ext
    exact h P hP' σ hσ (x : M)
  have he : P.ramificationIdx (𝓞 M) = P.ramificationIdx (𝓞 F) := by
    rw [← card_inertia M E N P, ← card_inertia F E Gal(E/F) P]
    exact Nat.card_congr (Subgroup.subgroupOfEquivOfLe hN).toEquiv
  rw [Ideal.ramificationIdx_tower (R := 𝓞 F) Q P] at he
  exact Nat.eq_of_mul_eq_mul_right (Ideal.ramificationIdx_pos (𝓞 M) P)
    (he.symm.trans (one_mul _).symm)

open IntermediateField

section FixedField

variable (L : IntermediateField F (AlgebraicClosure F)) [FiniteDimensional F L] [IsGalois F L]
  (N : Subgroup Gal(L/F)) [N.Normal]

omit [N.Normal] in
private theorem ramificationIdx_lift_fixedField (hN : ∀ (P : Ideal (𝓞 L)) [P.IsPrime], P ≠ ⊥ →
      P.inertia Gal(L/F) ≤ N) :
    have : FiniteDimensional F (lift (fixedField N)) :=
      LinearEquiv.finiteDimensional (liftAlgEquiv (fixedField N)).toLinearEquiv
    ∀ (Q : Ideal (𝓞 (lift (fixedField N)))) [Q.IsPrime], Q ≠ ⊥ → Q.ramificationIdx (𝓞 F) = 1 := by
  intro hfin
  let M := lift (fixedField N)
  have : FiniteDimensional F M := hfin
  have : NumberField M := NumberField.of_module_finite F M
  have : NumberField L := NumberField.of_module_finite F L
  let e := inclusion (lift_le (fixedField N))
  let : Algebra M L := e.toRingHom.toAlgebra
  have : IsScalarTower F M L := IsScalarTower.of_algebraMap_eq fun _ => rfl
  apply ramificationIdx_eq_one_of_fixes F M L
  intro P _ hP σ hσ x
  have hx : (algebraMap M L x) ∈ fixedField N := by
    apply (mem_lift _).mp
    exact x.2
  exact (mem_fixedField_iff _ _).mp hx σ (hN P hP hσ)

omit [NumberField F] in
private theorem isPGroup_lift_fixedField {p : ℕ} (hp : IsPGroup p (Gal(L/F) ⧸ N)) :
    IsPGroup p (Gal((lift (fixedField N))/F)) :=
  (hp.of_equiv (IsGalois.normalAutEquivQuotient N)).of_equiv
    (liftAlgEquiv (fixedField N)).autCongr

end FixedField

end MathlibExt.NumberTheory.ShafarevichRelationRank

end

/-! ## Descent through the maximal unramified pro-p extension -/

section

open NumberField MathlibExt.NumberTheory.ShafarevichRelationRankWanted.NumberTheory

namespace MathlibExt.NumberTheory.ShafarevichRelationRank

open IntermediateField

variable (F : Type) [Field F] [NumberField F] (p : ℕ) [Fact p.Prime]

local notation "Ω" => maximalUnramifiedProPF F p
local notation "Γ" => MaxUnramifiedProPGaloisGroup F p
local notation "A" => AlgebraicClosure F

private noncomputable def toUnram : Gal(A/F) →* Γ :=
  have := isGalois_maximalUnramifiedProPF F p
  AlgEquiv.restrictNormalHom (F := F) (K₁ := A) Ω

private theorem toUnram_surjective : Function.Surjective (toUnram F p) := by
  have := isGalois_maximalUnramifiedProPF F p
  exact AlgEquiv.restrictNormalHom_surjective (F := F) (K₁ := Ω) A

private theorem toUnram_quotient : Topology.IsQuotientMap (toUnram F p) := by
  have := isGalois_maximalUnramifiedProPF F p
  have h : Continuous (toUnram F p) := InfiniteGalois.restrictNormalHom_continuous Ω
  have : T2Space Γ := inferInstanceAs (T2Space (Gal(Ω/F)))
  exact h.isClosedMap.isQuotientMap h (toUnram_surjective F p)

variable (L : IntermediateField F (AlgebraicClosure F)) [FiniteDimensional F L] [IsGalois F L]

private theorem le_max_of_inertia (hpOdd : Odd p) (N : Subgroup Gal(L/F)) [N.Normal]
    (hp : IsPGroup p (Gal(L/F) ⧸ N))
    (hN : ∀ (P : Ideal (𝓞 L)) [P.IsPrime], P ≠ ⊥ → P.inertia Gal(L/F) ≤ N) :
    lift (fixedField N) ≤ Ω := by
  let M := lift (fixedField N)
  have : FiniteDimensional F M :=
      LinearEquiv.finiteDimensional (liftAlgEquiv (fixedField N)).toLinearEquiv
  have : NumberField M := NumberField.of_module_finite F M
  have : IsGalois F M := IsGalois.of_algEquiv (liftAlgEquiv (fixedField N))
  have hpM : IsPGroup p Gal(M/F) := isPGroup_lift_fixedField F L N hp
  refine le_maximalUnramifiedProPF F p ⟨M, inferInstance, inferInstance, hpM, inferInstance,
    fun _ Q _ _ hQ => ?_, fun v hv w hw => ?_⟩
  · have := hQ.1
    exact ramificationIdx_lift_fixedField F L N hN Q (Ideal.ne_bot_of_mem_primesOver ‹_› hQ)
  · obtain ⟨n, hn⟩ := IsPGroup.iff_card.mp hpM
    have hu : w.IsUnramified F := by
      by_contra h
      have h' := InfinitePlace.even_nat_card_aut_of_not_isUnramified h
      rw [hn] at h'
      exact Nat.not_even_iff_odd.mpr hpOdd.pow h'
    exact (InfinitePlace.isUnramified_iff.mp hu).resolve_right
      (InfinitePlace.not_isComplex_iff_isReal.mpr (hw.symm ▸ hv))

private theorem restrict_mem_of_toUnram_eq_one (hpOdd : Odd p) (N : Subgroup Gal(L/F)) [N.Normal]
    (hp : IsPGroup p (Gal(L/F) ⧸ N))
    (hN : ∀ (P : Ideal (𝓞 L)) [P.IsPrime], P ≠ ⊥ → P.inertia Gal(L/F) ≤ N)
    (x : Gal(A/F)) (hx : toUnram F p x = 1) : x.restrictNormal L ∈ N := by
  have := isGalois_maximalUnramifiedProPF F p
  have hx' : x ∈ (Ω).fixingSubgroup := by
    rw [← (Ω).restrictNormalHom_ker]
    exact hx
  have hy := fixingSubgroup_le (le_max_of_inertia F p L hpOdd N hp hN) hx'
  have hz : x.restrictNormal L ∈ (fixedField N).fixingSubgroup := by
    apply (_root_.mem_fixingSubgroup_iff _).mpr
    intro z hz
    have hz' : (z : A) ∈ lift (fixedField N) := (mem_lift _).mpr hz
    apply (algebraMap L A).injective
    exact (AlgEquiv.restrictNormal_commutes x L z).trans
      ((_root_.mem_fixingSubgroup_iff _).mp hy _ hz')
  rwa [fixingSubgroup_fixedField] at hz

private theorem exists_unramified_cochain (hpOdd : Odd p) {Q : Type} [Group Q] (hp : IsPGroup p Q)
    {q : Gal(L/F) →* Q} (hq : ∀ (P : Ideal (𝓞 L)) [P.IsPrime], P ≠ ⊥ →
      P.inertia Gal(L/F) ≤ q.ker) {b : Gal(L/F) → ZMod p} (hb : Translates q b)
    (h : ∀ (P : Ideal (𝓞 L)) [P.IsPrime], P ≠ ⊥ → ∀ σ ∈ P.inertia Gal(L/F), b σ = b 1) :
    ∃ c : C(Γ, ZMod p), ∀ x : Gal(A/F), c (toUnram F p x) = b (x.restrictNormal L) := by
  have hN : ∀ (P : Ideal (𝓞 L)) [P.IsPrime], P ≠ ⊥ → P.inertia Gal(L/F) ≤ hb.kernel :=
    fun P _ hP σ hσ => ⟨hq P hP hσ, h P hP σ hσ⟩
  let r : C(Gal(A/F), Γ) := ⟨toUnram F p, (toUnram_quotient F p).continuous⟩
  have hr : Topology.IsQuotientMap r := toUnram_quotient F p
  let g : C(Gal(A/F), ZMod p) := ⟨fun x => b (x.restrictNormal L),
    (continuous_of_discreteTopology (f := b)).comp (InfiniteGalois.restrictNormalHom_continuous L)⟩
  have hfac : Function.FactorsThrough g r := by
    intro x y hxy
    change toUnram F p x = toUnram F p y at hxy
    have ht := restrict_mem_of_toUnram_eq_one F p L hpOdd hb.kernel (hb.isPGroup_quotient hp)
      hN (y⁻¹ * x) (by rw [map_mul, map_inv, hxy, inv_mul_cancel])
    change AlgEquiv.restrictNormalHom (F := F) L (y⁻¹ * x) ∈ hb.kernel at ht
    rw [map_mul, map_inv] at ht
    exact hb.eq_of_mem _ _ ht
  exact ⟨hr.lift g hfac, fun x => DFunLike.congr_fun (hr.lift_comp g hfac) x⟩

end MathlibExt.NumberTheory.ShafarevichRelationRank

end

/-! ## Finite layers for continuous cochains and their ramification -/

section

open NumberField IsDedekindDomain MathlibExt.NumberTheory.ShafarevichRelationRankWanted.NumberTheory

namespace MathlibExt.NumberTheory.ShafarevichRelationRank

open IntermediateField

variable (F : Type) [Field F] [NumberField F] (p : ℕ) [Fact p.Prime]

local notation "Ω" => maximalUnramifiedProPF F p
local notation "Γ" => MaxUnramifiedProPGaloisGroup F p
local notation "A" => AlgebraicClosure F

private theorem bot_unram : IsUnramGalP F p (⊥ : IntermediateField F A) := by
  let L : IntermediateField F A := ⊥
  have : IsGalois F L := IsGalois.of_algEquiv (botEquiv F A).symm
  have : NumberField L := NumberField.of_module_finite F L
  have hcard : Nat.card Gal(L/F) = 1 := by
    rw [IsGalois.card_aut_eq_finrank]
    unfold L
    rw [IntermediateField.finrank_bot]
  refine ⟨inferInstance, inferInstance, IsPGroup.iff_card.mpr ⟨0, by rw [pow_zero]; exact hcard⟩,
    fun P _ _ => ?_⟩
  have : Subsingleton Gal(L/F) := (Nat.card_eq_one_iff_unique.mp hcard).1
  apply isUnramifiedAt_of_inertia_eq_bot F L
  exact eq_bot_iff.mpr (fun _ _ => Subgroup.mem_bot.mpr (Subsingleton.elim _ _))

private theorem exists_unram_period (U : OpenNormalSubgroup Γ) :
    ∃ E : IntermediateField F A, IsUnramGalP F p E ∧
      ∀ x ∈ E.fixingSubgroup, toUnram F p x ∈ U := by
  have := isGalois_maximalUnramifiedProPF F p
  let N : Subgroup Gal(Ω/F) := U.toSubgroup
  let L := fixedField N
  have hn : L.fixingSubgroup = N := InfiniteGalois.fixingSubgroup_fixedField
    (⟨N, Subgroup.isClosed_of_isOpen N U.isOpen'⟩ : ClosedSubgroup Gal(Ω/F))
  have : FiniteDimensional F L := (InfiniteGalois.isOpen_iff_finite L).mp (by
    rw [hn]; exact U.isOpen')
  have : FiniteDimensional F (lift L) :=
      LinearEquiv.finiteDimensional (liftAlgEquiv L).toLinearEquiv
  have hex : ∃ E, IsUnramGalP F p E ∧ lift L ≤ E := by
    by_cases h : lift L = ⊥
    · exact ⟨⊥, bot_unram F p, h.le⟩
    exact exists_isUnramGalP_le F p (lift L) (lift_le L) h
  obtain ⟨E, hE, hLE⟩ := hex
  refine ⟨E, hE, fun x hx => ?_⟩
  change x.restrictNormal Ω ∈ N
  rw [← hn]
  apply (_root_.mem_fixingSubgroup_iff _).mpr
  intro z hz
  apply (algebraMap Ω A).injective
  exact (AlgEquiv.restrictNormal_commutes x Ω z).trans
    ((_root_.mem_fixingSubgroup_iff _).mp hx _ (hLE ((mem_lift _).mpr hz)))

omit [Fact p.Prime] in
private theorem exists_cochain_layer {ι : Type} [Finite ι] (b : ι → C(Gal(A/F), ZMod p)) :
    ∃ (L : IntermediateField F A) (_ : FiniteDimensional F L) (_ : IsGalois F L),
      ∀ i (x y : Gal(A/F)), x⁻¹ * y ∈ L.fixingSubgroup → b i y = b i x := by
  obtain ⟨U, h⟩ := exists_period p (Gal(A/F)) (fun i x _ => b i x)
    (fun i => (b i).continuous.comp continuous_fst)
  let L := fixedField U.toSubgroup
  have hn : L.fixingSubgroup = U.toSubgroup := InfiniteGalois.fixingSubgroup_fixedField
    (⟨U.toSubgroup, Subgroup.isClosed_of_isOpen _ U.isOpen'⟩ : ClosedSubgroup (Gal(A/F)))
  have : FiniteDimensional F L := (InfiniteGalois.isOpen_iff_finite L).mp (by
    rw [hn]; exact U.isOpen')
  refine ⟨L, this, inferInstance, fun i x y hxy => ?_⟩
  rw [hn] at hxy
  exact h i x y x y hxy hxy

private theorem finite_ramification_set (L : Type) [Field L] [NumberField L] [Algebra F L] :
    ∃ S : Finset (HeightOneSpectrum (𝓞 F)),
      (∀ v : HeightOneSpectrum (𝓞 F), (p : 𝓞 F) ∈ v.asIdeal → v ∈ S) ∧
      ∀ v : HeightOneSpectrum (𝓞 F), v ∉ S → ∀ P ∈ v.asIdeal.primesOver (𝓞 L),
        ∀ [P.IsPrime], Algebra.IsUnramifiedAt (𝓞 F) P := by
  classical
  have hp : (p : 𝓞 F) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  have h₁ := Ideal.finite_factors (I := Ideal.span {(p : 𝓞 F)})
    (by exact Ideal.span_singleton_eq_bot.not.mpr hp)
  have h₂ := Ideal.finite_factors (I := differentIdeal (𝓞 F) (𝓞 L)) differentIdeal_ne_bot
  refine ⟨(h₁.union (h₂.image (HeightOneSpectrum.under (𝓞 F)))).toFinset, ?_, ?_⟩
  · intro v hv
    exact (Set.Finite.mem_toFinset _).mpr (Or.inl (Ideal.dvd_iff_le.mpr
      ((Ideal.span_singleton_le_iff_mem _).mpr hv)))
  · intro v hv P hP hprime
    by_contra hram
    let w : HeightOneSpectrum (𝓞 L) := ⟨P, hprime, Ideal.ne_bot_of_mem_primesOver v.ne_bot hP⟩
    exact hv ((Set.Finite.mem_toFinset _).mpr (Or.inr ⟨w, dvd_differentIdeal_iff.mpr hram,
      HeightOneSpectrum.ext hP.2.over.symm⟩))

private theorem fixes_of_inertia {E M : IntermediateField F A} [FiniteDimensional F E]
    [IsGalois F E]
    [FiniteDimensional F M] [IsGalois F M] (h : E ≤ M) (P : Ideal (𝓞 M)) [P.IsPrime]
    (hun : letI : Algebra E M := (inclusion h).toRingHom.toAlgebra
           ∀ (Q : Ideal (𝓞 E)) [Q.IsPrime] [P.LiesOver Q], Algebra.IsUnramifiedAt (𝓞 F) Q)
    (x : Gal(A/F)) (hx : x.restrictNormal M ∈ P.inertia Gal(M/F)) : x ∈ E.fixingSubgroup := by
  let : Algebra E M := (inclusion h).toRingHom.toAlgebra
  have : IsScalarTower F E M := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : NumberField E := NumberField.of_module_finite F E
  have : NumberField M := NumberField.of_module_finite F M
  apply (_root_.mem_fixingSubgroup_iff _).mpr
  intro z hz
  have h1 := apply_algebraMap_eq_of_mem_inertia F M (M := E) P hx
    (hun (P.under (𝓞 E))) ⟨z, hz⟩
  exact (AlgEquiv.restrictNormal_commutes x M (algebraMap E M ⟨z, hz⟩)).symm.trans
    (congrArg (algebraMap M A) h1)

end MathlibExt.NumberTheory.ShafarevichRelationRank

end

/-! ## Descent from the kernel of a cyclotomic character -/

section

namespace MathlibExt.NumberTheory.ShafarevichRelationRank

variable {p : ℕ} [Fact p.Prime] {G Q : Type} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [Group Q]

omit [IsTopologicalGroup G] [TopologicalSpace G] in
private theorem lift_units (ω : G →* (ZMod p)ˣ) (q : G →* Q) (hp : IsPGroup p Q)
    (u : ω.range) : ∃ g : G, ω.rangeRestrict g = u ∧ q g = 1 := by
  obtain ⟨x, rfl⟩ := ω.rangeRestrict_surjective u
  obtain ⟨k, hk⟩ := hp (q x)
  refine ⟨x ^ (p ^ k), Subtype.ext ?_, by rw [map_pow, hk]⟩
  change ω (x ^ (p ^ k)) = ω x
  rw [map_pow]
  exact Units.ext (ZMod.pow_card_pow (n := k) (ω x : ZMod p))

private theorem transfer_splitting (ω : G →* (ZMod p)ˣ) (hω : IsLocallyConstant ω)
    (q : G →* Q) (hp : IsPGroup p Q) (f : Q → Q → ZMod p) (b : C(G, ZMod p))
    (hb : ∀ x y, ω x = 1 → ω y = 1 → f (q x) (q y) = b x + b y - b (x * y)) :
    ∃ B : C(G, ZMod p), ∀ x y : G, f (q x) (q y) = B x + B y - B (x * y) := by
  classical
  let := Fintype.ofFinite ω.range
  let d := Fintype.card ω.range
  have hd : (d : ZMod p) ≠ 0 := by
    have h : d < p := by
      have hle := Fintype.card_le_of_injective (fun u : ω.range => (u : (ZMod p)ˣ))
        Subtype.val_injective
      refine lt_of_le_of_lt hle ?_
      rw [Fintype.card_units, ZMod.card]
      exact Nat.sub_lt (Fact.out : p.Prime).pos Nat.one_pos
    exact (ZMod.natCast_eq_zero_iff d p).not.mpr (Nat.not_dvd_of_pos_of_lt Fintype.card_pos h)
  choose t ht hq using lift_units ω q hp
  let a := ω.rangeRestrict
  let r (x : G) (u : ω.range) := (t (a x * u))⁻¹ * x * t u
  have hr (x : G) (u : ω.range) : ω (r x u) = 1 := by
    have : a (r x u) = 1 := by
      simp only [a, r, map_mul, map_inv, ht, mul_assoc, inv_mul_cancel]
    exact congrArg Subtype.val this
  have hq' (x : G) (u : ω.range) : q (r x u) = q x := by simp [r, hq]
  have hm (x y : G) (u : ω.range) : r (x * y) u = r x (a y * u) * r y u := by
    simp [r, map_mul, mul_assoc]
  have hc (u : ω.range) : Continuous fun x => r x u := by
    have hloc : IsLocallyConstant a := by
      apply (IsLocallyConstant.iff_eventually_eq _).2
      intro x
      exact ((IsLocallyConstant.iff_eventually_eq _).1 hω x).mono fun _ he => Subtype.ext he
    have hct : Continuous fun x => t (a x * u) := (hloc.comp (fun v => t (v * u))).continuous
    exact (hct.inv.mul continuous_id).mul continuous_const
  let B : C(G, ZMod p) := ⟨fun x => (∑ u, b (r x u)) / (d : ZMod p),
    (continuous_finsetSum _ (fun u _ => b.continuous.comp (hc u))).div_const _⟩
  refine ⟨B, fun x y => ?_⟩
  have hi (u : ω.range) : f (q x) (q y) = b (r x (a y * u)) + b (r y u) - b (r (x * y) u) := by
    rw [hm]
    simpa only [hq'] using hb (r x (a y * u)) (r y u) (hr _ _) (hr _ _)
  have hs := Finset.sum_congr (s₁ := Finset.univ) rfl (fun u _ => hi u)
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Finset.sum_sub_distrib,
    Finset.sum_add_distrib] at hs
  have he : ∑ u, b (r x (a y * u)) = ∑ u, b (r x u) :=
    Equiv.sum_comp (Equiv.mulLeft (a y)) (fun u => b (r x u))
  rw [he] at hs
  change f (q x) (q y) = (∑ u, b (r x u)) / (d : ZMod p) + (∑ u, b (r y u)) / (d : ZMod p) -
    (∑ u, b (r (x * y) u)) / (d : ZMod p)
  rw [← add_div, ← sub_div, eq_div_iff hd, mul_comm]
  exact hs

end MathlibExt.NumberTheory.ShafarevichRelationRank

end

/-! ## Turning multiplicative splitting data into a continuous splitting -/

section

namespace MathlibExt.NumberTheory.ShafarevichRelationRank

variable (F : Type) [Field F] {p : ℕ} [Fact p.Prime]

local notation "A" => AlgebraicClosure F

private lemma locallyConstant_apply (z : A) : IsLocallyConstant (fun x : Gal(A/F) => x z) := by
  let E := IntermediateField.adjoin F ({z} : Set A)
  have : FiniteDimensional F E := IntermediateField.adjoin.finiteDimensional
    (Algebra.IsIntegral.isIntegral (R := F) z)
  rw [IsLocallyConstant.iff_exists_open]
  intro x
  refine ⟨(fun y : Gal(A/F) => x⁻¹ * y) ⁻¹' E.fixingSubgroup,
    E.fixingSubgroup_isOpen.preimage (continuous_const.mul continuous_id), ?_, ?_⟩
  · simp
  · intro y hy
    have h : (x⁻¹ * y) z = z :=
      (_root_.mem_fixingSubgroup_iff _).mp (show x⁻¹ * y ∈ E.fixingSubgroup from hy) z
        (IntermediateField.subset_adjoin _ _ (Set.mem_singleton z))
    simpa using congrArg x h

private lemma locallyConstant_autToPow {z : A} (hz : IsPrimitiveRoot z p) :
    IsLocallyConstant (hz.autToPow F) := by
  rw [IsLocallyConstant.iff_eventually_eq]
  intro x
  refine ((IsLocallyConstant.iff_eventually_eq _).mp (locallyConstant_apply F z) x).mono ?_
  intro y hy
  apply Units.ext
  apply ZMod.val_injective
  apply hz.pow_inj (ZMod.val_lt _) (ZMod.val_lt _)
  rw [hz.autToPow_spec F, hz.autToPow_spec F]
  exact hy

variable {F}

variable {Q : Type} [Group Q]

private theorem splitting_of_radical {z : A} (hz : IsPrimitiveRoot z p)
    (q : Gal(A/F) →* Q) (hp : IsPGroup p Q) (f : Q → Q → ZMod p)
    (β : A) (hβ : β ≠ 0) (a : Gal(A/F) → A) (ha : IsLocallyConstant a)
    (h₁ : ∀ x : Gal(A/F), x z = z → (a x) ^ p * β = x β)
    (h₂ : ∀ x y : Gal(A/F), x z = z → y z = z →
      a x * x (a y) = z ^ (f (q x) (q y)).val * a (x * y)) :
    ∃ b : C(Gal(A/F), ZMod p), ∀ x y : Gal(A/F), f (q x) (q y) = b x + b y - b (x * y) := by
  classical
  obtain ⟨w, hw⟩ := IsAlgClosed.exists_pow_nat_eq β (Fact.out : p.Prime).pos
  have hw0 : w ≠ 0 := fun h => hβ (by rw [← hw, h, zero_pow (Fact.out : p.Prime).ne_zero])
  obtain ⟨ℓ, hℓ, hadd⟩ := log_pow hz
  let r : Gal(A/F) → A := fun x => a x * w / x w
  have hr : IsLocallyConstant r := (ha.comp (· * w)).div (locallyConstant_apply F w)
  let b : C(Gal(A/F), ZMod p) := ⟨fun x => ℓ (r x), (hr.comp ℓ).continuous⟩
  have hfix (x : Gal(A/F)) (hx : hz.autToPow F x = 1) : x z = z := by
    rw [← hz.autToPow_spec F x, hx, Units.val_one, ZMod.val_one, pow_one]
  have hb (x : Gal(A/F)) (hx : x z = z) : z ^ (b x).val = r x := by
    apply hℓ
    unfold r
    rw [div_pow, mul_pow, hw, h₁ x hx, ← map_pow, hw]
    exact div_self ((map_ne_zero x).mpr hβ)
  apply transfer_splitting _ (locallyConstant_autToPow F hz) q hp f b
  intro x y hx hy
  have hx' := hfix x hx
  have hy' := hfix y hy
  have hxy := hfix (x * y) (by rw [map_mul, hx, hy, one_mul])
  rw [eq_sub_iff_add_eq]
  apply ZMod.val_injective
  apply hz.pow_inj (ZMod.val_lt _) (ZMod.val_lt _)
  rw [hadd, hadd, hb _ hx', hb _ hy', hb _ hxy]
  have hxr : x (r y) = r y := by rw [← hb _ hy', map_pow, hx']
  rw [← hxr]
  change z ^ (f (q x) (q y)).val * (a (x * y) * w / x (y w)) =
    a x * w / x w * x (a y * w / y w)
  rw [map_div₀, map_mul]
  have hw1 := (map_ne_zero x).mpr hw0
  have hw2 := (map_ne_zero x).mpr ((map_ne_zero y).mpr hw0)
  have h := h₂ x y hx' hy'
  field_simp
  linear_combination -h

end MathlibExt.NumberTheory.ShafarevichRelationRank

end

/-! ## Base change of finite unramified embedding problems -/

section

open NumberField IntermediateField

namespace MathlibExt.NumberTheory.ShafarevichRelationRank

variable (F : Type) [Field F] [NumberField F] (p : ℕ) [Fact p.Prime]

local notation "A" => AlgebraicClosure F

section

variable (K E M : IntermediateField F (AlgebraicClosure F)) [IsGalois F E]
    [Algebra K M] [IsScalarTower F K M] [IsScalarTower K M (AlgebraicClosure F)]
    [Algebra E M] [IsScalarTower F E M] [IsScalarTower E M (AlgebraicClosure F)]

private noncomputable def restrictBase : Gal(M/K) →* Gal(E/F) :=
  (AlgEquiv.restrictNormalHom E).comp (AlgEquiv.restrictScalarsHom F)

omit [NumberField F] [IsScalarTower K M A] in
private theorem restriction_on_elem (σ : Gal(M/K)) (x : E) :
    ((restrictBase F K E M σ x : E) : A) = (σ (algebraMap E M x) : A) := by
  have h := congrArg (algebraMap M A) (AlgEquiv.restrictNormal_commutes (σ.restrictScalars F) E x)
  rw [← IsScalarTower.algebraMap_apply E M A] at h
  exact h

omit [NumberField F] in
private theorem restrictBase_injective (hM : M = E ⊔ K) : Function.Injective
    (restrictBase F K E M) := by
  rw [injective_iff_map_eq_one]
  intro σ hσ
  have hEM : E ≤ M := hM.symm ▸ le_sup_left
  have hKM : K ≤ M := hM.symm ▸ le_sup_right
  have hE : ∀ x : M, (x : A) ∈ E → σ x = x := by
    intro x hx
    let z : E := ⟨x, hx⟩
    have hz : algebraMap E M z = x := by
      apply (algebraMap M A).injective
      rw [← IsScalarTower.algebraMap_apply E M A]
      rfl
    have hh := restriction_on_elem F K E M σ z
    rw [hσ, hz] at hh
    exact Subtype.ext hh.symm
  have hK : ∀ x : M, (x : A) ∈ K → σ x = x := by
    intro x hx
    have hz : algebraMap K M ⟨x, hx⟩ = x := by
      apply (algebraMap M A).injective
      rw [← IsScalarTower.algebraMap_apply K M A]
      rfl
    rw [← hz, σ.commutes]
  exact AlgEquiv.ext fun x => apply_eq_of_mem_sup F hEM hKM (σ.restrictScalars F) hE hK x
    (show (x : A) ∈ E ⊔ K from hM ▸ x.2)

variable [FiniteDimensional F K] [FiniteDimensional F E] [FiniteDimensional F M]
    [IsGalois F M]

private theorem unramified_base_change (hM : M = E ⊔ K)
    (hu : ∀ (Q : Ideal (𝓞 E)) [Q.IsPrime], Q ≠ ⊥ → Algebra.IsUnramifiedAt (𝓞 F) Q)
    (P : Ideal (𝓞 M)) [P.IsPrime] (hP : P ≠ ⊥) : Algebra.IsUnramifiedAt (𝓞 K) P := by
  have : NumberField K := NumberField.of_module_finite F K
  have : NumberField E := NumberField.of_module_finite F E
  have : NumberField M := NumberField.of_module_finite F M
  have : IsGalois K M := IsGalois.tower_top_of_isGalois F K M
  apply isUnramifiedAt_of_inertia_eq_bot K M P
  refine eq_bot_iff.mpr fun σ hσ => Subgroup.mem_bot.mpr ?_
  apply restrictBase_injective F K E M hM
  rw [map_one]
  have hQ : P.under (𝓞 E) ≠ ⊥ := fun h => hP (Ideal.eq_bot_of_under_eq_bot h)
  have hσ' : σ.restrictScalars F ∈ P.inertia Gal(M/F) := by
    rw [Ideal.mem_inertia] at hσ ⊢
    exact hσ
  apply AlgEquiv.ext
  intro x
  apply (algebraMap E M).injective
  exact (AlgEquiv.restrictNormal_commutes (σ.restrictScalars F) E x).trans
    (apply_algebraMap_eq_of_mem_inertia F M (M := E) P hσ' (hu _ hQ) x)

end

section
variable {K M : Type} [Field K] [Field M] [Algebra K M] [FiniteDimensional K M]

omit [Fact p.Prime] in
private theorem radical_of_splitting (a : Gal(M/K) → Mˣ)
    (h : ∀ x y, ((a x * x • a y) / a (x * y)) ^ p = 1) :
    ∃ β : Mˣ, ∀ x, a x ^ p * β = x • β := by
  have hc : groupCohomology.IsMulCocycle₁ (fun x => a x ^ p) := by
    intro x y
    have he := h x y
    rw [div_pow, div_eq_one, mul_pow, AlgEquiv.smul_units_def, ← map_pow, mul_comm] at he
    exact he.symm
  obtain ⟨β, hβ⟩ := groupCohomology.isMulCoboundary₁_of_isMulCocycle₁_of_aut_to_units _ hc
  exact ⟨β, fun x => (div_eq_iff_eq_mul.mp (hβ x)).symm⟩

omit [Fact p.Prime] in
private theorem radical_of_factor_set (a : Gal(M/K) → Mˣ) {z : K} (hz : IsPrimitiveRoot z p)
    (g : Gal(M/K) → Gal(M/K) → ZMod p)
    (ha : ∀ x y, (a x : M) * x (a y : M) =
        algebraMap K M z ^ (g x y).val * (a (x * y) : M)) :
    ∃ β : M, β ≠ 0 ∧ ∀ x : Gal(M/K), (a x : M) ^ p * β = x β := by
  have hc (x y : Gal(M/K)) : ((a x * x • a y) / a (x * y)) ^ p = 1 := by
    rw [div_pow, div_eq_one]
    apply Units.ext
    change ((a x : M) * x (a y : M)) ^ p = (a (x * y) : M) ^ p
    rw [ha, mul_pow, ← pow_mul, Nat.mul_comm, pow_mul,
      ← map_pow, hz.pow_eq_one, map_one, one_pow, one_mul]
  obtain ⟨β, hβ⟩ := radical_of_splitting p a hc
  exact ⟨β, β.ne_zero, fun x => congrArg Units.val (hβ x)⟩

end

omit [NumberField F] in
private lemma fixes_adjoin {z : A} (x : Gal(A/F)) (h : x z = z) :
    ∀ y : F⟮z⟯, x y = y := by
  have hle : F⟮z⟯ ≤ fixedField (Subgroup.zpowers x) := by
    rw [adjoin_simple_le_iff, mem_fixedField_iff]
    intro σ hσ
    obtain ⟨n, rfl⟩ := Subgroup.mem_zpowers_iff.mp hσ
    exact MulAction.mem_fixedBy_zpow (g := x) (a := z) h n
  exact fun y => (mem_fixedField_iff _ _).mp (hle y.2) x (Subgroup.mem_zpowers x)

omit [NumberField F] in
private theorem baseChange_restriction (z : A) (M : IntermediateField F A)
    [FiniteDimensional F M] [IsGalois F M] [Algebra F⟮z⟯ M] [IsScalarTower F F⟮z⟯ M]
    [IsScalarTower F⟮z⟯ M A] :
    ∃ s : Gal(A/F) → Gal(M/F⟮z⟯), IsLocallyConstant s ∧
      (∀ x, x z = z → (s x).restrictScalars F = x.restrictNormal M) ∧
      (∀ x y, x z = z → y z = z → s (x * y) = s x * s y) := by
  let i : Gal(M/F⟮z⟯) →* Gal(M/F) := AlgEquiv.restrictScalarsHom F
  have hi : Function.Injective i := fun x y h => AlgEquiv.ext fun t => DFunLike.congr_fun h t
  let r := AlgEquiv.restrictNormalHom (F := F) (K₁ := A) M
  let s := Function.invFun i ∘ r
  have hs (x : Gal(A/F)) (hx : x z = z) : i (s x) = r x := by
    have h' (y : F⟮z⟯) : (r x) (algebraMap F⟮z⟯ M y) = algebraMap F⟮z⟯ M y := by
      apply (algebraMap M A).injective
      rw [show r x = x.restrictNormal M from rfl, AlgEquiv.restrictNormal_commutes,
        ← IsScalarTower.algebraMap_apply]
      exact fixes_adjoin F x hx y
    exact Function.invFun_eq (f := i) ⟨AlgEquiv.ofRingEquiv (f := (r x).toRingEquiv) h', rfl⟩
  have hc : IsLocallyConstant r := (IsLocallyConstant.iff_continuous r).mpr
    (InfiniteGalois.restrictNormalHom_continuous M)
  refine ⟨s, hc.comp _, hs, fun x y hx hy => hi ?_⟩
  have hxy : (x * y) z = z := by change x (y z) = z; rw [hy, hx]
  rw [map_mul, hs x hx, hs y hy, hs _ hxy, map_mul]

end MathlibExt.NumberTheory.ShafarevichRelationRank

end

/-! ## A cyclic splitting criterion for multiplicative factor sets -/

section

namespace MathlibExt.NumberTheory.ShafarevichRelationRank

variable {G B : Type} [Group G] [Fintype G] [CommGroup B] [MulDistribMulAction G B]

private def FactorSet (c : G → G → B) : Prop :=
  ∀ x y z, c x y * c (x * y) z = (x • c y z) * c x (y * z)

variable {c : G → G → B}

private theorem FactorSet.prod_fixed (hc : FactorSet c) (s x : G) :
    x • (∏ y, c y s) = ∏ y, c y s := by
  have h := Fintype.prod_congr _ _ (fun y => hc x y s)
  have hl : (∏ y, c (x * y) s) = ∏ y, c y s := Equiv.prod_comp (Equiv.mulLeft x) (fun y => c y s)
  have hr : (∏ y, c x (y * s)) = ∏ y, c x y := Equiv.prod_comp (Equiv.mulRight s) (c x)
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, hl, hr, mul_comm, mul_left_inj] at h
  change MulDistribMulAction.toMonoidHom B x (∏ y, c y s) = _
  rw [map_prod]
  exact h.symm

private theorem FactorSet.split_of_norm (hc : FactorSet c) (s : G) (hs : ∀ x
    : G, x ∈ Subgroup.zpowers s)
    (b : B) (hb : (∏ x : G, x • b) = ∏ x, c x s) :
    ∃ a : G → B, ∀ x y, a x * (x • a y) = c x y * a (x * y) := by
  classical
  let t (x : G) := x • b / c x s
  have ht : (∏ x, t x) = 1 := by simp [t, Finset.prod_div_distrib, hb]
  let u (n : ℕ) := c 1 s * ∏ i ∈ Finset.range n, t (s ^ i)
  have hu : Function.Periodic u (orderOf s) := by
    intro n
    unfold u
    rw [Nat.add_comm, Finset.prod_range_add, prod_over_powers hs t, ht, one_mul]
    simp only [pow_add, pow_orderOf_eq_one, one_mul]
  have hex (x : G) : ∃ n : ℕ, s ^ n = x :=
    (isOfFinOrder_of_finite s).mem_powers_iff_mem_zpowers.mpr (hs x)
  choose k hk using fun x => hex x
  let a (x : G) := u (k x)
  have ha (n : ℕ) : a (s ^ n) = u n := by
    unfold a
    rw [← hu.map_mod_nat (k (s ^ n)), ← hu.map_mod_nat n, pow_inj_mod.mp (hk (s ^ n))]
  have h1 : a 1 = c 1 s := by simpa [u] using ha 0
  have ha' (x : G) : a (x * s) = a x * (x • b) / c x s := by
    obtain ⟨n, rfl⟩ := hex x
    rw [← pow_succ, ha, ha]
    unfold u
    rw [Finset.prod_range_succ]
    simp [t, div_eq_mul_inv, mul_assoc]
  refine ⟨a, fun x y => ?_⟩
  obtain ⟨n, rfl⟩ := hex y
  induction n with
  | zero =>
    have h := hc x 1 s
    rw [mul_one, one_mul, mul_left_inj] at h
    rw [pow_zero, h1, mul_one, ← h, mul_comm]
  | succ n ih =>
    rw [pow_succ, ha', ← mul_assoc x, ha', smul_div', smul_mul', ← mul_smul]
    rw [← mul_div_assoc, ← mul_assoc, ih]
    have h := hc x (s ^ n) s
    rw [eq_div_iff_mul_eq'.mpr h.symm]
    simp only [div_eq_mul_inv, mul_inv_rev, inv_inv, mul_assoc, mul_left_comm, mul_comm]
    rw [mul_left_comm (c x (s ^ n)) (c x (s ^ n * s)),
      mul_left_comm (c x (s ^ n)) ((x * s ^ n) • b), mul_inv_cancel_left]

end MathlibExt.NumberTheory.ShafarevichRelationRank

end

/-! ## Deflating a multiplicative factor set through a normal subgroup -/

section

namespace MathlibExt.NumberTheory.ShafarevichRelationRank

variable {G B Q : Type} [Group G] [CommGroup B] [MulDistribMulAction G B] [Group Q]
  {c : G → G → B} {q : G →* Q}

private def adjust (c : G → G → B) (a : G → B) (x y : G) : B :=
  c x y * a (x * y) / (a x * (x • a y))

private theorem FactorSet.adjust (hc : FactorSet c) (a : G → B) : FactorSet (adjust c a) := by
  intro x y z
  simp only [ShafarevichRelationRank.adjust, smul_div', smul_mul', ← mul_smul, div_mul_div_comm]
  rw [mul_mul_mul_comm (c x y) _ (c (x * y) z), hc, div_eq_div_iff_mul_eq_mul, mul_assoc x y z]
  ac_rfl

private theorem adjust_eq_one_iff (a : G → B) (x y : G) :
    adjust c a x y = 1 ↔ c x y * a (x * y) = a x * (x • a y) := div_eq_one

private theorem adjust_trans (c : G → G → B) (a b : G → B) :
    adjust (adjust c a) b = adjust c (fun x => a x * b x) := by
  funext x y
  simp only [adjust, smul_mul', div_mul_eq_mul_div]
  simp only [div_eq_mul_inv, mul_inv_rev]
  ac_rfl

private lemma choose_left_adjustment (hc : FactorSet c) (hq : Function.Surjective q)
    (a : G → B) (ha : ∀ h k, q h = 1 → q k = 1 → c h k * a (h * k) = a h * (h • a k)) :
    ∃ b : G → B, ∀ h x, q h = 1 → adjust c b h x = 1 := by
  classical
  choose t ht using hq
  let r (x : G) := x * (t (q x))⁻¹
  have hr (x) : q (r x) = 1 := by simp [r, ht]
  let u (v : Q) := if v = 1 then a (t 1) else 1
  let b (x : G) := a (r x) * (r x • u (q x)) / c (r x) (t (q x))
  refine ⟨b, fun h x hh => (adjust_eq_one_iff _ _ _).mpr ?_⟩
  have he : b h = a h := by
    have e := ha (r h) (t (q h)) (hr _) ((ht _).trans hh)
    rw [show r h * t (q h) = h from inv_mul_cancel_right _ _] at e
    have hu : u (q h) = a (t (q h)) := by simp [u, hh]
    unfold b
    rw [hu, ← e, mul_div_cancel_left]
  have hr' : r (h * x) = h * r x := by simp [r, hh, mul_assoc]
  rw [he]
  unfold b
  rw [hr', map_mul, hh, one_mul, smul_div', smul_mul', ← mul_smul, ← mul_div_assoc,
    ← mul_div_assoc, ← mul_assoc (a h), ← ha h _ hh (hr x), div_eq_div_iff_mul_eq_mul]
  have h' := hc h (r x) (t (q x))
  rw [show r x * t (q x) = x from inv_mul_cancel_right _ _] at h'
  rw [mul_comm (c h x), mul_assoc _ (c h x), mul_comm (c h x), ← h']
  ac_rfl

private def VanishingH1 (q : G →* Q) (B : Type) [CommGroup B] [MulDistribMulAction G B] : Prop :=
  ∀ d : G → B, (∀ h k, q h = 1 → q k = 1 → d (h * k) = h • d k * d h) →
    ∃ u : B, ∀ h, q h = 1 → h • u / u = d h

private theorem left_rule (hc : FactorSet c) (hl : ∀ h x, q h = 1 → c h x = 1)
    (h x y : G) (hh : q h = 1) : c (h * x) y = h • c x y := by
  have e := hc h x y
  rwa [hl h x hh, hl h _ hh, one_mul, mul_one] at e

private lemma choose_right_adjustment (hc : FactorSet c) (hq : Function.Surjective q)
    (hl : ∀ h x, q h = 1 → c h x = 1) (hv : VanishingH1 q B) :
    ∃ b : G → B, (∀ h x, q h = 1 → adjust c b h x = 1) ∧
      ∀ h x, q h = 1 → adjust c b x h = 1 := by
  classical
  have hex (x : G) : ∃ u : B, (q x = 1 → u = 1) ∧
      ∀ k, q k = 1 → c x k * ((x * k * x⁻¹) • u) = u := by
    by_cases hx : q x = 1
    · exact ⟨1, fun _ => rfl, fun k _ => by rw [hl x k hx, one_mul, smul_one]⟩
    let d := fun h => c x (x⁻¹ * h * x)
    have hd (h k : G) (hh : q h = 1) (hk : q k = 1) : d (h * k) = h • d k * d h := by
      have e := hc x (x⁻¹ * h * x) (x⁻¹ * k * x)
      rw [hl (x⁻¹ * h * x) _ (by simp [hh]), smul_one, one_mul, ← mul_assoc x, mul_inv_cancel_left,
        left_rule hc hl _ _ _ hh, show x⁻¹ * h * x * (x⁻¹ * k * x) = x⁻¹ * (h * k) * x by group,
        mul_comm] at e
      exact e.symm
    obtain ⟨u, hu⟩ := hv d hd
    refine ⟨u⁻¹, fun h => (hx h).elim, fun k hk => ?_⟩
    have e := hu (x * k * x⁻¹) (by simp [hk])
    unfold d at e
    rw [show x⁻¹ * (x * k * x⁻¹) * x = k by group] at e
    rw [← e, smul_inv', div_eq_mul_inv, mul_right_comm, mul_inv_cancel, one_mul]
  choose t ht using hq
  choose u hu hR using hex
  let r (x : G) := x * (t (q x))⁻¹
  let b (x : G) := r x • u (t (q x))
  have hb (h : G) (hh : q h = 1) : b h = 1 := by simp [b, hu _ ((ht _).trans hh)]
  refine ⟨b, fun h x hh => (adjust_eq_one_iff _ _ _).mpr ?_,
    fun h x hh => (adjust_eq_one_iff _ _ _).mpr ?_⟩
  · rw [hl h x hh, hb h hh, one_mul, one_mul]
    simp [b, r, map_mul, hh, mul_smul]
  · rw [hb h hh, smul_one, mul_one]
    have e := left_rule hc hl (r x) (t (q x)) h (by simp [r, ht])
    rw [show r x * t (q x) = x from inv_mul_cancel_right _ _] at e
    have he : r (x * h) = r x * (t (q x) * h * (t (q x))⁻¹) := by simp [r, hh, mul_assoc]
    unfold b
    rw [e, he, map_mul, hh, mul_one, mul_smul (r x) (_ * _⁻¹), ← smul_mul', hR _ _ hh]

private theorem deflate_factor_set (hc : FactorSet c) (hq : Function.Surjective q)
    (hv : VanishingH1 q B) (a : G → B)
    (ha : ∀ h k, q h = 1 → q k = 1 → c h k * a (h * k) = a h * (h • a k)) :
    ∃ (b : G → B) (f : Q → Q → B), (∀ x y, adjust c b x y = f (q x) (q y)) ∧
      ∀ h, q h = 1 → ∀ u v, h • f u v = f u v := by
  obtain ⟨b, hb⟩ := choose_left_adjustment hc hq a ha
  obtain ⟨b', hl, hr⟩ := choose_right_adjustment (hc.adjust b) hq hb hv
  let C := adjust (adjust c b) b'
  have hC : FactorSet C := (hc.adjust b).adjust b'
  have h₂ (x y k : G) (hk : q k = 1) : C x (y * k) = C x y := by
    have h := hC x y k
    change ∀ h x, q h = 1 → C x h = 1 at hr
    rwa [hr _ _ hk, hr _ _ hk, smul_one, mul_one, one_mul, eq_comm] at h
  have h₁ (x y k : G) (hk : q k = 1) : C (x * k) y = C x y := by
    have h := hC x k y
    change ∀ h x, q h = 1 → C x h = 1 at hr
    change ∀ h x, q h = 1 → C h x = 1 at hl
    rw [hr _ _ hk, hl _ _ hk, smul_one, one_mul, one_mul] at h
    apply h.trans
    simpa only [mul_inv_cancel_left] using h₂ x y (y⁻¹ * (k * y)) (by simp [hk])
  choose t ht using hq
  have eq (x y x' y') (hx : q x = q x') (hy : q y = q y') : C x y = C x' y' := by
    rw [← h₁ x y (x⁻¹ * x') (by simp [hx]), mul_inv_cancel_left,
      ← h₂ x' y (y⁻¹ * y') (by simp [hy]), mul_inv_cancel_left]
  refine ⟨fun x => b x * b' x, fun u v => C (t u) (t v), fun x y => ?_, fun h hh u v => ?_⟩
  · rw [← adjust_trans]
    exact eq x y _ _ (ht _).symm (ht _).symm
  · exact (left_rule hC hl h (t u) (t v) hh).symm.trans (eq _ _ _ _ (by simp [hh]) rfl)

private theorem descend_valuation [Finite G] {D : Type} [CommGroup D] [IsMulTorsionFree D]
    (S : Subgroup G) (T : Subgroup Q) (hs : ∀ x ∈ T, ∃ y ∈ S, q y = x)
    (f : Q → Q → D) (a : G → D)
    (ha : ∀ x ∈ S, ∀ y ∈ S, f (q x) (q y) * a (x * y) = a x * a y) :
    ∃ b : Q → D, ∀ x ∈ T, ∀ y ∈ T, f x y * b (x * y) = b x * b y := by
  classical
  have h1 (x) (hx : x ∈ S) : f (q x) 1 = a 1 := by
    have h := ha x hx 1 S.one_mem
    rwa [map_one, mul_one, mul_comm (a x), mul_left_inj] at h
  have hk (k) (hk : k ∈ S) (he : q k = 1) : a k = a 1 := by
    have hpow (n : ℕ) : a (k ^ n) / a 1 = (a k / a 1) ^ n := by
      induction n with
      | zero => simp
      | succ n ih =>
        have hn := S.pow_mem hk n
        have h := ha _ hn k hk
        rw [he, h1 _ hn] at h
        rw [pow_succ, pow_succ, ← ih, div_mul_div_comm, div_eq_div_iff_mul_eq_mul,
          ← h, mul_comm (a 1) (a (k ^ n * k))]
        ac_rfl
    apply div_eq_one.mp
    apply (pow_eq_one_iff_left (orderOf_pos k).ne').mp
    rw [← hpow, pow_orderOf_eq_one, div_self']
  have he (x) (hx : x ∈ S) (y) (hy : y ∈ S) (hxy : q x = q y) : a x = a y := by
    have hm := S.mul_mem (S.inv_mem hx) hy
    have hq : q (x⁻¹ * y) = 1 := by simp [hxy]
    have h := ha _ hx _ hm
    rwa [hq, h1 x hx, hk _ hm hq, mul_inv_cancel_left, mul_comm (a 1), mul_left_inj, eq_comm] at h
  choose! r hr hr' using hs
  refine ⟨fun x => a (r x), fun x hx y hy => ?_⟩
  have hx' := hr x hx
  have hy' := hr y hy
  have h := ha _ hx' _ hy'
  rwa [hr' x hx, hr' y hy, he _ (S.mul_mem hx' hy') _ (hr _ (T.mul_mem hx hy))
    (by rw [map_mul, hr' x hx, hr' y hy, hr' _ (T.mul_mem hx hy)])] at h

end MathlibExt.NumberTheory.ShafarevichRelationRank

end

/-! ## Deflation to a subextension using Hilbert 90 -/

section

namespace MathlibExt.NumberTheory.ShafarevichRelationRank

open IntermediateField

variable {K M : Type} [Field K] [Field M] [Algebra K M] [FiniteDimensional K M]
    (L : IntermediateField K M) [IsGalois K L]

private abbrev smulU {k k' : Type} [Field k] [Field k'] [Algebra k k'] (x : Gal(k'/k)) (u : k'ˣ) :
    k'ˣ := x • u

private noncomputable abbrev down := AlgEquiv.restrictNormalHom (F := K) (K₁ := M) L
private noncomputable abbrev up := AlgEquiv.restrictScalarsHom (S := L) (A := M) K
private noncomputable abbrev embed := Units.map (algebraMap L M).toMonoidHom

omit [FiniteDimensional K M] in
private lemma down_up (x : Gal(M/L)) : down L (up L x) = 1 := by
  change up L x ∈ (down L).ker
  rw [down, IntermediateField.restrictNormalHom_ker]
  exact (L.fixingSubgroupEquiv.symm x).property

omit [FiniteDimensional K M] in
private lemma exists_up {x : Gal(M/K)} (hx : down L x = 1) : ∃ y, up L y = x := by
  change x ∈ (down L).ker at hx
  rw [down, IntermediateField.restrictNormalHom_ker] at hx
  exact ⟨L.fixingSubgroupEquiv ⟨x, hx⟩, rfl⟩

omit [FiniteDimensional K M] in
private lemma embed_smul (x : Gal(M/K)) (u : Lˣ) : embed L (smulU (down L x) u) = x • embed L u :=
  Units.ext (AlgEquiv.restrictNormal_commutes x L u)

omit [FiniteDimensional K M] [IsGalois K L] in
private lemma embed_injective : Function.Injective (embed L) := fun _ _ h =>
  Units.ext ((algebraMap L M).injective (congrArg Units.val h))

private lemma vanishingH1_down : VanishingH1 (down L) Mˣ := by
  intro d hd
  have hc : groupCohomology.IsMulCocycle₁ (fun x : Gal(M/L) => d (up L x)) := by
    intro x y
    change d (up L (x * y)) = _
    rw [map_mul]
    exact hd _ _ (down_up L x) (down_up L y)
  obtain ⟨b, hb⟩ := groupCohomology.isMulCoboundary₁_of_isMulCocycle₁_of_aut_to_units _ hc
  refine ⟨b, fun x hx => ?_⟩
  obtain ⟨x, rfl⟩ := exists_up L hx
  exact hb x

variable [IsGalois K M] {c : Gal(M/K) → Gal(M/K) → Mˣ}

private theorem deflate_field (hc : FactorSet c)
    (a : Gal(M/L) → Mˣ)
    (ha : ∀ h k, a h * h • a k = c (up L h) (up L k) * a (h * k)) :
    ∃ (b : Gal(M/K) → Mˣ) (f : Gal(L/K) → Gal(L/K) → Lˣ), FactorSet f ∧
      ∀ x y, adjust c b x y = embed L (f (down L x) (down L y)) := by
  classical
  let A := a ∘ Function.invFun (up L)
  have hi : Function.Injective (up L) := fun _ _ h => AlgEquiv.ext fun t =>
    congrArg (fun σ : Gal(M/K) => σ t) h
  have hA (x y : Gal(M/K)) (hx : down L x = 1) (hy : down L y = 1) :
      c x y * A (x * y) = A x * x • A y := by
    obtain ⟨x, rfl⟩ := exists_up L hx
    obtain ⟨y, rfl⟩ := exists_up L hy
    rw [← map_mul]
    simp only [A, Function.comp_apply, Function.leftInverse_invFun hi _]
    exact (ha x y).symm
  have hs : Function.Surjective (down L) := AlgEquiv.restrictNormalHom_surjective M
  obtain ⟨b, g, hg, hg'⟩ := deflate_factor_set hc hs (vanishingH1_down L) A hA
  have hex (x y : Gal(L/K)) : ∃ u : Lˣ, embed L u = g x y := by
    have hm : (g x y : M) ∈ L := by
      rw [← IsGalois.fixedField_fixingSubgroup L, mem_fixedField_iff]
      intro h hh
      have h1 : h ∈ (down L).ker := by rwa [down, IntermediateField.restrictNormalHom_ker]
      exact congrArg Units.val (hg' h h1 x y)
    let t : L := ⟨g x y, hm⟩
    have ht : t ≠ 0 := fun h => (g x y).ne_zero (congrArg Subtype.val h)
    exact ⟨Units.mk0 t ht, Units.ext rfl⟩
  choose f hf using hex
  have he (x y) : adjust c b x y = embed L (f (down L x) (down L y)) := by rw [hg, hf]
  refine ⟨b, f, ?_, he⟩
  intro x y z
  obtain ⟨x, rfl⟩ := hs x
  obtain ⟨y, rfl⟩ := hs y
  obtain ⟨z, rfl⟩ := hs z
  apply embed_injective L
  rw [map_mul, map_mul, embed_smul, ← map_mul (down L), ← map_mul (down L),
    ← he, ← he, ← he, ← he]
  exact hc.adjust b x y z

omit [FiniteDimensional K M] [IsGalois K M] in
private theorem inflate_split {b : Gal(M/K) → Mˣ} {f : Gal(L/K) → Gal(L/K) → Lˣ}
    (he : ∀ x y, adjust c b x y = embed L (f (down L x) (down L y)))
    (a : Gal(L/K) → Lˣ) (ha : ∀ x y, a x * smulU x (a y) = f x y * a (x * y)) :
    ∃ d : Gal(M/K) → Mˣ, ∀ x y, d x * x • d y = c x y * d (x * y) := by
  let u (x : Gal(M/K)) := embed L (a (down L x))
  refine ⟨fun x => b x * u x, fun x y => ?_⟩
  apply Eq.symm
  apply (adjust_eq_one_iff (c := c) (fun t => b t * u t) x y).mp
  rw [← adjust_trans, adjust_eq_one_iff, he]
  unfold u
  rw [map_mul, ← embed_smul, ← map_mul (embed L), ← map_mul (embed L), ha]

end MathlibExt.NumberTheory.ShafarevichRelationRank

end

/-! ## Valuations of factor sets in an unramified tower -/

section

namespace MathlibExt.NumberTheory.ShafarevichRelationRank

open NumberField IsDedekindDomain
open scoped Pointwise

variable {K M : Type} [Field K] [Field M] [Algebra K M] [NumberField M]

private def ValuationSplit (c : Gal(M/K) → Gal(M/K) → Mˣ) : Prop :=
  ∀ v : HeightOneSpectrum (𝓞 M), ∃ a : Gal(M/K) → Multiplicative ℤ,
    ∀ x y, x • v.asIdeal = v.asIdeal → y • v.asIdeal = v.asIdeal →
      v.valuationOfNeZero (c x y) * a (x * y) = a x * a y

variable {c : Gal(M/K) → Gal(M/K) → Mˣ}

private theorem valuationSplit_of_pow {p : ℕ} (hp : 0 < p) (h : ∀ x y, c x y ^ p = 1) :
    ValuationSplit c := by
  intro v
  refine ⟨fun _ => 1, fun x y _ _ => ?_⟩
  have he : (v.valuationOfNeZero (c x y)) ^ p = 1 := by rw [← map_pow, h, map_one]
  rw [(pow_eq_one_iff_left hp.ne').mp he]

open scoped NumberField.PlaceTransport in
private theorem ValuationSplit.adjusted (h : ValuationSplit c) (b : Gal(M/K) → Mˣ) :
    ValuationSplit (adjust c b) := by
  intro v
  obtain ⟨a, ha⟩ := h v
  let t := fun x => v.valuationOfNeZero (b x)
  refine ⟨fun x => a x / t x, fun x y hx hy => ?_⟩
  have hfix : x • v = v := HeightOneSpectrum.ext ((PlaceTransport.smul_asIdeal_eq_map x v).trans hx)
  have hv : v.valuationOfNeZero (x • b y) = v.valuationOfNeZero (b y) := by
    rw [← WithZero.coe_inj, v.valuationOfNeZero_eq, v.valuationOfNeZero_eq]
    exact PlaceTransport.valuation_apply_of_smul_eq hfix (b y).val
  rw [adjust, map_div, map_mul, map_mul, hv, div_mul_div_comm,
    mul_right_comm _ _ (a (x * y)), ha x y hx hy, div_mul_div_comm]
  unfold t
  rw [mul_div_mul_right_eq_div]

end MathlibExt.NumberTheory.ShafarevichRelationRank

end

/-! ## Descent of the local valuation condition -/

section

namespace MathlibExt.NumberTheory.ShafarevichRelationRank

open NumberField IsDedekindDomain IntermediateField
open scoped Pointwise

variable {K M : Type} [Field K] [Field M] [NumberField K] [NumberField M] [Algebra K M]
    (L : IntermediateField K M) [IsGalois K M] [IsGalois K L] [NumberField L]

omit [NumberField K] [NumberField M] [IsGalois K M] [NumberField L] in
private lemma under_action (P : Ideal (𝓞 M)) (x : Gal(M/K)) :
    (x • P).under (𝓞 L) = down L x • P.under (𝓞 L) := by
  ext a
  rw [Ideal.mem_under, Ideal.mem_pointwise_smul_iff_inv_smul_mem,
    Ideal.mem_pointwise_smul_iff_inv_smul_mem, Ideal.mem_under, ← map_inv]
  have h : algebraMap (𝓞 L) (𝓞 M) (down L x⁻¹ • a) = x⁻¹ • algebraMap (𝓞 L) (𝓞 M) a :=
    RingOfIntegers.ext (AlgEquiv.restrictNormal_commutes x⁻¹ L a)
  rw [h]

private lemma lift_stabilizer (P : Ideal (𝓞 M)) [P.IsPrime]
    (Q : Ideal (𝓞 L)) [P.LiesOver Q] :
    ∀ x ∈ MulAction.stabilizer Gal(L/K) Q, ∃ y ∈ MulAction.stabilizer Gal(M/K) P,
      down L y = x := by
  have : IsGalois L M := IsGalois.tower_top_of_isGalois K L M
  have : IsGaloisGroup Gal(M/L) (𝓞 L) (𝓞 M) := IsGaloisGroup.of_isFractionRing _ _ _ L M
  intro x hx
  obtain ⟨g, rfl⟩ := (show Function.Surjective (down L) from
    AlgEquiv.restrictNormalHom_surjective M) x
  have h : (g • P).LiesOver Q := by
    rw [Ideal.liesOver_iff, under_action L, ← (Ideal.LiesOver.over (P := P) (p := Q))]
    exact (MulAction.mem_stabilizer_iff.mp hx).symm
  obtain ⟨k, hk⟩ := Ideal.exists_smul_eq_of_isGaloisGroup Q (g • P) P Gal(M/L)
  refine ⟨up L k * g, MulAction.mem_stabilizer_iff.mpr ?_, by rw [map_mul, down_up, one_mul]⟩
  rw [mul_smul]
  exact hk

variable {c : Gal(M/K) → Gal(M/K) → Mˣ}

omit [NumberField K] [IsGalois K M] [IsGalois K L] [NumberField L] in
private theorem ValuationSplit.restrict (h : ValuationSplit c) :
    ValuationSplit (fun x y : Gal(M/L) => c (up L x) (up L y)) := by
  intro v
  obtain ⟨a, ha⟩ := h v
  refine ⟨fun x => a (up L x), fun x y hx hy => ?_⟩
  simp only [map_mul]
  exact ha _ _ hx hy

private theorem ValuationSplit.downstairs (h : ValuationSplit c)
    (hu : ∀ (P : Ideal (𝓞 M)) [P.IsPrime], P ≠ ⊥ → Algebra.IsUnramifiedAt (𝓞 K) P)
    (b : Gal(M/K) → Mˣ) (f : Gal(L/K) → Gal(L/K) → Lˣ)
    (he : ∀ x y, adjust c b x y = embed L (f (down L x) (down L y))) : ValuationSplit f := by
  intro v
  obtain ⟨P, hP, hPQ⟩ := Ideal.exists_ideal_over_prime_of_isIntegral_of_isDomain
    (S := 𝓞 M) v.asIdeal (by
      intro x hx
      have hx' : x = 0 := (FaithfulSMul.algebraMap_injective (𝓞 L) (𝓞 M))
        ((RingHom.mem_ker.mp hx).trans (map_zero _).symm)
      exact hx' ▸ v.asIdeal.zero_mem)
  have : P.LiesOver v.asIdeal := ⟨hPQ.symm⟩
  have hne := Ideal.ne_bot_of_liesOver_of_ne_bot v.ne_bot P
  let w : HeightOneSpectrum (𝓞 M) := ⟨P, hP, hne⟩
  have hw : w.asIdeal.ramificationIdx (𝓞 L) = 1 := by
    have hram := Ideal.ramificationIdx_eq_one_iff.mpr (hu _ hne)
    rw [Ideal.ramificationIdx_tower (R := 𝓞 K) v.asIdeal P] at hram
    exact Nat.eq_one_of_dvd_one (show P.ramificationIdx (𝓞 L) ∣ 1 from
      hram ▸ dvd_mul_left _ _)
  have hval (t : Lˣ) : w.valuationOfNeZero (embed L t) = v.valuationOfNeZero t := by
    have : w.asIdeal.LiesOver v.asIdeal := inferInstanceAs (P.LiesOver v.asIdeal)
    rw [← WithZero.coe_inj, w.valuationOfNeZero_eq, v.valuationOfNeZero_eq]
    have heq := HeightOneSpectrum.valuation_liesOver M v w (t : L)
    rw [hw, pow_one] at heq
    exact heq.symm
  obtain ⟨a, ha⟩ := h.adjusted b w
  have hd (x) (hx : x ∈ MulAction.stabilizer Gal(M/K) P) (y)
      (hy : y ∈ MulAction.stabilizer Gal(M/K) P) :
      v.valuationOfNeZero (f (down L x) (down L y)) * a (x * y) = a x * a y := by
    rw [← hval, ← he]
    exact ha _ _ hx hy
  obtain ⟨d, hd'⟩ := descend_valuation _ _ (lift_stabilizer L P v.asIdeal)
    (fun x y => v.valuationOfNeZero (f x y)) a hd
  exact ⟨d, fun x y hx hy => hd' x hx y hy⟩

end MathlibExt.NumberTheory.ShafarevichRelationRank

end

/-! ## Reduction to the norm condition in cyclic unramified extensions of prime degree -/

section

namespace MathlibExt.NumberTheory.ShafarevichRelationRank

open NumberField IsDedekindDomain IntermediateField
open scoped Pointwise

variable (p : ℕ) [Fact p.Prime]

section
variable (K M : Type) [Field K] [Field M] [NumberField K] [NumberField M]
  [Algebra K M] [IsGalois K M]

private theorem cyclic_splitting (hpOdd : Odd p) {ζ : K} (hζ : IsPrimitiveRoot ζ p)
    (hp : Nat.card Gal(M/K) = p)
    (hu : ∀ (P : Ideal (𝓞 M)) [P.IsPrime], P ≠ ⊥ → Algebra.IsUnramifiedAt (𝓞 K) P)
    (c : Gal(M/K) → Gal(M/K) → Mˣ) (hc : FactorSet c) (hv : ValuationSplit c) :
    ∃ d : Gal(M/K) → Mˣ, ∀ x y, d x * x • d y = c x y * d (x * y) := by
  have : IsCyclic Gal(M/K) := isCyclic_of_prime_card hp
  obtain ⟨s, hs⟩ := IsCyclic.exists_generator (α := Gal(M/K))
  have hloc (v : HeightOneSpectrum (𝓞 M)) (h : ∀ x : Gal(M/K), x • v.asIdeal = v.asIdeal) :
      ∃ a : Multiplicative ℤ, v.valuationOfNeZero (∏ x, c x s) = a ^ p := by
    obtain ⟨a, ha⟩ := hv v
    refine ⟨a s, ?_⟩
    have e := Fintype.prod_congr _ _ (fun x => ha x s (h x) (h s))
    have e' : (∏ x, a (x * s)) = ∏ x, a x := Equiv.prod_comp (Equiv.mulRight s) a
    rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, e', Finset.prod_const,
      Finset.card_univ, ← Nat.card_eq_fintype_card, hp, ← map_prod, mul_comm _ (a s ^ p),
      mul_left_inj] at e
    exact e
  obtain ⟨b, hb⟩ := NormBound.cyclic_norm hpOdd hζ hp hu _ (hc.prod_fixed s) hloc
  exact hc.split_of_norm s hs b hb

variable (L : IntermediateField K M) [IsGalois K L] [NumberField L]

omit [IsGalois K M] [IsGalois K L] in
private lemma unram_top
    (hu : ∀ (P : Ideal (𝓞 M)) [P.IsPrime], P ≠ ⊥ → Algebra.IsUnramifiedAt (𝓞 K) P)
    (P : Ideal (𝓞 M)) [P.IsPrime] (hP : P ≠ ⊥) : Algebra.IsUnramifiedAt (𝓞 L) P := by
  have e := Ideal.ramificationIdx_eq_one_iff.mpr (hu P hP)
  rw [Ideal.ramificationIdx_tower (R := 𝓞 K) (P.under (𝓞 L)) P] at e
  exact Ideal.ramificationIdx_eq_one_iff.mp (Nat.eq_one_of_dvd_one
    ((dvd_mul_left _ _).trans e.dvd))

omit [IsGalois K M] [IsGalois K L] in
private lemma unram_bottom
    (hu : ∀ (P : Ideal (𝓞 M)) [P.IsPrime], P ≠ ⊥ → Algebra.IsUnramifiedAt (𝓞 K) P)
    (Q : Ideal (𝓞 L)) [Q.IsPrime] (hQ : Q ≠ ⊥) : Algebra.IsUnramifiedAt (𝓞 K) Q := by
  obtain ⟨P, hP, e⟩ := Ideal.exists_ideal_over_prime_of_isIntegral_of_isDomain (S := 𝓞 M) Q
    (by
      intro x hx
      have hx' : x = 0 := (FaithfulSMul.algebraMap_injective (𝓞 L) (𝓞 M))
        ((RingHom.mem_ker.mp hx).trans (map_zero _).symm)
      exact hx' ▸ Q.zero_mem)
  have : P.LiesOver Q := ⟨e.symm⟩
  have h := Ideal.ramificationIdx_eq_one_iff.mpr (hu P (Ideal.ne_bot_of_liesOver_of_ne_bot hQ P))
  rw [Ideal.ramificationIdx_tower (R := 𝓞 K) Q P] at h
  exact Ideal.ramificationIdx_eq_one_iff.mp (Nat.eq_one_of_dvd_one
    ((dvd_mul_right _ _).trans h.dvd))

end

private theorem split_unramified (hpOdd : Odd p) (n : ℕ) (K M : Type) [Field K] [Field M]
    [NumberField K] [NumberField M] [Algebra K M] [IsGalois K M]
    {ζ : K} (hζ : IsPrimitiveRoot ζ p) (hn : Nat.card Gal(M/K) = n) (hp : IsPGroup p Gal(M/K))
    (hu : ∀ (P : Ideal (𝓞 M)) [P.IsPrime], P ≠ ⊥ → Algebra.IsUnramifiedAt (𝓞 K) P)
    (c : Gal(M/K) → Gal(M/K) → Mˣ) (hc : FactorSet c) (hv : ValuationSplit c) :
    ∃ d : Gal(M/K) → Mˣ, ∀ x y, d x * x • d y = c x y * d (x * y) := by
  induction n using Nat.strong_induction_on generalizing K with
  | ind n ih =>
    cases subsingleton_or_nontrivial (Gal(M/K)) with
    | inl ht =>
      refine ⟨fun _ => c 1 1, fun x y => ?_⟩
      simp only [Subsingleton.elim x 1, Subsingleton.elim y 1, one_smul]
    | inr ht =>
      obtain ⟨N, hN, -⟩ := (eq_top_or_exists_le_coatom (⊥ : Subgroup Gal(M/K))).resolve_left
        bot_ne_top
      have : Group.IsNilpotent Gal(M/K) := hp.isNilpotent
      have : N.Normal := Subgroup.NormalizerCondition.normal_of_coatom N
        Group.normalizerCondition_of_isNilpotent hN
      let L := fixedField N
      have : NumberField L := NumberField.of_module_finite K L
      have : IsGalois K L := inferInstanceAs (IsGalois K (fixedField N))
      have : IsGalois L M := IsGalois.tower_top_of_isGalois K L M
      have hcard : Nat.card Gal(L/K) = p := by
        rw [← Nat.card_congr (IsGalois.normalAutEquivQuotient N).toEquiv]
        exact (hp.isCoatom_iff_index_eq_prime).mp hN
      have hp' : IsPGroup p Gal(M/L) := hp.of_injective (up L)
        (fun _ _ e => AlgEquiv.ext fun t => congrArg (fun σ : Gal(M/K) => σ t) e)
      have hlt : Nat.card Gal(M/L) < n := by
        rw [← hn, IsGalois.card_aut_eq_finrank, IsGalois.card_aut_eq_finrank,
          ← Module.finrank_mul_finrank K L M, ← IsGalois.card_aut_eq_finrank K L, hcard]
        simpa only [one_mul] using Nat.mul_lt_mul_of_pos_right (Fact.out : p.Prime).one_lt
          (Module.finrank_pos : 0 < Module.finrank L M)
      have hc' : FactorSet (fun x y : Gal(M/L) => c (up L x) (up L y)) := by
        intro x y z
        simp only [map_mul]
        exact hc _ _ _
      obtain ⟨a, ha⟩ := ih _ hlt L (hζ.map_of_injective (algebraMap K L).injective) rfl hp'
        (unram_top K M L hu) _ hc' (hv.restrict L)
      obtain ⟨b, f, hf, he⟩ := deflate_field L hc a ha
      obtain ⟨d, hd⟩ := cyclic_splitting p K L hpOdd hζ hcard (unram_bottom K M L hu) f hf
        (hv.downstairs L hu b f he)
      exact inflate_split L he d hd

end MathlibExt.NumberTheory.ShafarevichRelationRank

end

/-! ## The relation rank -/

section

open NumberField IsDedekindDomain MathlibExt.NumberTheory.ShafarevichRelationRankWanted.NumberTheory

namespace MathlibExt.NumberTheory.ShafarevichRelationRank

variable (F : Type) [Field F] [NumberField F] (p : ℕ) [Fact p.Prime]

local notation "Γ" => MaxUnramifiedProPGaloisGroup F p
local notation "A" => AlgebraicClosure F

open IntermediateField

private theorem cyclotomic_factor_set (hpOdd : Odd p) (K M : Type) [Field K] [Field M]
    [NumberField K] [NumberField M] [Algebra K M] [IsGalois K M]
    (hp : IsPGroup p Gal(M/K))
    (hu : ∀ (P : Ideal (𝓞 M)) [P.IsPrime], P ≠ ⊥ → Algebra.IsUnramifiedAt (𝓞 K) P)
    {z : K} (hz : IsPrimitiveRoot z p) (g : Gal(M/K) → Gal(M/K) → ZMod p)
    (hg : ∀ x y w, g x y + g (x * y) w = g y w + g x (y * w)) :
    ∃ a : Gal(M/K) → Mˣ, ∀ x y, (a x : M) * x (a y : M) =
        algebraMap K M z ^ (g x y).val * (a (x * y) : M) := by
  let ζ := algebraMap K M z
  have hζ : IsPrimitiveRoot ζ p := hz.map_of_injective (algebraMap K M).injective
  let c (x y : Gal(M/K)) := Units.mk0 (ζ ^ (g x y).val)
    (pow_ne_zero _ (hζ.ne_zero (Fact.out : p.Prime).ne_zero))
  have hc : FactorSet c := by
    obtain ⟨_, _, hadd⟩ := log_pow hζ
    intro x y w
    apply Units.ext
    change ζ ^ (g x y).val * ζ ^ (g (x * y) w).val =
      x (ζ ^ (g y w).val) * ζ ^ (g x (y * w)).val
    rw [map_pow, show x ζ = ζ from x.commutes z, ← hadd, ← hadd, hg]
  have hv : ValuationSplit c := by
    apply valuationSplit_of_pow (Fact.out : p.Prime).pos
    intro x y
    apply Units.ext
    change (ζ ^ (g x y).val) ^ p = 1
    rw [← pow_mul, Nat.mul_comm, pow_mul, hζ.pow_eq_one, one_pow]
  obtain ⟨d, hd⟩ := split_unramified p hpOdd _ K M hz rfl hp hu c hc hv
  exact ⟨d, fun x y => congrArg Units.val (hd x y)⟩

private theorem splits_over_closure (hpOdd : Odd p) (E : IntermediateField F A)
    [FiniteDimensional F E] [IsGalois F E] (hp : IsPGroup p Gal(E/F))
    (hun : ∀ (P : Ideal (𝓞 E)) [P.IsPrime], P ≠ ⊥ → Algebra.IsUnramifiedAt (𝓞 F) P)
    (f : Gal(E/F) → Gal(E/F) → ZMod p)
    (hz : ∀ x y w, f x y + f (x * y) w = f y w + f x (y * w)) :
    ∃ b : C(Gal(A/F), ZMod p), ∀ x y : Gal(A/F),
      f (x.restrictNormal E) (y.restrictNormal E) = b x + b y - b (x * y) := by
  obtain ⟨z, hz'⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot A p
  let K := F⟮z⟯
  let M := E ⊔ K
  have hK : IsCyclotomicExtension {p} F K := hz'.intermediateField_adjoin_isCyclotomicExtension F
  have : IsGalois F K := IsCyclotomicExtension.isGalois {p} F K
  have : FiniteDimensional F K := adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral z)
  have : FiniteDimensional F M := inferInstanceAs (FiniteDimensional F ↥(E ⊔ K))
  have : IsGalois F M := { to_isSeparable := inferInstance,
                           to_normal := inferInstanceAs (Normal F ↥(E ⊔ K)) }
  have : NumberField K := NumberField.of_module_finite F K
  have : NumberField M := NumberField.of_module_finite F M
  let : Algebra E M := (inclusion (show E ≤ M from le_sup_left)).toRingHom.toAlgebra
  let : Algebra K M := (inclusion (show K ≤ M from le_sup_right)).toRingHom.toAlgebra
  have : IsScalarTower F E M := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : IsScalarTower F K M := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : IsScalarTower E M A := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : IsScalarTower K M A := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : IsGalois K M := IsGalois.tower_top_of_isGalois F K M
  let π := restrictBase F K E M
  have hpM : IsPGroup p Gal(M/K) := hp.of_injective π (restrictBase_injective F K E M rfl)
  let w : K := ⟨z, mem_adjoin_simple_self F z⟩
  have hw : IsPrimitiveRoot w p := IsPrimitiveRoot.of_map_of_injective
    (f := algebraMap K A) (ζ := w) hz' (algebraMap K A).injective
  let g := fun x y => f (π x) (π y)
  have hg (x y t) : g x y + g (x * y) t = g y t + g x (y * t) := by
    simp only [g, map_mul, hz]
  obtain ⟨a, ha⟩ := cyclotomic_factor_set p hpOdd K M hpM
    (unramified_base_change F K E M rfl hun) hw g hg
  obtain ⟨β, hβ0, hβ⟩ := radical_of_factor_set p a hw g ha
  obtain ⟨s, hs, hs', hm⟩ := baseChange_restriction F z M
  let ρ := AlgEquiv.restrictNormalHom (F := F) (K₁ := A) E
  have hπ (x : Gal(A/F)) (hx : x z = z) : π (s x) = ρ x := by
    change AlgEquiv.restrictNormalHom (F := F) E ((s x).restrictScalars F) = ρ x
    rw [hs' x hx]
    exact (IsScalarTower.AlgEquiv.restrictNormalHom_comp_apply E M x).symm
  have hsA (x : Gal(A/F)) (hx : x z = z) (m : M) :
      algebraMap M A (s x m) = x (algebraMap M A m) := by
    change algebraMap M A ((s x).restrictScalars F m) = _
    rw [hs' x hx, AlgEquiv.restrictNormal_commutes]
  apply splitting_of_radical hz' ρ hp f (algebraMap M A β) ((map_ne_zero _).mpr hβ0)
    (fun x => algebraMap M A (a (s x))) (hs.comp (fun t => algebraMap M A (a t)))
  · intro x hx
    rw [← hsA x hx, ← map_pow, ← map_mul, hβ]
  · intro x y hx hy
    rw [← hsA x hx, ← map_mul, ha, map_mul, map_pow, ← IsScalarTower.algebraMap_apply,
      hm x y hx hy]
    unfold g
    rw [hπ x hx, hπ y hy]
    rfl

private theorem finite_lifts (hpOdd : Odd p) {ι : Type} [Finite ι] (U : OpenNormalSubgroup Γ)
    (f : ι → Γ → Γ → ZMod p)
    (hU : ∀ i x x' y y', x⁻¹ * x' ∈ U → y⁻¹ * y' ∈ U → f i x' y' = f i x y)
    (hz : ∀ i x y w, f i x y + f i (x * y) w = f i y w + f i x (y * w)) :
    ∃ (L : IntermediateField F A) (_ : FiniteDimensional F L) (_ : IsGalois F L)
      (S : Finset (HeightOneSpectrum (𝓞 F))),
      (∀ v : HeightOneSpectrum (𝓞 F), (p : 𝓞 F) ∈ v.asIdeal → v ∈ S) ∧
      ∀ (M : IntermediateField F A) [FiniteDimensional F M] [IsGalois F M], L ≤ M →
        ∃ (q : Gal(M/F) →* (Γ ⧸ U.toSubgroup)) (b : ι → Gal(M/F) → ZMod p),
          (∀ (P : Ideal (𝓞 M)) [P.IsPrime], P ≠ ⊥ → P.inertia Gal(M/F) ≤ q.ker) ∧
          (∀ i, Translates q (b i)) ∧ (∀ i, UnramifiedOutside F p M S (b i)) ∧
          ∀ i (x y : Gal(A/F)), f i (toUnram F p x) (toUnram F p y) =
            b i (x.restrictNormal M) + b i (y.restrictNormal M)
              - b i ((x * y).restrictNormal M) := by
  classical
  obtain ⟨E, ⟨hEfin, hEgal, hpE, huE⟩, hE⟩ := exists_unram_period F p U
  let r := toUnram F p
  let t := AlgEquiv.restrictNormalHom (F := F) (K₁ := A) E
  have ht : Function.Surjective t := AlgEquiv.restrictNormalHom_surjective A
  choose a ha using fun x => ht x
  let g := fun i x y => f i (r (a x)) (r (a y))
  have hs (x : Gal(A/F)) : (r x)⁻¹ * r (a (t x)) ∈ U := by
    rw [← map_inv, ← map_mul]
    apply hE
    rw [← E.restrictNormalHom_ker]
    change t (x⁻¹ * a (t x)) = 1
    rw [map_mul, ha, map_inv, inv_mul_cancel]
  have hg (i) (x y : Gal(A/F)) : g i (t x) (t y) = f i (r x) (r y) :=
    hU i _ _ _ _ (hs x) (hs y)
  have hg' (i) (x y z : Gal(E/F)) :
      g i x y + g i (x * y) z = g i y z + g i x (y * z) := by
    obtain ⟨x, rfl⟩ := ht x
    obtain ⟨y, rfl⟩ := ht y
    obtain ⟨z, rfl⟩ := ht z
    rw [← map_mul, ← map_mul, hg, hg, hg, hg, map_mul, map_mul]
    exact hz i _ _ _
  choose B hB using fun i => splits_over_closure F p hpOdd E hpE huE (g i) (hg' i)
  obtain ⟨L, hLfin, hLgal, hL⟩ := exists_cochain_layer F p B
  have : NumberField L := NumberField.of_module_finite F L
  obtain ⟨S, hpS, hS⟩ := finite_ramification_set F p L
  have hgal : IsGalois F (E ⊔ L : IntermediateField F A) :=
    { to_isSeparable := inferInstance, to_normal := inferInstance }
  refine ⟨E ⊔ L, inferInstance, hgal, S, hpS, ?_⟩
  intro M _ _ hM
  have hEM := (sup_le_iff.mp hM).1
  have hLM := (sup_le_iff.mp hM).2
  let s := AlgEquiv.restrictNormalHom (F := F) (K₁ := A) M
  have hsur : Function.Surjective s := AlgEquiv.restrictNormalHom_surjective A
  choose a' ha' using fun x => hsur x
  let b := fun i x => B i (a' x)
  have hb (i) (x) : b i (s x) = B i x := by
    apply hL
    apply IntermediateField.fixingSubgroup_le hLM
    rw [← M.restrictNormalHom_ker]
    change s (x⁻¹ * a' (s x)) = 1
    rw [map_mul, ha', map_inv, inv_mul_cancel]
  let π := QuotientGroup.mk' U.toSubgroup
  have hk : s.ker ≤ (π.comp r).ker := by
    intro x hx
    change π (r x) = 1
    apply (QuotientGroup.eq_one_iff _).mpr
    apply hE
    apply IntermediateField.fixingSubgroup_le hEM
    rwa [← M.restrictNormalHom_ker]
  let q := s.liftOfSurjective hsur ⟨π.comp r, hk⟩
  have hq (x) : q (s x) = π (r x) := by simp [q]
  have hδ (i) (x y : Gal(A/F)) : f i (r x) (r y) = b i (s x) + b i (s y) - b i (s (x * y)) := by
    rw [hb, hb, hb, ← hg]
    exact hB i x y
  refine ⟨q, b, ?_, ?_, ?_, hδ⟩
  · intro P hP hP' z hz
    obtain ⟨x, rfl⟩ := hsur z
    rw [MonoidHom.mem_ker, hq]
    apply (QuotientGroup.eq_one_iff _).mpr
    apply hE
    let : Algebra E M := (IntermediateField.inclusion hEM).toRingHom.toAlgebra
    apply fixes_of_inertia F hEM P _ x hz
    intro Q _ hPQ
    apply huE
    intro hQ
    exact hP' (Ideal.eq_bot_of_under_eq_bot (hPQ.over.symm.trans hQ))
  · intro i
    let j : (Γ ⧸ U.toSubgroup) → Γ := Function.surjInv (QuotientGroup.mk'_surjective U.toSubgroup)
    have hj (x : Γ) : x⁻¹ * j (π x) ∈ U :=
      QuotientGroup.eq.mp (Function.rightInverse_surjInv (QuotientGroup.mk'_surjective U.toSubgroup)
        (π x)).symm
    apply translates_of_split (f := fun x y => f i (j x) (j y))
    intro x y
    obtain ⟨x, rfl⟩ := hsur x
    obtain ⟨y, rfl⟩ := hsur y
    rw [hq, hq, ← map_mul, hU i _ _ _ _ (hj (r x)) (hj (r y)), hδ]
  · intro i v hv P hP z hz
    obtain ⟨x, rfl⟩ := hsur z
    have : P.IsPrime := hP.1
    have : P.LiesOver v.asIdeal := hP.2
    have hx : x ∈ L.fixingSubgroup := by
      let : Algebra L M := (IntermediateField.inclusion hLM).toRingHom.toAlgebra
      have : IsScalarTower F L M := IsScalarTower.of_algebraMap_eq fun _ => rfl
      apply fixes_of_inertia F hLM P _ x hz
      intro Q hQ hPQ
      exact hS v hv Q ⟨hQ, Ideal.LiesOver.tower_bot P Q _⟩
    rw [hb, ← map_one s, hb]
    exact hL i 1 x (by rw [inv_one, one_mul]; exact hx)

private theorem bound_of_count {n t w u d : ℕ} (h : n * t ≤ p ^ w * p ^ d)
    (ht : p ^ w ≤ t * p ^ u) : n ≤ p ^ (d + u) := by
  have htpos : 0 < t := Nat.pos_of_ne_zero fun hz => by
    rw [hz, zero_mul] at ht
    exact (pow_pos (Fact.out : p.Prime).pos w).not_ge ht
  apply Nat.le_of_mul_le_mul_right _ htpos
  refine h.trans ((Nat.mul_le_mul_right (p ^ d) ht).trans ?_)
  rw [pow_add]
  exact le_of_eq (by ac_rfl)

private theorem shafarevich_core (hpOdd : Odd p) :
    H2Finite p Γ ∧ relationRank p Γ ≤ Module.finrank (ZMod p) (contHom p Γ) +
      Module.finrank (ZMod p) (Additive (𝓞 F)ˣ →+ ZMod p) := by
  have := finiteDimensional_contHom F p
  apply finite_rank_of_cocycle_count p Γ
  intro ι _ U f hU hz hf
  obtain ⟨L, _, _, S, hpS, hL⟩ := finite_lifts F p hpOdd U f hU hz
  obtain ⟨M, _, _, hLM, T, hT, hχ⟩ := global_characters F p S hpS L
  have : NumberField M := NumberField.of_module_finite F M
  obtain ⟨q, b, hq, htr, hun, hb⟩ := hL M hLM
  let w : ι × T → Gal(M/F) → ZMod p := fun z x => b z.1 x + z.2.val (Additive.ofMul x)
  have hw (z : ι × T) : Translates q (w z) := (htr z.1).add_char z.2.val
  have hwS (z : ι × T) : UnramifiedOutside F p M S (w z) :=
    (hun z.1).add_char z.2.val (hχ _ z.2.property)
  let v := fun z => inertialValues F p M (w z)
  have hv : Nat.card (Set.range v) ≤ p ^ weight F p S := local_count F p M S q hq w hw hwS
  refine bound_of_count p (t := T.card) (w := weight F p S) ?_ hT
  refine le_trans ?_ (Nat.mul_le_mul_right _ hv)
  refine splitting_count (toUnram F p) (toUnram_surjective F p)
    (AlgEquiv.restrictNormalHom M) (AlgEquiv.restrictNormalHom_surjective A)
    f hf b hb T (Set.rangeFactorization v) ?_
  intro i j χ ψ he
  have h := congrArg Subtype.val he
  apply exists_unramified_cochain F p M hpOdd (isPGroup_quotient_openNormalSubgroup F p U) hq
    ((hw (i, χ)).sub (hw (j, ψ)))
  intro P _ hP σ hσ
  have he' : w (i, χ) σ - w (i, χ) 1 = w (j, ψ) σ - w (j, ψ) 1 :=
    congrFun h (⟨σ, P, inferInstance, hP, hσ⟩ : InertialElements F M)
  linear_combination he'

end MathlibExt.NumberTheory.ShafarevichRelationRank

end

namespace MathlibExt.NumberTheory.ShafarevichRelationRankWanted.NumberTheory

open MathlibExt.NumberTheory.ShafarevichRelationRank

/-- **Shafarevich's relation-rank bound.** Let $F$ be a number field, let $p$ be an odd prime,
and let $G = \mathrm{Gal}(F^{\mathrm{un},p}/F)$ be the Galois group of the maximal unramified
pro-$p$ extension of $F$. Write $d(G)$ for the generator rank and $r(G)$ for the relation rank
of $G$, $r_1$ and $r_2$ for the numbers of real and complex places of $F$, and $\delta$ for $1$
if $F$ contains a primitive $p$-th root of unity and $0$ otherwise. Then the continuous
cohomology group $H^2(G, \mathbb{F}_p)$ with trivial coefficients is finite-dimensional over
$\mathbb{F}_p$, and
$$r(G) \le d(G) + (r_1 + r_2 - 1) + \delta.$$

Source: D. C. Mayer, *New number fields with known p-class tower*, Tatra Mt. Math. Publ. 64 (2015),
21–57 (Theorem 5.1, S=∅; arXiv:1510.00565); H. Koch, *Galois Theory of p-Extensions*, Springer 2002
(Theorems 11.5 and 11.8); I. R. Shafarevich, *Extensions with prescribed ramification points*
(1963). Lean hypothesis: https://github.com/logical-intelligence/erdos-unit-distance
(Hyp_ShafarevichRelationRankBound). Via leanprover/lean-eval@38361be, problem
`shafarevich_relation_rank_bound`. -/
public theorem shafarevich_relation_rank_bound
    (F : Type) [Field F] [NumberField F] (p : ℕ) [Fact p.Prime] (_hpOdd : Odd p) :
    H2Finite p (MaxUnramifiedProPGaloisGroup F p) ∧
      (open Classical in
       relationRank p (MaxUnramifiedProPGaloisGroup F p) ≤
        generatorRank (MaxUnramifiedProPGaloisGroup F p) +
          (NumberField.InfinitePlace.nrRealPlaces F +
            NumberField.InfinitePlace.nrComplexPlaces F - 1) +
          (if ∃ ζ : F, IsPrimitiveRoot ζ p then 1 else 0)) := by
  obtain ⟨hfin, hle⟩ := shafarevich_core F p _hpOdd
  refine ⟨hfin, ?_⟩
  rw [generatorRank_eq_finrank_contHom F p, add_assoc, ← finrank_addMonoidHom_units F p]
  exact hle

end MathlibExt.NumberTheory.ShafarevichRelationRankWanted.NumberTheory
