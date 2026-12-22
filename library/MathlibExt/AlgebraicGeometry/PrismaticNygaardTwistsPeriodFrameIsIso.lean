/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.PrismaticSyntomicModels
public import MathlibExt.AlgebraicGeometry.PrismaticNygaardTwistsPeriodGeneratorCongruence

/-!
# Period frame isomorphism

`periodFrameIsIso` identifies the classical Breuil–Kisin seed with the scalar module
using the compatible family of period-product generators.
-/

@[expose] public noncomputable section

namespace WantedExt.AlgebraicGeometry.PrismaticNygaardTwists

open CategoryTheory
open MathlibExt.RingTheory MathlibExt.RingTheory.BoundedPrisms
open MathlibExt.AlgebraicGeometry.PrismaticBreuilKisinSeeds
open MathlibExt.AlgebraicGeometry.PrismaticPeriodFrames

section Helpers

variable {p : ℕ} [Fact p.Prime] {P : Prism.{0} p}
  {hPerfect : Function.Bijective (DeltaRing.frobenius p P.ring)}
  (G : Generator p P hPerfect)

private theorem periodIdeal_eq_span_product (n : ℕ) :
    periodIdeal p P n = Ideal.span {G.product n} := by
  have hmap (i : ℕ) :
      P.ideal.map (phiPower p P i) = Ideal.span {phiPower p P i G.value} := by
    rw [G.ideal, Ideal.map_span, Set.image_singleton]
  induction n with
  | zero => exact hmap 1
  | succ n ih =>
    rw [periodIdeal, Generator.product, ih, hmap, Ideal.span_singleton_mul_span_singleton]

private theorem conormal_eq_smul_vector (T : DividedConormalTower p P) (n : ℕ)
    (x : (periodIdeal p P n).Cotangent) :
    ∃ d : P.ring, d • (G.vector T).val n = x := by
  obtain ⟨z, rfl⟩ := (periodIdeal p P n).toCotangent_surjective x
  have hz : z.val ∈ Ideal.span {G.product n} :=
    le_of_eq (periodIdeal_eq_span_product G n) z.property
  obtain ⟨d, hd⟩ := Ideal.mem_span_singleton'.mp hz
  refine ⟨d, ?_⟩
  change d • (periodIdeal p P n).toCotangent ⟨G.product n, G.product_mem n⟩ = _
  rw [← map_smul]
  exact congrArg (periodIdeal p P n).toCotangent (Subtype.ext hd)

end Helpers

/-- Let $p$ be a prime, $(P, I)$ a perfect prism, $L$ a classical Breuil–Kisin seed for it, and $G$
a period generator: a unit $\varepsilon$ with $\varphi(\varepsilon) = \varepsilon^p$ and
$\varepsilon \equiv 1 \pmod I$ such that $I = (\xi)$ for
$\xi = \sum_{k < p} \varphi^{-1}(\varepsilon)^k$ and
$\varphi^{n+2}(\xi) - p \in \varphi(I) \cdots \varphi^{n+1}(I)$ for all $n$. Then the map $P \to L$,
$a \mapsto a e$, is an isomorphism of $P$-modules, where $e \in L$ is the compatible family of the
classes of $\varphi(\xi)\varphi^2(\xi) \cdots \varphi^{n+1}(\xi)$ in the conormal modules. -/
public theorem periodFrameIsIso
    (p : ℕ) [Fact p.Prime] (P : Prism.{0} p)
    (hPerfect : Function.Bijective (DeltaRing.frobenius p P.ring))
    (L : ClassicalSeed p P) (G : Generator p P hPerfect) :
    IsIso (frameHom p P hPerfect L G) := by
  let := L.free
  let := L.invertible
  obtain ⟨e⟩ := (Module.Invertible.free_iff_linearEquiv
    (R := P.ring) (M := L.tower.SeedModule)).mp inferInstance
  let b := e.symm 1
  let a := e (G.vector L.tower)
  have hv : a • b = G.vector L.tower := by
    apply e.injective
    simp [b, a, smul_eq_mul]
  have hb (n : ℕ) : a • b.val n = (G.vector L.tower).val n :=
    congrArg (fun z : L.tower.SeedModule ↦ z.val n) hv
  choose c hc using fun n ↦ conormal_eq_smul_vector G L.tower n (b.val n)
  -- The coefficient of the period vector in the chosen basis acts invertibly at each level.
  have hfix (n : ℕ) (x : (periodIdeal p P n).Cotangent) : a • (c n • x) = x := by
    obtain ⟨d, rfl⟩ := conormal_eq_smul_vector G L.tower n x
    rw [smul_comm (c n) d, smul_comm a d, hc n, hb n]
  have hinj (n : ℕ) :
      Function.Injective (fun x : (periodIdeal p P n).Cotangent ↦ a • x) := by
    intro x z h
    have h' := congrArg (fun t ↦ c n • t) h
    simpa only [smul_comm (c n) a, hfix] using h'
  let y : L.tower.SeedModule := ⟨fun n ↦ c n • b.val n, by
    intro n
    change L.tower.transition n (c (n + 1) • b.val (n + 1)) = c n • b.val n
    apply hinj n
    dsimp only
    rw [← map_smul, hfix, hfix]
    exact b.property n⟩
  have hy : a • y = b := Subtype.ext (funext fun n ↦ hfix n (b.val n))
  have ha : a * e y = 1 := by
    simpa only [map_smul, smul_eq_mul, b, LinearEquiv.apply_symm_apply] using congrArg e hy
  have ha' : e y * a = 1 := (mul_comm _ _).trans ha
  let f := (frameHom p P hPerfect L G).hom
  have he (r : P.ring) : e (f r) = r * a := e.map_smul r _
  have hf : Function.Bijective f := by
    constructor
    · intro r s hrs
      have h := congrArg (fun t ↦ e t * e y) hrs
      change e (f r) * e y = e (f s) * e y at h
      simpa only [he, mul_assoc, ha, mul_one] using h
    · intro x
      refine ⟨e x * e y, e.injective ?_⟩
      rw [he, mul_assoc, ha', mul_one]
  let iso := (LinearEquiv.ofBijective f hf).toModuleIso
  change IsIso iso.hom
  infer_instance

end WantedExt.AlgebraicGeometry.PrismaticNygaardTwists
