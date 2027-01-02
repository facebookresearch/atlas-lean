/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicGeometry.ZetaFunction.Internal.PointCounts
public import MathlibExt.AlgebraicGeometry.ZetaFunction.Internal.VirtualTraces
public import MathlibExt.AlgebraicGeometry.ZetaFunction.Internal.SplittingFunction

@[expose] public section

/-!
# Dwork's rationality theorem

For a separated scheme `X` of finite type over a finite field `F`, the number of points of `X`
over every finite extension of `F` of degree `m` is `∑ α ∈ P, α ^ m - ∑ β ∈ N, β ^ m` for two
fixed disjoint finite multisets `P` and `N` of nonzero complex numbers.

## Main definitions

* `MathlibExt.AlgebraicGeometry.ZetaFunction.IsZetaPair`: two such multisets for a scheme.

## Main results

* `MathlibExt.AlgebraicGeometry.ZetaFunction.exists_isZetaPair`: Dwork's rationality theorem.

## References

* B. Dwork, *On the rationality of the zeta function of an algebraic variety*, Amer. J. Math. 82
  (1960), 631–648.
-/

open AlgebraicGeometry CategoryTheory Filter Topology

namespace MathlibExt.AlgebraicGeometry.ZetaFunction

open Internal

universe u

variable {F : Type u} [Field F]

/-- A zeta pair of a scheme $X$ over a field $F$ is a pair $(P, N)$ of finite multisets of complex
numbers such that $0 \notin P$, $0 \notin N$, $P$ and $N$ have no element in common, and for every
finite field extension $E$ of $F$ of degree $m$ the number of morphisms
$\operatorname{Spec} E \to X$ over $\operatorname{Spec} F$ is
$\sum_{\alpha \in P} \alpha^m - \sum_{\beta \in N} \beta^m$, sums counted with multiplicity. The
number of morphisms is the cardinality `Nat.card`, which is $0$ for an infinite set. -/
def IsZetaPair (X : Over (Spec (.of F))) (P N : Multiset ℂ) : Prop :=
  (0 : ℂ) ∉ P ∧ (0 : ℂ) ∉ N ∧ Disjoint P N ∧
    ∀ (E : Type u) [Field E] [Algebra F E] [FiniteDimensional F E],
      (Nat.card (.mk (Spec.map <| CommRingCat.ofHom <| algebraMap F E) ⟶ X) : ℂ) =
        (P.map (· ^ Module.finrank F E)).sum - (N.map (· ^ Module.finrank F E)).sum

private lemma sum_filter_zero (M : Multiset ℂ) {k : ℕ} (hk : k ≠ 0) :
    ((M.filter (· ≠ 0)).map (· ^ k)).sum = (M.map (· ^ k)).sum := by
  induction M using Multiset.induction_on with
  | empty => simp
  | cons x M ih =>
    by_cases hx : x = 0
    · simp [hx, hk, ih]
    · simp [hx, ih]

private lemma cancel_spectra {X : Over (Spec (.of F))} (A B : Multiset ℂ)
    (h : ∀ (E : Type u) [Field E] [Algebra F E] [FiniteDimensional F E],
      (Nat.card (.mk (Spec.map <| CommRingCat.ofHom <| algebraMap F E) ⟶ X) : ℂ) =
        (A.map (· ^ Module.finrank F E)).sum - (B.map (· ^ Module.finrank F E)).sum) :
    ∃ P N, IsZetaPair X P N := by
  let P := A.filter (· ≠ 0)
  let N := B.filter (· ≠ 0)
  refine ⟨P - N, N - P, ?_, ?_, ?_, ?_⟩
  · exact fun hz => (Multiset.mem_filter.mp (Multiset.mem_of_le
      (Multiset.sub_le_self P N) hz)).2 rfl
  · exact fun hz => (Multiset.mem_filter.mp (Multiset.mem_of_le
      (Multiset.sub_le_self N P) hz)).2 rfl
  · apply Multiset.disjoint_left.mpr
    intro α hp hn
    rw [← Multiset.count_pos, Multiset.count_sub] at hp hn
    omega
  · intro E _ _ _
    have hp : Module.finrank F E ≠ 0 := Module.finrank_pos.ne'
    have he : P - N + N = N - P + P := by
      ext α
      simp only [Multiset.count_add, Multiset.count_sub]
      omega
    have he' := congrArg (fun M : Multiset ℂ => (M.map (· ^ Module.finrank F E)).sum) he
    simp only [Multiset.map_add, Multiset.sum_add] at he'
    rw [h E, ← sum_filter_zero A hp, ← sum_filter_zero B hp]
    change (P.map _).sum - (N.map _).sum = _
    linear_combination -he'

/- Eventual vanishing of the Hankel determinants of the inverse zeta coefficients suffices. -/
private theorem rationality_of_hankel [Finite F] (X : Over (Spec (.of F)))
    [LocallyOfFiniteType X.hom] [CompactSpace X.left]
    (h : ∀ᶠ k in atTop, (Matrix.hankelFin k (Euler.z X)).det = 0) :
    ∃ P N, IsZetaPair X P N := by
  obtain ⟨A, B, he⟩ := Euler.signed_counts_of_hankel X h
  exact cancel_spectra A B he

/- Rescaled virtual trace formulas for the common zero sets of all finite polynomial systems over
the base field suffice for separated schemes of finite type. -/
private theorem rationality_of_affine_traces [Finite F] (Y : Over (Spec (.of F)))
    [LocallyOfFiniteType Y.hom] [CompactSpace Y.left] [IsSeparated Y.hom]
    {p : ℕ} [Fact p.Prime] (L : Tower F)
    {R : Type} [CommRing R] [IsDomain R] [CharZero R] [TopologicalSpace R] [IsTopologicalRing R]
    [T2Space R] [CompactSpace R] [FirstCountableTopology R] [Algebra ℤ_[p] R]
    (proj : R →ₗ[ℤ_[p]] ℤ_[p]) (hproj : proj 1 = 1)
    (h : ∀ n, ∀ S : Finset (MvPolynomial (Fin n) F),
      Scaled p (fun m => (Nat.card (Solutions S (L.E m)) : R))) : ∃ P N, IsZetaPair Y P N := by
  obtain ⟨c, hc, htr⟩ := L.scaled_counts Y h
  exact rationality_of_hankel Y (Fredholm.scaled proj hproj (Euler.z_bound Y) (Points.sequence Y)
    (Euler.ld_integral Y R) hc htr)

/- Virtual traces for torus character sums, with a common family of primitive characters over
the extensions of the base field, suffice. -/
private theorem rationality_of_tori [Finite F] (Y : Over (Spec (.of F)))
    [LocallyOfFiniteType Y.hom] [CompactSpace Y.left] [IsSeparated Y.hom]
    {p : ℕ} [Fact p.Prime] (L : Tower F) [∀ m, Fintype (L.E m)ˣ]
    {R : Type} [CommRing R] [IsDomain R] [CharZero R] [TopologicalSpace R] [IsTopologicalRing R]
    [T2Space R] [CompactSpace R] [FirstCountableTopology R] [Algebra ℤ_[p] R]
    (proj : R →ₗ[ℤ_[p]] ℤ_[p]) (hproj : proj 1 = 1)
    (ψ : ∀ m, AddChar (L.E m) R) (hψ : ∀ m, (ψ m).IsPrimitive)
    (h : ∀ (J : Type u) [Fintype J] [DecidableEq J] (f : MvPolynomial J F),
      Fredholm.Virtual p (fun m => ∑ x : J → (L.E m)ˣ,
        ψ m (MvPolynomial.aeval (fun j => (x j : L.E m)) f))) : ∃ P N, IsZetaPair Y P N :=
  rationality_of_affine_traces Y L proj hproj fun _ S => Character.scaled_of_tori S L ψ hψ h

/- A one-variable splitting function with linear divisibility of its coefficients suffices. -/
private theorem rationality_of_splitting [Finite F] (Y : Over (Spec (.of F)))
    [LocallyOfFiniteType Y.hom] [CompactSpace Y.left] [IsSeparated Y.hom]
    {p : ℕ} [hp : Fact p.Prime] (L : Tower F)
    {R : Type} [CommRing R] [IsDomain R] [CharZero R] [TopologicalSpace R] [IsTopologicalRing R]
    [T2Space R] [CompactSpace R] [FirstCountableTopology R] [Algebra ℤ_[p] R]
    (proj : R →ₗ[ℤ_[p]] ℤ_[p]) (hproj : proj 1 = 1)
    {B : Type*} [CommRing B] [IsDomain B] [TopologicalSpace B] [IsTopologicalRing B] [T2Space B]
    (φ : R →+* B) (hφ : Function.Injective φ) (hcont : Continuous φ)
    (χ : ∀ m, (L.E m)ˣ →* B) (hχ : ∀ m, Function.Injective (χ m))
    (ψ : ∀ m, AddChar (L.E m) R) (hψ : ∀ m, (ψ m).IsPrimitive)
    {T : ℕ} (hT : 0 < T) (b : F → ℕ → R) (hb : ∀ a k, (p : R) ^ (k / T) ∣ b a k)
    (hs : Splitting.Splits L φ χ ψ b) : ∃ P N, IsZetaPair Y P N := by
  let : ∀ m, Finite (L.E m) := fun _ => Module.finite_of_finite F
  let : ∀ m, Fintype (L.E m)ˣ := fun m => Fintype.ofFinite (L.E m)ˣ
  exact rationality_of_tori Y L proj hproj ψ hψ fun _ _ _ f =>
    Splitting.virtual_of_splits L φ χ ψ hφ hcont hχ hp.out hT b hb hs f

/-- **Dwork's rationality theorem.** Let $F$ be a finite field and let $X$ be a scheme over
$\operatorname{Spec} F$ whose structure morphism is locally of finite type and separated, with
quasi-compact underlying space. Then $X$ has a zeta pair: there are finite multisets $P$ and $N$
of nonzero complex numbers, with no element in common, such that for every finite field extension
$E$ of $F$ of degree $m$ the number of morphisms $\operatorname{Spec} E \to X$ over
$\operatorname{Spec} F$ is $\sum_{\alpha \in P} \alpha^m - \sum_{\beta \in N} \beta^m$, sums
counted with multiplicity.

Source: B. Dwork, *On the rationality of the zeta function of an algebraic variety*, Amer. J.
Math. 82 (1960), 631–648; formalized here. -/
theorem exists_isZetaPair [Finite F] (X : Over (Spec (.of F)))
    [LocallyOfFiniteType X.hom] [CompactSpace X.left] [IsSeparated X.hom] :
    ∃ P N, IsZetaPair X P N := by
  let := Fintype.ofFinite F
  obtain ⟨p, hp⟩ := CharP.exists F
  obtain ⟨_, hprime, _⟩ := FiniteField.card F p
  have : Fact p.Prime := ⟨hprime⟩
  obtain ⟨L⟩ := Tower.exists_tower F
  let := (Splitting.inclusion p).toAlgebra
  obtain ⟨S, hc, P, φ, χ, ψ, T, b, hP, hφ, hcont, hχ, hψ, hT, hb, hs⟩ :=
    Splitting.dwork_input (p := p) L
  exact rationality_of_splitting X L P hP φ hφ hcont χ hχ ψ hψ hT b hb hs

end MathlibExt.AlgebraicGeometry.ZetaFunction
