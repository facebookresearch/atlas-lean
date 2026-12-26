/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Algebra.Module.Projective
import Mathlib.FieldTheory.Finiteness
import Mathlib.RingTheory.Finiteness.Cardinality

/-!
# Solutions and minimum-rank solutions of a two-sided matrix equation

After restricting the domain to the image of the right factor and the codomain to the image of
the left factor, the prescribed equation fixes a rectangular block. At minimum rank a solution
factors through the image of that block, with independent choices of a lift and an extension.
-/

namespace Matrix.TwoSidedCount

open Module LinearMap

variable {K U T E D : Type*} [Field K] [AddCommGroup U] [Module K U] [AddCommGroup T] [Module K T]
    [AddCommGroup E] [Module K E] [AddCommGroup D] [Module K D]

private abbrev Sol (A : U →ₗ[K] E) (B : D →ₗ[K] T) (C : D →ₗ[K] E) :=
  {X : T →ₗ[K] U // A ∘ₗ X ∘ₗ B = C}
private noncomputable abbrev rk (f : U →ₗ[K] E) := finrank K f.range
private abbrev MinSol (A : U →ₗ[K] E) (B : D →ₗ[K] T) (C : D →ₗ[K] E) :=
  {X : T →ₗ[K] U // A ∘ₗ X ∘ₗ B = C ∧ rk X = rk C}

private def sand (A : U →ₗ[K] E) (B : D →ₗ[K] T) : (T →ₗ[K] U) →ₗ[K] (D →ₗ[K] E) where
  toFun X := A ∘ₗ X ∘ₗ B
  map_add' _ _ := by ext; simp
  map_smul' _ _ := by ext; simp

private theorem sand_onto {A : U →ₗ[K] E} {B : D →ₗ[K] T} (hA : Function.Surjective A)
    (hB : Function.Injective B) : Function.Surjective (sand A B) := by
  obtain ⟨s, hs⟩ := A.exists_rightInverse_of_surjective (range_eq_top.mpr hA)
  obtain ⟨p, hp⟩ := B.exists_leftInverse_of_injective (ker_eq_bot.mpr hB)
  intro C; refine ⟨s ∘ₗ C ∘ₗ p, LinearMap.ext fun x => ?_⟩
  change A (s (C (p (B x)))) = C x
  rw [show p (B x) = x from LinearMap.congr_fun hp x]; exact LinearMap.congr_fun hs _

private theorem fiber_card {A : U →ₗ[K] E} {B : D →ₗ[K] T} (hA : Function.Surjective A)
    (hB : Function.Injective B) (C : D →ₗ[K] E) [FiniteDimensional K U] [FiniteDimensional K T]
    [FiniteDimensional K D] : Nat.card (Sol A B C) =
      Nat.card K ^ (finrank K T * finrank K U - finrank K D * finrank K E) := by
  classical
  let f := sand A B
  obtain ⟨Y, hY⟩ := sand_onto hA hB C
  change f Y = C at hY
  let e : Sol A B C ≃ f.ker := {
    toFun X := ⟨X.val - Y, by rw [mem_ker, map_sub, hY, show f X.val = C from X.prop, sub_self]⟩
    invFun Z := ⟨Z.val + Y, by change f (_ + _) = C; rw [map_add, mem_ker.mp Z.prop, zero_add, hY]⟩
    left_inv X := Subtype.ext (sub_add_cancel ..)
    right_inv Z := Subtype.ext (add_sub_cancel_right ..) }
  rw [Nat.card_congr e, Module.natCard_eq_pow_finrank (K := K) (V := f.ker)]
  have h := LinearMap.finrank_range_add_finrank_ker (K := K) (V := T →ₗ[K] U) (V₂ := D →ₗ[K] E) f
  rw [range_eq_top.mpr (sand_onto hA hB), finrank_top, Module.finrank_linearMap,
    Module.finrank_linearMap] at h
  congr 1; omega

private abbrev Lift (A : U →ₗ[K] E) (C : D →ₗ[K] E) := Sol A (LinearMap.id (R := K) (M := C.range))
  C.range.subtype
private abbrev Extend (B : D →ₗ[K] T) (C : D →ₗ[K] E) := Sol (LinearMap.id (R := K) (M := C.range))
  B C.rangeRestrict

private theorem side_inj {A : U →ₗ[K] E} {C : D →ₗ[K] E} (s : Lift A C) :
    Function.Injective s.val := by
  intro x y h; apply Subtype.ext
  exact (LinearMap.congr_fun s.prop x).symm.trans
    ((congrArg A h).trans (LinearMap.congr_fun s.prop y))

private theorem side_surj {B : D →ₗ[K] T} {C : D →ₗ[K] E} (t : Extend B C) :
    Function.Surjective t.val := by
  intro y; obtain ⟨x, rfl⟩ := C.surjective_rangeRestrict y
  exact ⟨B x, LinearMap.congr_fun t.prop x⟩

private theorem bound {A : U →ₗ[K] E} {B : D →ₗ[K] T} {C : D →ₗ[K] E} {X : T →ₗ[K] U}
    (h : A ∘ₗ X ∘ₗ B = C) [FiniteDimensional K T] : rk C ≤ rk X := by
  let p := A ∘ₗ X.range.subtype
  have le : C.range ≤ p.range := by
    rintro _ ⟨y, rfl⟩; exact ⟨X.rangeRestrict (B y), LinearMap.congr_fun h y⟩
  exact (Submodule.finrank_mono le).trans p.finrank_range_le

private def combine (A : U →ₗ[K] E) (B : D →ₗ[K] T) (C : D →ₗ[K] E)
    (z : Lift A C × Extend B C) : MinSol A B C := by
  obtain ⟨s, t⟩ := z; refine ⟨s.val ∘ₗ t.val, LinearMap.ext fun x => ?_, ?_⟩
  · change A (s.val (t.val (B x))) = C x
    rw [show t.val (B x) = C.rangeRestrict x from LinearMap.congr_fun t.prop x]
    exact LinearMap.congr_fun s.prop _
  · change finrank K (s.val ∘ₗ t.val).range = _
    rw [range_comp_of_range_eq_top _ (range_eq_top.mpr (side_surj t)),
      finrank_range_of_inj (side_inj s)]

private theorem combine_inj (A : U →ₗ[K] E) (B : D →ₗ[K] T) (C : D →ₗ[K] E) :
    Function.Injective (combine A B C) := by
  rintro ⟨s, t⟩ ⟨s', t'⟩ h
  have he (x : T) : s.val (t.val x) = s'.val (t'.val x) :=
    LinearMap.congr_fun (congrArg Subtype.val h) x
  have ht : t = t' := by
    apply Subtype.ext; apply LinearMap.ext; intro x; apply Subtype.ext
    exact (LinearMap.congr_fun s.prop (t.val x)).symm.trans
      ((congrArg A (he x)).trans (LinearMap.congr_fun s'.prop (t'.val x)))
  subst t'; congr 1; apply Subtype.ext; apply LinearMap.ext; intro y
  obtain ⟨x, rfl⟩ := side_surj t y; exact he x

private theorem combine_onto (A : U →ₗ[K] E) (B : D →ₗ[K] T) (C : D →ₗ[K] E)
    [FiniteDimensional K U] [FiniteDimensional K E] : Function.Surjective (combine A B C) := by
  rintro ⟨X, h, hr⟩
  let p := A ∘ₗ X.range.subtype
  have le : C.range ≤ p.range := by
    rintro _ ⟨y, rfl⟩; exact ⟨X.rangeRestrict (B y), LinearMap.congr_fun h y⟩
  have eq : C.range = p.range :=
    Submodule.eq_of_le_of_finrank_le le (p.finrank_range_le.trans hr.le)
  let f := p.codRestrict C.range fun y => eq ▸ (show p y ∈ p.range from ⟨y, rfl⟩)
  have onto : Function.Surjective f := by
    intro c; obtain ⟨y, hy⟩ := le c.prop; exact ⟨y, Subtype.ext hy⟩
  let e := LinearEquiv.ofBijective f
    ⟨(injective_iff_surjective_of_finrank_eq_finrank hr).mpr onto, onto⟩
  let s : Lift A C := ⟨X.range.subtype ∘ₗ e.symm.toLinearMap, LinearMap.ext fun x => by
    change p (e.symm x) = x.val; exact congrArg Subtype.val (e.apply_symm_apply x)⟩
  let t : Extend B C := ⟨e.toLinearMap ∘ₗ X.rangeRestrict, LinearMap.ext fun x =>
    Subtype.ext (LinearMap.congr_fun h x)⟩
  refine ⟨(s, t), Subtype.ext (LinearMap.ext fun x => ?_)⟩
  exact congrArg Subtype.val (e.symm_apply_apply (X.rangeRestrict x))

private theorem min_count {A : U →ₗ[K] E} {B : D →ₗ[K] T} (hA : Function.Surjective A)
    (hB : Function.Injective B) (C : D →ₗ[K] E) [FiniteDimensional K U] [FiniteDimensional K T]
    [FiniteDimensional K D] [FiniteDimensional K E] :
    Nat.card (MinSol A B C) = Nat.card K ^ (rk C * ((finrank K U - finrank K E) +
      (finrank K T - finrank K D))) := by
  let e := Equiv.ofBijective (combine A B C) ⟨combine_inj A B C, combine_onto A B C⟩
  rw [← Nat.card_congr e, Nat.card_prod, fiber_card hA Function.injective_id _,
    fiber_card Function.surjective_id hB _, ← pow_add]
  change Nat.card K ^ ((rk C * finrank K U - rk C * finrank K E) +
    (finrank K T * rk C - finrank K D * rk C)) = _
  rw [← Nat.mul_sub, ← Nat.sub_mul, Nat.mul_comm (finrank K T - finrank K D), ← Nat.mul_add]

private def Compatible (A : U →ₗ[K] E) (B : D →ₗ[K] T) (C : D →ₗ[K] E) : Prop :=
  C.range ≤ A.range ∧ B.ker ≤ C.ker

private theorem necessary {A : U →ₗ[K] E} {B : D →ₗ[K] T} {C : D →ₗ[K] E}
    {X : T →ₗ[K] U} (h : A ∘ₗ X ∘ₗ B = C) : Compatible A B C := by
  subst C; exact ⟨range_comp_le_range .., fun x hx => by
    change A (X (B x)) = 0; rw [mem_ker.mp hx, map_zero, map_zero]⟩

private noncomputable def reduced (A : U →ₗ[K] E) (B : D →ₗ[K] T) (C : D →ₗ[K] E)
    (h : Compatible A B C) : B.range →ₗ[K] A.range :=
  B.rangeRestrict.liftOfSurjective B.surjective_rangeRestrict
    ⟨C.codRestrict A.range (fun x => h.1 ⟨x, rfl⟩), by
      intro x hx; exact Subtype.ext (h.2 (show x ∈ B.ker from congrArg Subtype.val hx))⟩

private theorem reduced_apply (A : U →ₗ[K] E) (B : D →ₗ[K] T) (C : D →ₗ[K] E)
    (h : Compatible A B C) (x : D) : ((reduced A B C h (B.rangeRestrict x)) : E) = C x := by
  unfold reduced
  apply congrArg (fun v : A.range => v.val)
    (LinearMap.equivOfSurjective_apply (f := B.rangeRestrict) (g := C.codRestrict A.range _)
      B.surjective_rangeRestrict (m := x) _)

private theorem reduced_iff (A : U →ₗ[K] E) (B : D →ₗ[K] T) (C : D →ₗ[K] E)
    (h : Compatible A B C) (X : T →ₗ[K] U) :
    A ∘ₗ X ∘ₗ B = C ↔ A.rangeRestrict ∘ₗ X ∘ₗ B.range.subtype = reduced A B C h := by
  constructor
  · intro he; apply LinearMap.ext; intro y; obtain ⟨x, rfl⟩ := B.surjective_rangeRestrict y
    apply Subtype.ext; exact (LinearMap.congr_fun he x).trans (reduced_apply A B C h x).symm
  · intro he; apply LinearMap.ext; intro x
    exact (congrArg Subtype.val (LinearMap.congr_fun he (B.rangeRestrict x))).trans
      (reduced_apply A B C h x)

private theorem reduced_rank (A : U →ₗ[K] E) (B : D →ₗ[K] T) (C : D →ₗ[K] E)
    (h : Compatible A B C) : rk (reduced A B C h) = rk C := by
  let f := reduced A B C h
  have he : A.range.subtype ∘ₗ f ∘ₗ B.rangeRestrict = C := LinearMap.ext (reduced_apply A B C h)
  have e : (f.range.map A.range.subtype) = C.range := by
    rw [← he, range_comp,
      range_comp_of_range_eq_top f (range_eq_top.mpr B.surjective_rangeRestrict)]
  exact (A.range.finrank_map_subtype_eq f.range).symm.trans
    (congrArg (fun W : Submodule K E => finrank K W) e)

private theorem possible (A : U →ₗ[K] E) (B : D →ₗ[K] T) (C : D →ₗ[K] E) :
    (∃ X : T →ₗ[K] U, A ∘ₗ X ∘ₗ B = C) ↔ Compatible A B C := by
  constructor
  · rintro ⟨X, h⟩; exact necessary h
  · intro h
    obtain ⟨X, hX⟩ :=
      sand_onto A.surjective_rangeRestrict B.range.subtype_injective (reduced A B C h)
    exact ⟨X,(reduced_iff A B C h X).mpr hX⟩

private theorem total_count [FiniteDimensional K U] [FiniteDimensional K T]
    (A : U →ₗ[K] E) (B : D →ₗ[K] T) (C : D →ₗ[K] E) (h : Compatible A B C) :
    Nat.card (Sol A B C) = Nat.card K ^ (finrank K T * finrank K U - rk B * rk A) := by
  rw [Nat.card_congr (Equiv.subtypeEquivRight (reduced_iff A B C h))]
  exact fiber_card A.surjective_rangeRestrict B.range.subtype_injective _

private theorem min_total [FiniteDimensional K U] [FiniteDimensional K T]
    (A : U →ₗ[K] E) (B : D →ₗ[K] T) (C : D →ₗ[K] E) (h : Compatible A B C) :
    Nat.card (MinSol A B C) =
      Nat.card K ^ (rk C * ((finrank K U - rk A) + (finrank K T - rk B))) := by
  let f := reduced A B C h
  have hr : rk f = rk C := reduced_rank A B C h
  let e : MinSol A B C ≃ MinSol A.rangeRestrict B.range.subtype f :=
    Equiv.subtypeEquivRight (fun X => and_congr (reduced_iff A B C h X) (by rw [hr]))
  rw [Nat.card_congr e, min_count A.surjective_rangeRestrict B.range.subtype_injective, hr]

private theorem min_exists
    (A : U →ₗ[K] E) (B : D →ₗ[K] T) (C : D →ₗ[K] E) (h : Compatible A B C) :
    ∃ X : T →ₗ[K] U, A ∘ₗ X ∘ₗ B = C ∧ rk X = rk C := by
  let f := reduced A B C h
  obtain ⟨s, hs⟩ := sand_onto (B := LinearMap.id (R := K) (M := f.range))
    A.surjective_rangeRestrict Function.injective_id f.range.subtype
  obtain ⟨t, ht⟩ := sand_onto (A := LinearMap.id (R := K) (M := f.range))
    Function.surjective_id B.range.subtype_injective f.rangeRestrict
  let X := combine A.rangeRestrict B.range.subtype f (⟨s, hs⟩, ⟨t, ht⟩)
  exact ⟨X.val, (reduced_iff A B C h X.val).mpr X.prop.1, X.prop.2.trans (reduced_rank A B C h)⟩

variable {m n k l : ℕ}
private abbrev Mat (K : Type*) (m n : ℕ) := Matrix (Fin m) (Fin n) K

private theorem mat_iff (A : Mat K m n) (B : Mat K k l) (C : Mat K m l) (X : Mat K n k) :
    A * X * B = C ↔ A.toLin' ∘ₗ X.toLin' ∘ₗ B.toLin' = C.toLin' := by
  rw [← Matrix.toLin'.injective.eq_iff, Matrix.toLin'_mul, Matrix.toLin'_mul]; rfl

private theorem mat_rk (A : Mat K m n) : rk A.toLin' = A.rank :=
  Matrix.finrank_range_mulVecLin A

end Matrix.TwoSidedCount

namespace Matrix

open TwoSidedCount

/-- **Solvability and minimum rank of a two-sided matrix equation.** Over a field, $AXB=C$ has a
solution precisely when $\operatorname{im}C\subseteq\operatorname{im}A$ and
$\ker B\subseteq\ker C$. When these conditions hold, the minimum rank of a solution is the rank
of $C$, and a solution of that rank exists.

Source: I. V. Jovović and B. J. Malešević, *A note on solutions of the matrix equation $AXB=C$*,
Scientific Publications of the State University of Novi Pazar, Series A: Applied Mathematics,
Informatics and Mechanics 6 (2014), no. 1, 45–55,
[DOI](https://doi.org/10.5937/spsunp1401045j), read in
[arXiv:1307.5058v2](https://arxiv.org/pdf/1307.5058v2#page=6), Lemma 3.1, p. 6, and Theorem 3.2,
(13)–(14), p. 7. They give the consistency test and fixed-corner description over $\mathbb C$;
the proof of Lemma 3.1 attributes a generalized-inverse consistency criterion to Penrose [7]. The
all-field formulation and minimum-rank statement are derived here. -/
public theorem mul_mul_eq_solvable_minRank (K : Type*) [Field K] {m n k l : ℕ}
    (A : Matrix (Fin m) (Fin n) K) (B : Matrix (Fin k) (Fin l) K) (C : Matrix (Fin m) (Fin l) K) :
    ((∃ X, A * X * B = C) ↔ C.toLin'.range ≤ A.toLin'.range ∧ B.toLin'.ker ≤ C.toLin'.ker) ∧
    ((∃ X, A * X * B = C) → IsLeast {r : ℕ | ∃ X, A * X * B = C ∧ X.rank = r} C.rank) := by
  have h (X : Mat K n k) := mat_iff A B C X
  have he : (∃ X, A * X * B = C) ↔ Compatible A.toLin' B.toLin' C.toLin' := by
    rw [← possible]; constructor
    · rintro ⟨X, hX⟩; exact ⟨_,(h X).mp hX⟩
    · rintro ⟨f, hf⟩; obtain ⟨X, rfl⟩ := Matrix.toLin'.surjective f; exact ⟨X,(h X).mpr hf⟩
  refine ⟨he, fun hs => ⟨?_, ?_⟩⟩
  · obtain ⟨f, hf, hr⟩ := min_exists _ _ _ (he.mp hs)
    obtain ⟨X, rfl⟩ := Matrix.toLin'.surjective f
    exact ⟨X, (h X).mpr hf, by simpa only [mat_rk] using hr⟩
  · rintro r ⟨X, hX, rfl⟩
    simpa only [mat_rk] using bound ((h X).mp hX)

/-- **Number of solutions of a two-sided matrix equation.** Let $X$ have size $n\times k$ over a
field of order $q$ and let $A,B,C$ have compatible sizes. Put $a=\operatorname{rank}A$ and
$b=\operatorname{rank}B$. If $\operatorname{im}C\subseteq\operatorname{im}A$ and
$\ker B\subseteq\ker C$, exactly $q^{nk-ab}$ matrices $X$ satisfy $AXB=C$; otherwise there are none.

Source: I. V. Jovović and B. J. Malešević, *A note on solutions of the matrix equation $AXB=C$*,
Scientific Publications of the State University of Novi Pazar, Series A: Applied Mathematics,
Informatics and Mechanics 6 (2014), no. 1, 45–55,
[DOI](https://doi.org/10.5937/spsunp1401045j), read in
[arXiv:1307.5058v2](https://arxiv.org/pdf/1307.5058v2#page=7), Theorem 3.2, (13)–(14), p. 7,
and the free-parameter count on p. 8. The authors fix an $a\times b$ corner over $\mathbb C$.
The finite-field enumeration is derived here. -/
public theorem natCard_mul_mul_eq (K : Type*) [Field K] [Fintype K] {m n k l : ℕ}
    (A : Matrix (Fin m) (Fin n) K) (B : Matrix (Fin k) (Fin l) K) (C : Matrix (Fin m) (Fin l) K) :
    letI := Classical.propDecidable
    Nat.card {X : Matrix (Fin n) (Fin k) K // A * X * B = C} =
      if C.toLin'.range ≤ A.toLin'.range ∧ B.toLin'.ker ≤ C.toLin'.ker then
        Fintype.card K ^ (n * k - A.rank * B.rank) else 0 := by
  classical
  split_ifs with hc
  · let e := Matrix.toLin'.toEquiv.subtypeEquiv (p := fun X => A * X * B = C)
      (q := fun f => A.toLin' ∘ₗ f ∘ₗ B.toLin' = C.toLin') (mat_iff A B C)
    rw [Nat.card_congr e]; change Nat.card (Sol A.toLin' B.toLin' C.toLin') = _
    refine (total_count A.toLin' B.toLin' C.toLin' hc).trans ?_
    rw [Module.finrank_fin_fun, Module.finrank_fin_fun, mat_rk, mat_rk, Nat.mul_comm k n,
      Nat.mul_comm B.rank A.rank, Nat.card_eq_fintype_card]
  · have : IsEmpty {X : Mat K n k // A * X * B = C} := ⟨fun X =>
      hc ((mul_mul_eq_solvable_minRank K A B C).1.mp ⟨X.val, X.prop⟩)⟩
    exact Nat.card_of_isEmpty

/-- **Number of minimum-rank solutions of a two-sided matrix equation.** Suppose $AXB=C$ is
solvable, $X$ has size $n\times k$ over a finite field of order $q$, and $A,B,C$ have ranks
$a,b,c$. The number of solutions of rank $c$ is $q^{c((n-a)+(k-b))}$.

Source: I. V. Jovović and B. J. Malešević, *A note on solutions of the matrix equation $AXB=C$*,
Scientific Publications of the State University of Novi Pazar, Series A: Applied Mathematics,
Informatics and Mechanics 6 (2014), no. 1, 45–55,
[DOI](https://doi.org/10.5937/spsunp1401045j), read in
[arXiv:1307.5058v2](https://arxiv.org/pdf/1307.5058v2#page=7), Theorem 3.2, (13)–(14), p. 7,
for the complex fixed-corner description. The minimum-rank refinement and finite-field count are
derived here. -/
public theorem natCard_mul_mul_eq_minRank (K : Type*) [Field K] [Fintype K] {m n k l : ℕ}
    (A : Matrix (Fin m) (Fin n) K) (B : Matrix (Fin k) (Fin l) K) (C : Matrix (Fin m) (Fin l) K)
    (hs : ∃ X, A * X * B = C) :
    Nat.card {X : Matrix (Fin n) (Fin k) K // A * X * B = C ∧ X.rank = C.rank} =
      Fintype.card K ^ (C.rank * ((n - A.rank) + (k - B.rank))) := by
  classical
  have hc := (mul_mul_eq_solvable_minRank K A B C).1.mp hs
  let e := Matrix.toLin'.toEquiv.subtypeEquiv
    (p := fun X : Mat K n k => A * X * B = C ∧ X.rank = C.rank)
    (q := fun f => A.toLin' ∘ₗ f ∘ₗ B.toLin' = C.toLin' ∧ rk f = rk C.toLin')
    (fun X => and_congr (mat_iff A B C X) (by
      change X.rank = C.rank ↔ rk X.toLin' = rk C.toLin'
      simp only [mat_rk]))
  rw [Nat.card_congr e, min_total _ _ _ hc, Module.finrank_fin_fun, Module.finrank_fin_fun,
    mat_rk, mat_rk, mat_rk, Nat.card_eq_fintype_card]

end Matrix
