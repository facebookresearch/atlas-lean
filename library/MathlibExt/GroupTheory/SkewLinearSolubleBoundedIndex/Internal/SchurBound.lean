/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Field.Defs
public import Mathlib.Data.Matrix.Mul
public import Mathlib.GroupTheory.Solvable
public import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Algebra.Central.Matrix
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.RepresentationTheory.Maschke
import Mathlib.RingTheory.SimpleModule.IsAlgClosed
import Mathlib.RingTheory.SimpleRing.Congr
import Mathlib.RingTheory.SimpleRing.Field
import Mathlib.RingTheory.SimpleRing.Matrix
import MathlibExt.Algebra.Central.SkolemNoether
import MathlibExt.Algebra.CentralSimpleAlgebraDimensionSquare
import MathlibExt.GroupTheory.JordanLinearGroups
import MathlibExt.RepresentationTheory.IrreducibleDimension
import MathlibExt.GroupTheory.SkewLinearSolubleBoundedIndex.Internal.CrossedProduct
import MathlibExt.GroupTheory.SkewLinearSolubleBoundedIndex.Internal.IndexBound
import MathlibExt.GroupTheory.SkewLinearSolubleBoundedIndex.Internal.LinearPGroups
import MathlibExt.GroupTheory.SkewLinearSolubleBoundedIndex.Internal.SplitElements

/-!
# Semisimple quotients of finite matrix groups

There is a function `g` on the natural numbers with the following property
(`exists_bound_semisimple_section`). Let a finite group `X` of invertible `n × n` matrices over a
division ring of characteristic zero map onto a group `W`, and suppose that the kernels of all
surjections from `W` onto simple groups that are not soluble meet trivially. Then the order of `W`
is at most `g n`.

* Let `S` be simple and not soluble, and let the perfect finite group `X` map onto `S` with central
  kernel. If `M_k(D)`, `k ≠ 0`, is a quotient of the rational group algebra of `X`, with `D` a
  finite-dimensional division algebra over the rational numbers, then the dimension of `D` over its
  centre `K` is bounded in terms of `k` (`exists_schur_bound`). The image `Y` of `X` in `M_k(D)`
  spans it over `K`, so the index `m` of `D` divides the order of `Y`. If `Y` is trivial, `m = 1`.
  Otherwise `Y` maps onto `S` with central kernel consisting of scalars. For a prime `p` with
  `p ^ j ∣ m`, `bound_split_divisor` bounds the orders `p ^ b` of elements of `K` with `b ≤ j` in
  terms of `k`, and `index_bound` bounds `p ^ j`.
* If this `X` consists of invertible `n × n` matrices over a division ring of characteristic zero,
  one of these quotients has `k ≤ n` and a nontrivial image of `X`. So `X` has a nontrivial complex
  representation of degree bounded in terms of `n`, and Jordan's theorem bounds the order of `S`
  (`exists_bound_quasisimple`).
* For a finite group `X` of such matrices that maps onto `S` in any way, a subgroup `U` that is
  minimal among those that map onto `S` is perfect with a soluble kernel, and the kernel is central
  when `S` is large (`minimal_lift_properties`, `central_solvable_normal`). So the order of `S` is
  bounded in terms of `n` (`exists_bound_simple_section`).
* If all simple quotients of `W` that are not soluble have order at most `b`, then `W` has exponent
  dividing `b!`, and `exists_bound_quotient_exponent` bounds its order.
-/

namespace MathlibExt.GroupTheory.SkewLinearSolubleBoundedIndex.Internal

private def SpansAlgebra {K A Y : Type} [Field K] [Ring A] [Algebra K A] [Group Y]
    (ρ : Y →* Aˣ) : Prop :=
  ∀ W : Submodule K A, (∀ y : Y, (ρ y).val ∈ W) → ∀ x, x ∈ W

private theorem scalar_center {K A Y S : Type} [Field K] [Ring A] [Nontrivial A]
    [Algebra K A] [Algebra.IsCentral K A] [Group Y] [Group S]
    (ρ : Y →* Aˣ) (hρ : Function.Injective ρ) (hspan : SpansAlgebra (K := K) ρ)
    (π : Y →* S) (hc : π.ker ≤ Subgroup.center Y) :
    ∃ f : π.ker →* Kˣ, Function.Injective f := by
  have hsc (z : π.ker) : ∃ a : K, (ρ z.val).val = algebraMap K A a := by
    apply (Algebra.IsCentral.mem_center_iff K).mp
    apply Subalgebra.mem_center_iff.mpr
    let W : Submodule K A :=
      { carrier := {x | x * (ρ z.val).val = (ρ z.val).val * x}
        add_mem' := fun {x y} hx hy => by
          change x * _ = _ * x at hx
          change y * _ = _ * y at hy
          change (x + y) * _ = _ * (x + y)
          rw [add_mul, mul_add, hx, hy]
        zero_mem' := by simp
        smul_mem' := fun r x hx => by
          change x * _ = _ * x at hx
          change (r • x) * _ = _ * (r • x)
          rw [smul_mul_assoc, mul_smul_comm, hx] }
    refine hspan W (fun y => ?_)
    have h := congrArg (fun a => (ρ a).val) (Subgroup.mem_center_iff.mp (hc z.2) y)
    simp only [map_mul, Units.val_mul] at h
    exact h
  choose f hf using hsc
  let g : π.ker →* K :=
    { toFun := f
      map_one' := (algebraMap K A).injective (by rw [← hf, map_one]; simp)
      map_mul' := fun x y => (algebraMap K A).injective (by rw [map_mul, ← hf, ← hf, ← hf]; simp) }
  refine ⟨g.toHomUnits, fun x y h => Subtype.ext (hρ (Units.ext ?_))⟩
  rw [hf, hf, show f x = f y from congrArg Units.val h]

private theorem commutator_le_of_full_image {X S : Type} [Group X] [Group S]
    (π : X →* S) (hc : π.ker ≤ Subgroup.center X) (B : Subgroup X) [B.Normal]
    (htop : B.map π = ⊤) : commutator X ≤ B := by
  have he : B ⊔ π.ker = ⊤ := by rw [← Subgroup.comap_map_eq, htop, Subgroup.comap_top]
  rw [commutator_def, ← he, Subgroup.commutator_sup_left, Subgroup.commutator_sup_right]
  have hz : ∀ L : Subgroup X, ⁅π.ker, L⁆ = ⊥ := fun L =>
      Subgroup.commutator_eq_bot_iff_le_centralizer.mpr
        (fun a h => Subgroup.mem_centralizer_iff.mpr fun g _ =>
        Subgroup.mem_center_iff.mp (hc h) g)
  rw [hz, Subgroup.commutator_comm (B ⊔ π.ker) π.ker, hz, sup_bot_eq, sup_bot_eq]
  exact Subgroup.commutator_le_left _ _

private theorem simple_image {X S Y : Type} [Group X] [Group S] [IsSimpleGroup S]
    [Group Y] [Nontrivial Y] [Group.IsPerfect X] (π : X →* S) (hπ : Function.Surjective π)
    (hc : π.ker ≤ Subgroup.center X) (q : X →* Y) (hq : Function.Surjective q) :
    ∃ f : Y →* S, Function.Surjective f ∧ f.ker ≤ Subgroup.center Y := by
  have hn : (q.ker.map π).Normal := Subgroup.Normal.map inferInstance _ hπ
  have hle : q.ker ≤ π.ker := by
    apply q.ker.map_eq_bot_iff.mp
    apply (IsSimpleGroup.eq_bot_or_eq_top_of_normal (q.ker.map π)).resolve_right
    intro htop
    have hb := commutator_le_of_full_image π hc q.ker htop
    obtain ⟨y, hy⟩ := exists_ne (1 : Y)
    obtain ⟨x, rfl⟩ := hq y
    exact hy (MonoidHom.mem_ker.mp (hb Group.IsPerfect.mem_commutator))
  let f := q.liftOfSurjective hq (⟨π, hle⟩ : {g : X →* S // q.ker ≤ g.ker})
  have hf (x : X) : f (q x) = π x := MonoidHom.liftOfRightInverse_comp_apply _ _ _ _ _
  refine ⟨f, ?_, ?_⟩
  · intro y
    obtain ⟨x, rfl⟩ := hπ y
    exact ⟨_, hf x⟩
  · intro y hy
    obtain ⟨x, rfl⟩ := hq y
    have hx := hc (show x ∈ π.ker from MonoidHom.mem_ker.mpr ((hf x).symm.trans
      (MonoidHom.mem_ker.mp hy)))
    refine Subgroup.mem_center_iff.mpr fun a => ?_
    obtain ⟨t, rfl⟩ := hq a
    rw [← map_mul, ← map_mul, Subgroup.mem_center_iff.mp hx t]

private theorem irreducible_of_onto {L Y V : Type} [Field L] [Group Y] [AddCommGroup V]
    [Module L V] [Nontrivial V] (v : Representation L Y V)
    (hv : Function.Surjective v.asAlgebraHom) : v.IsIrreducible := by
  rw [v.irreducible_iff_isSimpleModule_asModule, isSimpleModule_iff_toSpanSingleton_surjective]
  refine ⟨v.asModuleEquiv.toEquiv.nontrivial, fun x hx y => ?_⟩
  have hx' : v.asModuleEquiv x ≠ 0 := fun h => hx (v.asModuleEquiv.injective
    (h.trans (map_zero _).symm))
  obtain ⟨f, hf⟩ := IsSimpleModule.toSpanSingleton_surjective (Module.End L V) hx'
    (v.asModuleEquiv y)
  obtain ⟨a, rfl⟩ := hv f
  refine ⟨a, v.asModuleEquiv.injective ?_⟩
  exact hf

open TensorProduct in
private theorem matrix_degree_dvd {K L A Y : Type} [Field K] [Field L] [CharZero L]
    [Algebra K L] [IsAlgClosed L] [Ring A] [Algebra K A] [Group Y] [Finite Y]
    (ρ : Y →* Aˣ) (hρ : SpansAlgebra (K := K) ρ) {r : ℕ} [NeZero r]
    (e : L ⊗[K] A ≃ₐ[L] Matrix (Fin r) (Fin r) L) : r ∣ Nat.card Y := by
  let V := Fin r → L
  let E : L ⊗[K] A ≃ₐ[L] Module.End L V := e.trans Matrix.toLinAlgEquiv'
  let j : A →ₐ[K] L ⊗[K] A := Algebra.TensorProduct.includeRight
  let f : Y →* A := (Units.coeHom A).comp ρ
  let v : Representation L Y V := E.toAlgHom.toMonoidHom.comp (j.toMonoidHom.comp f)
  have hv : Function.Surjective v.asAlgebraHom := by
    let W := LinearMap.range v.asAlgebraHom.toLinearMap
    let U := (W.comap E.toLinearEquiv.toLinearMap).restrictScalars K
    have hu (a : A) : j a ∈ U := by
      refine hρ (U.comap j.toLinearMap) (fun y => ?_) a
      change E (j (ρ y).val) ∈ W
      exact ⟨MonoidAlgebra.of L Y y, show v.asAlgebraHom _ = v y from
        MonoidAlgebra.lift_of _ _⟩
    intro b
    obtain ⟨z, rfl⟩ := E.surjective b
    change E z ∈ W
    induction z using TensorProduct.inductionOn with
    | tmul l a =>
      have he : l ⊗ₜ[K] a = l • j a := by
        rw [show j a = 1 ⊗ₜ[K] a from rfl, TensorProduct.smul_tmul', smul_eq_mul, mul_one]
      rw [he, map_smul]
      exact W.smul_mem l (hu a)
    | add a b ha hb => rw [map_add]; exact W.add_mem ha hb
  have := Fintype.ofFinite Y
  have : v.IsIrreducible := irreducible_of_onto v hv
  simpa [V, Nat.card_eq_fintype_card] using CharacterTheory.irred_dim_dvd_card v

open TensorProduct in
private theorem index_dvd_card {K D Y : Type} [Field K] [CharZero K] [DivisionRing D]
    [Algebra K D] [Module.Finite K D] [Algebra.IsCentral K D] [Group Y] [Finite Y]
    {k m : ℕ} [NeZero k] (ρ : Y →* (Matrix (Fin k) (Fin k) D)ˣ)
    (hρ : SpansAlgebra (K := K) ρ) (hm : Module.finrank K D = m ^ 2) : m ∣ Nat.card Y := by
  let A := Matrix (Fin k) (Fin k) D
  let L := AlgebraicClosure K
  have : IsSimpleRing (A ⊗[K] L) :=
    MathlibExt.Algebra.Central.SkolemNoether.isSimpleRing_tensorProduct
  have : IsSimpleRing (L ⊗[K] A) := IsSimpleRing.of_ringEquiv
    (Algebra.TensorProduct.comm K A L).toRingEquiv inferInstance
  obtain ⟨r, hr, ⟨e⟩⟩ := IsSimpleRing.exists_algEquiv_matrix_of_isAlgClosed L (L ⊗[K] A)
  have he : r = k * m := by
    apply Nat.pow_left_injective (by decide : 2 ≠ 0)
    have h : Module.finrank K A = Module.finrank L (Matrix (Fin r) (Fin r) L) :=
      Module.finrank_baseChange.symm.trans e.toLinearEquiv.finrank_eq
    simp only [A, Module.finrank_matrix, Fintype.card_fin, hm, Module.finrank_self, mul_one] at h
    simpa [mul_pow, pow_two, mul_assoc, mul_left_comm, mul_comm] using h.symm
  have h := matrix_degree_dvd ρ hρ e
  rw [he] at h
  exact (dvd_mul_left _ _).trans h

private theorem spans_image {K A X : Type} [Field K] [CharZero K] [Ring A] [Algebra K A]
    [Algebra ℚ A] [Group X] (F : MonoidAlgebra ℚ X →ₐ[ℚ] A) (hF : Function.Surjective F) :
    SpansAlgebra (K := K)
      (F.toMonoidHom.comp (MonoidAlgebra.of ℚ X)).toHomUnits.range.subtype := by
  let ρ := (F.toMonoidHom.comp (MonoidAlgebra.of ℚ X)).toHomUnits
  intro W hW a
  obtain ⟨t, rfl⟩ := hF a
  induction t using MonoidAlgebra.induction_on with
  | of x => exact hW (ρ.rangeRestrict x)
  | add p q hp hq => rw [map_add]; exact W.add_mem hp hq
  | smul c x hx =>
    rw [map_smul]
    have he : c • F x = (c : K) • F x := by
      have h : algebraMap ℚ A = (algebraMap K A).comp (algebraMap ℚ K) := Subsingleton.elim _ _
      rw [Algebra.smul_def, Algebra.smul_def, h, RingHom.comp_apply]
      rfl
    rw [he]
    exact W.smul_mem _ hx

private theorem schur_bound_over_field {k : ℕ} [NeZero k] {J : ℕ}
    {K D X S : Type} [Field K] [CharZero K] [DivisionRing D] [Algebra K D]
    [Module.Finite K D] [Algebra.IsCentral K D] [Algebra ℚ D] [Group X] [Finite X]
    [Group.IsPerfect X] [Group S] [IsSimpleGroup S]
    (π : X →* S) (hπ : Function.Surjective π) (hc : π.ker ≤ Subgroup.center X)
    (F : MonoidAlgebra ℚ X →ₐ[ℚ] Matrix (Fin k) (Fin k) D)
    (hF : Function.Surjective F) {C : ℕ}
    (hidx : ∀ {Y : Type} [Group Y] [Finite Y] (ρ : Y →* (Matrix (Fin k) (Fin k) D)ˣ),
      SpansAlgebra (K := K) ρ → ∀ m : ℕ, Module.finrank K D = m ^ 2 → ∀ p j : ℕ, p.Prime →
        p ^ j ∣ m → (∀ b ≤ j, (∃ ζ : K, orderOf ζ = p ^ b) → p ^ b ≤ J) → p ^ j ≤ C)
    (hJ : ∀ (Y : Type) [Group Y] [Finite Y] [Group.IsPerfect Y]
      (ρ : Y →* (Matrix (Fin k) (Fin k) D)ˣ) (q : Y →* S), Function.Surjective q →
      Function.Injective ρ → q.ker ≤ Subgroup.center Y →
      ∀ f : q.ker →* Kˣ, Function.Injective f →
        ∀ m : ℕ, m ∣ Nat.card Y → (∃ ζ : K, orderOf ζ = m) → m ≤ J) :
    Module.finrank K D ≤ (C.factorial) ^ 2 := by
  obtain ⟨m, hm⟩ :=
    MathlibExt.Algebra.CentralSimpleAlgebraDimensionSquareWanted.finrank_centralSimple_eq_sq
      (k := K) (A := D)
  let ρ := (F.toMonoidHom.comp (MonoidAlgebra.of ℚ X)).toHomUnits
  have : Finite ρ.range := Finite.of_surjective _ ρ.rangeRestrict_surjective
  have : Group.IsPerfect ρ.range := Group.IsPerfect.range _
  have hspan : SpansAlgebra (K := K) ρ.range.subtype := spans_image F hF
  have hd := index_dvd_card ρ.range.subtype hspan hm
  rw [hm]
  apply Nat.pow_le_pow_left
  rcases subsingleton_or_nontrivial ρ.range with h | h
  · have he : Nat.card ρ.range ≤ 1 := by
      simpa using Nat.card_le_card_of_injective (fun _ : ρ.range => ())
        (fun _ _ _ => Subsingleton.elim _ _)
    exact (Nat.le_of_dvd Nat.card_pos hd).trans (he.trans (Nat.factorial_pos _))
  obtain ⟨q, hq, hqk⟩ := simple_image π hπ hc ρ.rangeRestrict ρ.rangeRestrict_surjective
  obtain ⟨f, hf⟩ := scalar_center ρ.range.subtype ρ.range.subtype_injective hspan q hqk
  apply Nat.le_of_dvd (Nat.factorial_pos _)
  rw [Nat.dvd_iff_prime_pow_dvd_dvd]
  intro p j hp hj
  refine Nat.dvd_factorial (pow_pos hp.pos j)
    (hidx ρ.range.subtype hspan m hm p j hp hj ?_)
  intro b hb hζ
  exact hJ _ ρ.range.subtype q hq ρ.range.subtype_injective hqk f hf (p ^ b)
    ((pow_dvd_pow p hb).trans (hj.trans hd)) hζ

private theorem exists_schur_bound :
    ∃ d : ℕ → ℕ, ∀ (X : Type) [Group X] [Finite X] [Group.IsPerfect X]
      (S : Type) [Group S], IsSimpleGroup S → ¬ Group.IsSolvable S →
      ∀ π : X →* S, Function.Surjective π → π.ker ≤ Subgroup.center X →
      ∀ (k : ℕ) [NeZero k] (D : Type) [DivisionRing D] [Algebra ℚ D] [Module.Finite ℚ D]
        (F : MonoidAlgebra ℚ X →ₐ[ℚ] Matrix (Fin k) (Fin k) D), Function.Surjective F →
        Module.finrank (Subalgebra.center ℚ D) D ≤ d k := by
  classical
  choose J hJ using fun (k : ℕ) (h : NeZero k) => @bound_split_divisor k h
  choose C hC using fun (k : ℕ) (h : NeZero k) => @index_bound k (J k h) h
  let d (k : ℕ) := if h : NeZero k then ((C k h).factorial) ^ 2 else 0
  refine ⟨d, fun X _ _ _ S _ hS hs π hπ hc k hk D _ _ _ F hF => ?_⟩
  let K := Subalgebra.center ℚ D
  let hK : Field K := (IsSimpleRing.isField_center D).toField
  let hA : Algebra K D := inferInstanceAs (Algebra (Subring.center D) D)
  have : Module.Finite ℚ K := inferInstance
  have hfin : Module.Finite K D := Module.Finite.of_restrictScalars_finite ℚ K D
  have hcen : Algebra.IsCentral K D := by
    constructor
    intro x hx
    exact Algebra.mem_bot.mpr ⟨⟨x, hx⟩, rfl⟩
  have : CharZero D := charZero_of_injective_algebraMap (algebraMap ℚ D).injective
  have hch : CharZero K := (algebraMap K D).charZero
  let g : K →ₐ[ℚ] ℂ := IsAlgClosed.lift
  rw [show d k = ((C k hk).factorial) ^ 2 from dite_eq_left hk]
  refine @schur_bound_over_field k hk (J k hk) K D X S hK hch _ hA hfin hcen _ _ _ _ _ hS π
    hπ hc F hF (C k hk) ?_ ?_
  · exact fun {Y} hY hYf => @hC k hk K D Y hK hch _ hA hfin hcen hY hYf
  · exact fun Y hY hYf hYp => @hJ k hk K D Y S hK hch _ hA hfin hY hYf hYp _ hS hs g.toRingHom

private theorem matrix_embedding_over_field (k : ℕ) (D K : Type) [DivisionRing D] [Field K]
    [Algebra K D] [Module.Finite K D] (g : K →+* ℂ) :
    ∃ m ≤ k * k * Module.finrank K D,
      ∃ e : Matrix (Fin k) (Fin k) D →+* Matrix (Fin m) (Fin m) ℂ, Function.Injective e := by
  let A := Matrix (Fin k) (Fin k) D
  let m := Module.finrank K A
  let b := Module.finBasis K A
  refine ⟨m, ?_, g.mapMatrix.comp (Algebra.leftMulMatrix b).toRingHom, ?_⟩
  · simp [m, A, Module.finrank_matrix]
  · exact (Matrix.map_injective g.injective).comp (Algebra.leftMulMatrix_injective b)

private theorem complex_matrix_embedding (k : ℕ) (D : Type) [DivisionRing D] [Algebra ℚ D]
    [Module.Finite ℚ D] :
    ∃ m ≤ k * k * Module.finrank (Subalgebra.center ℚ D) D,
      ∃ e : Matrix (Fin k) (Fin k) D →+* Matrix (Fin m) (Fin m) ℂ, Function.Injective e := by
  let K := Subalgebra.center ℚ D
  let hK : Field K := (IsSimpleRing.isField_center D).toField
  let hA : Algebra K D := inferInstanceAs (Algebra (Subring.center D) D)
  have : Module.Finite ℚ K := inferInstance
  have hfin : Module.Finite K D := Module.Finite.of_restrictScalars_finite ℚ K D
  let g : K →ₐ[ℚ] ℂ := IsAlgClosed.lift
  exact @matrix_embedding_over_field k D K _ hK hA hfin g.toRingHom

private theorem component_degree_le {T R ι : Type} [DivisionRing T] [Ring R] [Algebra ℚ R]
    {n : ℕ} (f : R →+* Matrix (Fin n) (Fin n) T) (hf : Function.Injective f)
    {D : ι → Type} [∀ i, DivisionRing (D i)] [∀ i, Algebra ℚ (D i)] {k : ι → ℕ}
    (e : R ≃ₐ[ℚ] ∀ i, Matrix (Fin (k i)) (Fin (k i)) (D i)) (i : ι) : k i ≤ n := by
  classical
  let a (j : Fin (k i)) : ∀ l, Matrix (Fin (k l)) (Fin (k l)) (D l) :=
    Pi.single i (Matrix.single j j 1)
  let E j := f (e.symm (a j))
  have he : Fintype.card (Fin (k i)) ≤ n := by
    apply card_le_of_orthogonal E
    · intro j h
      have hd : a j = 0 := e.symm.injective (hf (h.trans (map_zero _).symm) |>.trans
        (map_zero _).symm)
      have h1 := congrArg (fun v => v i j j) hd
      simp [a] at h1
    · intro j
      unfold E
      rw [← map_mul, ← map_mul]
      have hh : a j * a j = a j := by
        funext l
        by_cases hl : l = i
        · subst l
          simp [a, Matrix.single_mul_single_same]
        · simp [a, hl]
      rw [hh]
    · intro j j' hj
      unfold E
      rw [← map_mul, ← map_mul]
      have hh : a j * a j' = 0 := by
        funext l
        by_cases hl : l = i
        · subst l
          simp [a, Matrix.single_mul_single_of_ne _ _ _ _ hj]
        · simp [a, hl]
      rw [hh, map_zero, map_zero]
  simpa using he

private theorem exists_small_complex_image {X T : Type} [Group X] [Finite X] [Nontrivial X]
    [DivisionRing T] [CharZero T] {n : ℕ} (ρ : X →* (Matrix (Fin n) (Fin n) T)ˣ)
    (hρ : Function.Injective ρ) (d : ℕ → ℕ)
    (hd : ∀ (k : ℕ) [NeZero k] (D : Type) [DivisionRing D] [Algebra ℚ D] [Module.Finite ℚ D]
      (F : MonoidAlgebra ℚ X →ₐ[ℚ] Matrix (Fin k) (Fin k) D), Function.Surjective F →
      Module.finrank (Subalgebra.center ℚ D) D ≤ d k) :
    ∃ m ≤ (Finset.range (n + 1)).sup (fun k => k * k * d k),
      ∃ f : X →* Matrix.GeneralLinearGroup (Fin m) ℂ, ∃ x, f x ≠ 1 := by
  classical
  let v : X →* Matrix (Fin n) (Fin n) T :=
    { toFun x := (ρ x).val
      map_one' := by simp
      map_mul' := by simp }
  let F := MonoidAlgebra.lift ℚ _ X v
  let R := F.range
  have : NeZero (Nat.card X : ℚ) := ⟨by exact_mod_cast (Nat.card_pos (α := X)).ne'⟩
  have hF : Function.Surjective F.rangeRestrict := F.rangeRestrict_surjective
  have : IsSemisimpleRing R := RingHom.isSemisimpleRing_of_surjective F.rangeRestrict.toRingHom hF
  have : Module.Finite ℚ R := Module.Finite.of_surjective F.rangeRestrict.toLinearMap hF
  obtain ⟨s, D, k, hD, hDq, hDf, hk, ⟨e⟩⟩ :=
    IsSemisimpleRing.exists_algEquiv_pi_matrix_divisionRing_finite ℚ R
  let r : X →* R := F.rangeRestrict.toMonoidHom.comp (MonoidAlgebra.of ℚ X)
  obtain ⟨x, hx⟩ := exists_ne (1 : X)
  have hne : e (r x) ≠ 1 := by
    intro he
    have h := e.injective (he.trans (map_one e).symm)
    have he' : F (MonoidAlgebra.of ℚ X x) = 1 := congrArg Subtype.val h
    rw [MonoidAlgebra.lift_of] at he'
    exact hx (hρ (Units.ext (he'.trans (congrArg Units.val (map_one ρ)).symm)))
  obtain ⟨i, hi⟩ : ∃ i, e (r x) i ≠ 1 := by
    by_contra! h
    exact hne (funext h)
  let P := Pi.evalAlgHom ℚ (fun j => Matrix (Fin (k j)) (Fin (k j)) (D j)) i
  let G := P.comp (e.toAlgHom.comp F.rangeRestrict)
  have hg : Function.Surjective G := (Function.surjective_eval i).comp (e.surjective.comp hF)
  have hb := hd (k i) (D i) G hg
  have hi' := component_degree_le R.val.toRingHom Subtype.val_injective e i
  obtain ⟨m, hm, g, hginj⟩ := complex_matrix_embedding (k i) (D i)
  let f : X →* Matrix (Fin m) (Fin m) ℂ :=
    g.toMonoidHom.comp (G.toMonoidHom.comp (MonoidAlgebra.of ℚ X))
  refine ⟨m, hm.trans ((Nat.mul_le_mul_left _ hb).trans ?_), f.toHomUnits, x, ?_⟩
  · exact Finset.le_sup (f := fun k => k * k * d k) (Finset.mem_range.mpr (Nat.lt_succ_of_le hi'))
  · intro h
    apply hi
    apply hginj
    rw [map_one]
    exact congrArg Units.val h

-- The order of `S` is bounded by a function of `n`, if a perfect finite group of `n × n` matrices
-- maps onto `S` with central kernel.
private theorem exists_bound_quasisimple :
    ∃ b : ℕ → ℕ, ∀ (T : Type) [DivisionRing T] [CharZero T] (n : ℕ)
      (X : Type) [Group X] [Finite X] [Group.IsPerfect X]
      (ρ : X →* (Matrix (Fin n) (Fin n) T)ˣ), Function.Injective ρ →
      ∀ (S : Type) [Group S], IsSimpleGroup S → ¬ Group.IsSolvable S →
        ∀ π : X →* S, Function.Surjective π → π.ker ≤ Subgroup.center X → Nat.card S ≤ b n := by
  obtain ⟨d, hd⟩ := exists_schur_bound
  choose J hJ using MathlibExt.GroupTheory.JordanLinearGroupsWanted.jordan_linear_groups
  let M (n : ℕ) := (Finset.range (n + 1)).sup (fun k => k * k * d k)
  refine ⟨fun n => (Finset.range (M n + 1)).sup J, fun T _ _ n X _ _ _ ρ hρ S _ hS hs π hπ hc => ?_⟩
  have : Nontrivial X := hπ.nontrivial
  obtain ⟨m, hm, f, x, hx⟩ := exists_small_complex_image ρ hρ d (hd X S hS hs π hπ hc)
  have : Finite f.range := Finite.of_surjective _ f.rangeRestrict_surjective
  obtain ⟨A, _, hn, ha, hi⟩ := hJ m f.range inferInstance
  let B := A.comap f
  have hB : B.Normal := by
    constructor
    intro a h g
    change f (g * a * g⁻¹) ∈ A
    rw [map_mul, map_mul, map_inv]
    exact hn _ ⟨g, rfl⟩ _ h
  have hnorm : (B.map π).Normal := hB.map _ hπ
  rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal (B.map π) with hbot | htop
  · have hle := (B.map_eq_bot_iff.mp hbot)
    have h := Subgroup.index_antitone hle
    rw [Subgroup.index_ker, π.range_eq_top_of_surjective hπ, Subgroup.card_top,
      show B = A.comap f from rfl, Subgroup.index_comap] at h
    exact h.trans (hi.trans (Finset.le_sup (Finset.mem_range.mpr (Nat.lt_succ_of_le hm))))
  · have hb := commutator_le_of_full_image π hc B htop
    have hmem (g : X) : f g ∈ A := hb Group.IsPerfect.mem_commutator
    have hle : commutator X ≤ f.ker := by
      rw [commutator_def, Subgroup.commutator_le]
      intro a _ b _
      rw [MonoidHom.mem_ker, map_commutatorElement, commutatorElement_eq_one_iff_mul_comm]
      exact ha _ (hmem a) _ (hmem b)
    exact (hx (MonoidHom.mem_ker.mp (hle Group.IsPerfect.mem_commutator))).elim

-- The same for every finite group of `n × n` matrices that maps onto `S`.
private theorem exists_bound_simple_section :
    ∃ b : ℕ → ℕ, ∀ (T : Type) [DivisionRing T] [CharZero T] (n : ℕ)
      (X : Type) [Group X] [Finite X] (ρ : X →* (Matrix (Fin n) (Fin n) T)ˣ),
      Function.Injective ρ → ∀ (S : Type) [Group S], IsSimpleGroup S → ¬ Group.IsSolvable S →
        ∀ π : X →* S, Function.Surjective π → Nat.card S ≤ b n := by
  obtain ⟨b, hb⟩ := exists_bound_quasisimple
  choose c hc using central_solvable_normal
  refine ⟨fun n => max (b n) (c n).factorial, fun T _ _ n X _ _ ρ hρ S _ hS hs π hπ => ?_⟩
  by_cases hsmall : Nat.card S ≤ (c n).factorial
  · exact hsmall.trans (le_max_right _ _)
  obtain ⟨U, hu, hmin⟩ := minimal_lift π hπ
  obtain ⟨hperf, hsol, hidx⟩ := minimal_lift_properties hs _ hu hmin
  have hsub : ∀ B : Subgroup U, B.index ≤ c n → B = ⊤ := fun B hB => by
    by_contra hne
    exact hsmall ((hidx B hne).trans (Nat.factorial_le hB))
  have hρ' := hρ.comp U.subtype_injective
  have hker := hc n T U (ρ.comp U.subtype) hρ' hsub _ inferInstance hsol
  exact (hb T n U (ρ.comp U.subtype) hρ' S hS hs _ hu hker).trans (le_max_left _ _)

-- Semisimple quotients of finite groups of `n × n` matrices have bounded order.
public theorem exists_bound_semisimple_section :
    ∃ g : ℕ → ℕ, ∀ (T : Type) [DivisionRing T] [CharZero T] (n : ℕ)
      (X : Type) [Group X] [Finite X] (ρ : X →* (Matrix (Fin n) (Fin n) T)ˣ),
      Function.Injective ρ → ∀ (W : Type) [Group W] (π : X →* W), Function.Surjective π →
        (∀ w : W, (∀ (S : Type) [Group S], IsSimpleGroup S → ¬ Group.IsSolvable S →
          ∀ φ : W →* S, Function.Surjective φ → φ w = 1) → w = 1) → Nat.card W ≤ g n := by
  obtain ⟨b, hb⟩ := exists_bound_simple_section
  choose g hg using fun n => exists_bound_quotient_exponent n (b n).factorial (Nat.factorial_pos _)
  refine ⟨g, fun T _ _ n X _ _ ρ hρ W _ π hπ hss => ?_⟩
  refine hg n T X ρ hρ W π hπ fun w => hss _ fun S _ hS hn φ hφ => ?_
  have : Finite S := Finite.of_surjective (φ.comp π) (hφ.comp hπ)
  have hle := hb T n X ρ hρ S hS hn (φ.comp π) (hφ.comp hπ)
  rw [map_pow]
  obtain ⟨k, hk⟩ := Nat.dvd_factorial (Nat.card_pos (α := S)) hle
  rw [hk, pow_mul, pow_card_eq_one', one_pow]

end MathlibExt.GroupTheory.SkewLinearSolubleBoundedIndex.Internal
