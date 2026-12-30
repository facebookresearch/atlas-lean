/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicGeometry.Internal.UniversalBundleObstruction.CurvePencilMap

@[expose] public noncomputable section

/-!
# Stability of the kernel in the high twist of the pencil
-/

namespace MathlibExt.AlgebraicGeometry.CurveVectorBundles.Internal.PointCharts.Presentation

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open _root_.AlgebraicGeometry
open MathlibExt.AlgebraicGeometry.CoherentCurveLinearSeries
open MathlibExt.LinearAlgebra.SectionPencil.Internal
open MathlibExt.LinearAlgebra.CyclicShiftMatrix.Internal
open StableBundleModuli

universe u
variable {k : Type u} [Field k] [IsAlgClosed k] {X : Scheme.{u}} [IsIntegral X]
  {f : X ⟶ Spec (.of k)} [IsProperCurve f] [SmoothOfRelativeDimension 1 f] {T : PointCharts X}
  [Algebra k X.functionField] {hf : algebraMap k X.functionField = kK f}
  {r n q : ℕ} {d : ℤ} (P : T.Presentation f hf r d)

private theorem coord_add {E : X.Modules} {M : Matrix (Fin r) (Fin r) X.functionField}
    {U V O : X.Opens} (ho : Nonempty O) (a b : E ⟶ gluedSheaf U V M) (x : Γ(E, O)) :
    gluedTuple ho ((a + b).app O x) = gluedTuple ho (a.app O x) + gluedTuple ho (b.app O x) := by
  change gluedTuple ho (a.app O x + b.app O x) = _
  simp only [gluedTuple, map_add, ratTuple_add]

private theorem coord_zero {E : X.Modules} {M : Matrix (Fin r) (Fin r) X.functionField}
    {U V O : X.Opens} (ho : Nonempty O) (x : Γ(E, O)) :
    gluedTuple ho ((0 : E ⟶ gluedSheaf U V M).app O x) = 0 := by
  change gluedTuple ho (0 : Γ(gluedSheaf U V M, O)) = _
  simp only [gluedTuple, map_zero, ratTuple_zero]

omit [IsAlgClosed k] [IsProperCurve f] [SmoothOfRelativeDimension 1 f] in
private theorem coord_weight {E : X.Modules} {M : Matrix (Fin r) (Fin r) X.functionField}
    {U V : X.Opens} (ht : Nonempty (⊤ : X.Opens)) (a : k) (g : E ⟶ gluedSheaf U V M)
    (x : Γ(E, ⊤)) (he : algebraMap k X.functionField = kK f) :
    gluedTuple ht ((weightedMap (globalScalarMap f a) g).app ⊤ x) =
      a • gluedTuple ht (g.app ⊤ x) := by
  rw [weightedMap_app]
  unfold gluedTuple
  rw [map_smul, ratTuple_smul, ← algebraMap_smul X.functionField a, he]
  exact congrArg (fun y : X.functionField ↦ y • ratTuple _ ht (gluedIncl U V M _ (g.app ⊤ x)))
    (germ_res_globalScalarMap f ht a)

-- The fibre map in a given twist.
abbrev fibreMapAt (j : ℤ) (n : ℕ) (ζ u z : k) :=
  (P.five j).pencil n (globalScalarMap f ζ) (globalScalarMap f u) (globalScalarMap f z)

omit [IsAlgClosed k] [SmoothOfRelativeDimension 1 f] in
private theorem coord_entry_left (S D : Matrix (Fin n) (Fin n) k) (a : k)
    (j : ℤ) (ht : Nonempty (⊤ : X.Opens)) (i l : Fin n) (x : Γ(T.twist P.M j, ⊤)) :
    gluedTuple ht (((P.five j).entry n (S.map (globalScalarMap f)) (D.map (globalScalarMap f))
      (globalScalarMap f a) i (.inl l)).app ⊤ x) =
      (if i = l then gluedTuple ht x else 0) + a • (S i l • P.c • gluedTuple ht x) := by
  simp only [Five.entry, Five.original, Five.variation, Matrix.map_apply]
  have hw := coord_weight (U := T.U) (V := T.V) (M := T.τ ^ (j + P.q) • P.M) ht
    (E := T.twist P.M j) (f := f)
  have hwa := fun (b : k) (g : T.twist P.M j ⟶ T.twist P.M (j + P.q)) ↦ hw b g x hf
  have ha := coord_add (U := T.U) (V := T.V) (M := T.τ ^ (j + P.q) • P.M) ht
    (E := T.twist P.M j)
  have had := fun (v w : T.twist P.M j ⟶ T.twist P.M (j + P.q)) ↦ ha v w x
  have hA := had (if i = l then (P.five j).fst else 0)
    (weightedMap (globalScalarMap f a) (weightedMap (globalScalarMap f (S i l)) (P.five j).shift))
  refine hA.trans (congrArg₂ (· + ·) ?_ ?_)
  · by_cases h : i = l
    · rw [ite_eq_left h, ite_eq_left h]
      exact (tuple_mulSection P.M j P.one_mem ht x).trans (one_smul _ _)
    · rw [ite_eq_right h, ite_eq_right h]
      exact coord_zero ht x
  · exact (hwa a _).trans (congrArg (a • ·) ((hwa (S i l) _).trans
      (congrArg (S i l • ·) (tuple_mulSection P.M j P.scalar.sec.2.1 ht x))))

omit [IsAlgClosed k] [SmoothOfRelativeDimension 1 f] in
private theorem coord_entry_right (S D : Matrix (Fin n) (Fin n) k) (a : k)
    (j : ℤ) (ht : Nonempty (⊤ : X.Opens)) (i l : Fin n) (x : Γ(T.twist P.M j, ⊤)) :
    gluedTuple ht (((P.five j).entry n (S.map (globalScalarMap f)) (D.map (globalScalarMap f))
      (globalScalarMap f a) i (.inr l)).app ⊤ x) =
      (if i = l then P.b • gluedTuple ht x else 0) +
      a • (D i l • P.d₁ • gluedTuple ht x + (S * D) i l • P.d₂ • gluedTuple ht x) := by
  simp only [Five.entry, Five.original, Five.variation]
  rw [← Matrix.map_mul (f := globalScalarMap f)]
  simp only [Matrix.map_apply]
  have hw := coord_weight (U := T.U) (V := T.V) (M := T.τ ^ (j + P.q) • P.M) ht
    (E := T.twist P.M j) (f := f)
  have hwa := fun (b : k) (g : T.twist P.M j ⟶ T.twist P.M (j + P.q)) ↦ hw b g x hf
  have ha := coord_add (U := T.U) (V := T.V) (M := T.τ ^ (j + P.q) • P.M) ht
    (E := T.twist P.M j)
  have had := fun (v w : T.twist P.M j ⟶ T.twist P.M (j + P.q)) ↦ ha v w x
  let Y := weightedMap (globalScalarMap f (D i l)) (P.five j).diag
  let Z := weightedMap (globalScalarMap f ((S * D) i l)) (P.five j).mixed
  have hA := had (if i = l then (P.five j).snd else 0) (weightedMap (globalScalarMap f a) (Y + Z))
  refine hA.trans (congrArg₂ (· + ·) ?_ ?_)
  · by_cases h : i = l
    · rw [ite_eq_left h, ite_eq_left h]
      exact tuple_mulSection P.M j P.scalar.sec.1 ht x
    · rw [ite_eq_right h, ite_eq_right h]
      exact coord_zero ht x
  · refine (hwa a (Y + Z)).trans (congrArg (a • ·) ((had Y Z).trans (congrArg₂ (· + ·) ?_ ?_)))
    · exact (hwa (D i l) (P.five j).diag).trans
        (congrArg (D i l • ·) (tuple_mulSection P.M j P.scalar.sec.2.2.1 ht x))
    · exact (hwa ((S * D) i l) (P.five j).mixed).trans
        (congrArg ((S * D) i l • ·) (tuple_mulSection P.M j P.scalar.sec.2.2.2 ht x))

private theorem tuple_sum {M : Matrix (Fin r) (Fin r) X.functionField} {U V O : X.Opens}
    {I : Type} [Fintype I] (ho : Nonempty O) (s : I → Γ(gluedSheaf U V M, O)) :
    gluedTuple ho (∑ i, s i) = ∑ i, gluedTuple ho (s i) := by
  unfold gluedTuple
  rw [map_sum, ratTuple_sum]

omit [IsAlgClosed k] [SmoothOfRelativeDimension 1 f] in
-- The rational-coordinate equation satisfied by sections killed by the pencil.
private theorem kernel_tuple (j : ℤ) (ζ u z : k)
    (x : Γ(copies (Fin n ⊕ Fin n) (T.twist P.M j), ⊤))
    (hx : (P.fibreMapAt j n ζ u z).app ⊤ x = 0) :
    pencilMap ζ u z P.b P.c P.d₁ P.d₂ (pairTuple ⟨⟨genericPoint X, trivial⟩⟩ x) = 0 := by
  let S := shift (n := n) u
  let D := twistDiag (n := n) ζ z
  let a := z ^ n - 1
  let h := globalScalarMap f
  let ht : Nonempty (⊤ : X.Opens) := ⟨⟨genericPoint X, trivial⟩⟩
  let y := fun l : Fin n ⊕ Fin n ↦ (pr (T.twist P.M j) l).app ⊤ x
  have hπ : P.fibreMapAt j n ζ u z = arrayMap ((P.five j).entry n (S.map h) (D.map h) (h a)) := by
    unfold fibreMapAt Five.pencil S D a h
    rw [shift_map, twistDiag_map, map_sub, map_pow, map_one]
  funext i
  have h0 : ∑ l, (((P.five j).entry n (S.map h) (D.map h) (h a) i l).app ⊤ (y l)) = 0 := by
    rw [hπ] at hx
    have h1 := congrArg ((pr _ i).app ⊤) hx
    rw [arrayMap_apply, map_zero] at h1
    exact h1
  have h1 := congrArg (gluedTuple (M := T.τ ^ (j + P.q) • P.M) (U := T.U) (V := T.V) ht) h0
  erw [tuple_sum, Fintype.sum_sum_type] at h1
  have hzero : gluedTuple ht (0 : Γ(T.twist P.M (j + P.q), ⊤)) = 0 := by
    unfold twist
    simp only [gluedTuple, map_zero, ratTuple_zero]
  simp only [h, coord_entry_left, coord_entry_right, hzero, Finset.sum_add_distrib,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true, ← Finset.smul_sum] at h1
  have hs (A : Matrix (Fin n) (Fin n) k) (b : X.functionField) (g : Fin n → Fin n ⊕ Fin n) :
      ∑ l, A i l • b • gluedTuple ht (y (g l)) = b • mix A (fun l ↦ gluedTuple ht (y (g l))) i := by
    rw [mix, Finset.smul_sum]
    exact Finset.sum_congr rfl fun l _ ↦ smul_comm _ _ _
  rw [hs S P.c Sum.inl, hs D P.d₁ Sum.inr, hs (S * D) P.d₂ Sum.inr] at h1
  rw [add_add_add_comm, ← smul_add, ← add_assoc] at h1
  exact h1

omit [IsAlgClosed k] [SmoothOfRelativeDimension 1 f] in
-- Rank of the kernel in a twist where the pencil is surjective.
theorem fibre_rank (j : ℤ) (n : ℕ) (ζ u z : k) [Epi (P.fibreMapAt j n ζ u z)] :
    IsVectorBundle (kernel (P.fibreMapAt j n ζ u z)) (n * r) := by
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian f
  exact kernel_bundle_of_add _ (bundle_copies (P.transition.twist_bundle j) (Fin n ⊕ Fin n))
    (bundle_copies (P.transition.twist_bundle (j + P.q)) (Fin n)) (by simp [add_mul])

-- Degree of the kernel in a twist where the pencil is surjective.
theorem fibre_degree (j : ℤ) (n : ℕ) (ζ u z : k) [Epi (P.fibreMapAt j n ζ u z)] :
    bundleDegree f _ _ (P.fibre_rank j n ζ u z) = n * (d + (P.m + j - P.q) * r) := by
  let p := P.fibreMapAt j n ζ u z
  have h := bundleDegree_shortExact f (ShortComplex.mk (kernel.ι p) p (kernel.condition p))
    { exact := ShortComplex.kernelSequence_exact p }
    (by simp [add_mul]) (P.fibre_rank j n ζ u z) (bundle_copies (P.transition.twist_bundle j)
      (Fin n ⊕ Fin n)) (bundle_copies (P.transition.twist_bundle (j + P.q)) (Fin n))
  dsimp only [ShortComplex.mk] at h
  rw [degree_copies f (P.transition.twist_bundle j),
    degree_copies f (P.transition.twist_bundle (j + P.q)), P.transition.twist_degree f,
    P.transition.twist_degree f, P.deg,
    Fintype.card_sum, Fintype.card_fin] at h
  push_cast at h
  linarith

-- The kernel is stable in the high twist on the expansion locus.
theorem stable_fibre_high {ζ u z : k} (hr : 0 < r) (hn : 0 < n)
    (h : P.Strong n ζ u z) [Epi (P.fibreMapAt P.q n ζ u z)] :
    IsStable f _ (n * r) (P.fibre_rank P.q n ζ u z) (Nat.mul_pos hn hr) := by
  have hdeg := P.fibre_degree P.q n ζ u z
  rw [add_sub_cancel_right] at hdeg
  have heq : T.twist P.M P.q = P.high := by unfold twist high; rw [zpow_natCast]
  let α : copies (Fin n ⊕ Fin n) (T.twist P.M P.q) ≅ copies (Fin n ⊕ Fin n) P.high :=
    eqToIso (congrArg (copies (Fin n ⊕ Fin n)) heq)
  let p := P.fibreMapAt P.q n ζ u z
  refine P.stable_high hr hn h (kernel.ι p ≫ α.hom) (P.fibre_rank P.q n ζ u z) hdeg ?_
  intro x
  have hx : p.app ⊤ ((kernel.ι p).app ⊤ x) = 0 :=
    congr($(congrArg (fun g ↦ Scheme.Modules.Hom.app g ⊤) (kernel.condition p)) x)
  have he := P.kernel_tuple P.q ζ u z _ hx
  have hpair (M M' : Matrix (Fin r) (Fin r) X.functionField) (h : M = M')
      (s : Γ(copies (Fin n ⊕ Fin n) (gluedSheaf T.U T.V M), ⊤)) :
      pairTuple ⟨⟨genericPoint X, trivial⟩⟩ ((eqToHom (congrArg (fun A ↦
        copies (Fin n ⊕ Fin n) (gluedSheaf T.U T.V A)) h)).app ⊤ s) =
      pairTuple ⟨⟨genericPoint X, trivial⟩⟩ s := by subst h; rfl
  have h' := hpair (T.τ ^ (P.q : ℤ) • P.M) (T.τ ^ P.q • P.M) (by rw [zpow_natCast])
    ((kernel.ι p).app ⊤ x)
  exact (congrArg (pencilMap ζ u z P.b P.c P.d₁ P.d₂) h').trans he

end MathlibExt.AlgebraicGeometry.CurveVectorBundles.Internal.PointCharts.Presentation
