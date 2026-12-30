/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.DGCyclicMixedModels
public import MathlibExt.Algebra.Homology.DGHochschildMixedModel.Bar

/-!
# The Hochschild mixed complex of a DG algebra

For a DG algebra `A` over a commutative ring `k`, the Hochschild complex in total degree `r` is
the direct sum of the degree-`r + n` terms of `A^{⊗(n+1)}` over bar degrees `n ≥ 0`.
Its differential is `d = (-1)^n d_internal + b`, and its degree-`-1` Connes operator is
`B = (1 - t)sN`. These maps satisfy `d² = 0`, `B² = 0` and `dB + Bd = 0`.

## References

* [J.-L. Loday, *Cyclic Homology* (2nd ed., §§1.1, 2.1)][Loday1998Cyclic] (not read; unverified).
* [D. Kaledin, *Non-commutative Hodge-to-de Rham degeneration via the method of Deligne-Illusie*
  (arXiv:math/0611623v4, §1.3)][Kaledin2006Degeneration] (not read; unverified).
-/

public noncomputable section

namespace MathlibExt.Algebra.Homology.DGHochschildMixedModel

open _root_.CategoryTheory MonoidalCategory Preadditive Limits
open MathlibExt.CategoryTheory.DGModelContracts
open MathlibExt.Algebra.Homology.DGCyclicBarModels
open MathlibExt.Algebra.Homology.DGCyclicMixedModels

universe u

variable {k : Type u} [CommRing k] (A : DGAlgebra k)

private abbrev bar (n : ℕ) := tensorPower A.X (n + 1)

private abbrev values (r : ℤ) := ModuleCat.of k (HochschildValues A r)

private abbrev D (r : ℤ) : values A r ⟶ values A (r + 1) :=
  ModuleCat.ofHom (hochschildDifferential A r)

private def incl (n : ℕ) {j r : ℤ} (h : j = r + n) : (bar A n).X j ⟶ values A r :=
  eqToHom (congrArg (bar A n).X h) ≫ ModuleCat.ofHom (includeHochschild A r n)

-- Work with a variable family when evaluating a degree-raising block. Its column casts then
-- compare indices without reducing the internals of the tensor-power complexes.
private abbrev column (K : ℕ → Cochains k) (r : ℤ) (n : ℕ) := ↥((K (n + 1)).X (r + n))

private def columnInclusion (K : ℕ → Cochains k) (n : ℕ) {j r : ℤ} (h : j = r + n) :
    (K (n + 1)).X j ⟶ ModuleCat.of k (DirectSum ℕ (column K r)) :=
  eqToHom (congrArg (K (n + 1)).X h) ≫ ModuleCat.ofHom (DirectSum.lof k ℕ (column K r) n)

private def columnMap (K : ℕ → Cochains k) (f : ∀ n, K (n + 1) ⟶ K (n + 2)) (r : ℤ) :
    DirectSum ℕ (column K r) →ₗ[k] DirectSum ℕ (column K (r - 1)) :=
  DirectSum.toModule k ℕ _ fun n => (DirectSum.lof k ℕ (column K (r - 1)) (n + 1)).comp
    ((degreeCast (K (n + 2)) (by omega)).comp ((f n).f (r + n)).hom)

private lemma columnMap_on (K : ℕ → Cochains k) (f : ∀ n, K (n + 1) ⟶ K (n + 2))
    (n : ℕ) {j r : ℤ} (h : j = r + n) :
    columnInclusion K n h ≫ ModuleCat.ofHom (columnMap K f r) =
      (f n).f j ≫ columnInclusion K (n + 1) (r := r - 1) (by omega) := by
  subst j
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  change columnMap K f r (DirectSum.lof k ℕ (column K r) n x) = _
  rw [columnMap, DirectSum.toModule_lof]; rfl

private def B (r s : ℤ) (h : r - 1 = s) : values A r ⟶ values A s :=
  ModuleCat.ofHom (connesDifferential A r) ≫ eqToHom (congrArg (values A) h)

private lemma incl_B (n : ℕ) {j r s : ℤ} (h : j = r + n) (hs : r - 1 = s) :
    incl A n h ≫ B A r s hs = (connesBar A n).f j ≫ incl A (n + 1) (r := s) (by omega) := by
  subst s
  rw [B, eqToHom_refl, Category.comp_id]
  have e : connesDifferential A r = columnMap (tensorPower A.X) (connesBar A) r := rfl
  rw [e]
  exact columnMap_on (tensorPower A.X) (connesBar A) n h

private lemma boundary_component (n : ℕ) (j : ℤ) : ((boundary A n).f j).hom =
    ∑ i : Fin (n + 2), (-1 : ℤ) ^ i.val • ((barFace A n i).f j).hom := by
  let F := HomologicalComplex.eval (ModuleCat.{u} k) (.up ℤ) j
  change (F.map (∑ i : Fin (n + 2), (-1 : ℤ) ^ i.val • barFace A n i)).hom = _
  simp only [Functor.map_sum, Functor.map_zsmul, ModuleCat.hom_sum, ModuleCat.hom_zsmul]
  rfl

private lemma incl_D_zero {j r : ℤ} (h : j = r + (0 : ℕ)) :
    incl A 0 h ≫ D A r = (bar A 0).d j (j + 1) ≫ incl A 0 (r := r + 1) (by omega) := by
  subst j
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  change hochschildDifferential A r (includeHochschild A r 0 x) = internalBlock A r 0 x
  rw [hochschildDifferential, includeHochschild, DirectSum.toModule_lof, pow_zero, one_smul,
    faceBlock, add_zero]

private lemma incl_D_succ (n : ℕ) {j r : ℤ} (h : j = r + (n + 1 : ℕ)) :
    incl A (n + 1) h ≫ D A r =
      (-1 : ℤ) ^ (n + 1) • ((bar A (n + 1)).d j (j + 1) ≫ incl A (n + 1) (r := r + 1) (by omega)) +
      (boundary A n).f j ≫ incl A n (r := r + 1) (by omega) := by
  subst j
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  change hochschildDifferential A r (includeHochschild A r (n + 1) x) =
    (-1 : ℤ) ^ (n + 1) • internalBlock A r (n + 1) x +
      includeHochschild A (r + 1) n (degreeCast (bar A n) (by omega) (((boundary A n).f _).hom x))
  rw [hochschildDifferential, includeHochschild, DirectSum.toModule_lof, boundary_component]
  rfl

private lemma values_ext {r : ℤ} {M : ModuleCat.{u} k} {f g : values A r ⟶ M}
    (h : ∀ n, incl A n (r := r) rfl ≫ f = incl A n rfl ≫ g) : f = g := by
  apply ModuleCat.hom_ext
  apply DirectSum.linearMap_ext k
  intro n
  exact congrArg ModuleCat.Hom.hom (h n)

private lemma D_sq (r : ℤ) : D A r ≫ D A (r + 1) = 0 := by
  apply values_ext A
  intro n
  rw [comp_zero, ← Category.assoc]
  cases n with
  | zero =>
    rw [incl_D_zero, Category.assoc, incl_D_zero, HomologicalComplex.d_comp_d_assoc, zero_comp]
  | succ n =>
    rw [incl_D_succ, add_comp, zsmul_comp, Category.assoc, Category.assoc, incl_D_succ,
      comp_add, comp_zsmul, HomologicalComplex.d_comp_d_assoc, zero_comp, smul_zero, zero_add]
    cases n with
    | zero =>
      rw [incl_D_zero, ← HomologicalComplex.Hom.comm_assoc]
      simp
    | succ n =>
      rw [incl_D_succ, comp_add, comp_zsmul, HomologicalComplex.Hom.comm_assoc]
      have h := congrArg (fun f : bar A (n + 2) ⟶ bar A n => f.f (r + (n + 2 : ℕ)))
        (boundary_sq A n)
      simp only [HomologicalComplex.comp_f, HomologicalComplex.zero_f] at h
      rw [reassoc_of% h]
      simp [pow_succ]

private def totalComplex : Cochains k :=
  CochainComplex.of (values A) (D A) (D_sq A)

/-- The direct-sum Hochschild cochain complex, before adjoining the Connes operator. -/
def hochschildTotalModel : HochschildTotalModel A where
  complex := totalComplex A
  termIso _ := Iso.refl _
  differential_eq r := by simp [totalComplex, CochainComplex.of_d]

private def totalD (r s : ℤ) (h : r + 1 = s) : values A r ⟶ values A s :=
  D A r ≫ eqToHom (congrArg (values A) h)

private lemma total_d (r s : ℤ) (h : r + 1 = s) : (totalComplex A).d r s = totalD A r s h := by
  subst s
  simp [totalComplex, CochainComplex.of_d, totalD]

private lemma incl_d_zero {j r s : ℤ} (h : j = r + (0 : ℕ)) (hs : r + 1 = s) :
    incl A 0 h ≫ totalD A r s hs =
      (bar A 0).d j (j + 1) ≫ incl A 0 (r := s) (by omega) := by
  subst s
  rw [totalD, eqToHom_refl, Category.comp_id]
  exact incl_D_zero A h

private lemma incl_d_succ (n : ℕ) {j r s : ℤ} (h : j = r + (n + 1 : ℕ)) (hs : r + 1 = s) :
    incl A (n + 1) h ≫ totalD A r s hs =
      (-1 : ℤ) ^ (n + 1) • ((bar A (n + 1)).d j (j + 1) ≫ incl A (n + 1) (r := s) (by omega)) +
      (boundary A n).f j ≫ incl A n (r := s) (by omega) := by
  subst s
  rw [totalD, eqToHom_refl, Category.comp_id]
  exact incl_D_succ A n h

private lemma eval_zero {K L M : Cochains k} (f : K ⟶ L) (g : L ⟶ M)
    (h : f ≫ g = 0) (j : ℤ) : f.f j ≫ g.f j = 0 :=
  congrArg (fun u : K ⟶ M => u.f j) h

private lemma eval_mixed {K L M : Cochains k} (a : K ⟶ L) (b : L ⟶ K) (c : K ⟶ M) (d : M ⟶ K)
    (h : a ≫ b + c ≫ d = 0) (j : ℤ) {V : ModuleCat.{u} k} (i : K.X j ⟶ V) :
    a.f j ≫ b.f j ≫ i = -(c.f j ≫ d.f j ≫ i) := by
  have e : a.f j ≫ b.f j + c.f j ≫ d.f j = 0 := congrArg (fun u : K ⟶ K => u.f j) h
  rw [← Category.assoc, ← Category.assoc, eq_neg_of_add_eq_zero_left e, neg_comp]

private lemma total_square (r s t : ℤ) (hs : r - 1 = s) (ht : s - 1 = t) :
    B A r s hs ≫ B A s t ht = 0 := by
  apply values_ext A
  intro n
  rw [comp_zero, ← Category.assoc, incl_B, Category.assoc, incl_B,
    reassoc_of% (eval_zero _ _ (connesBar_comp_succ A n) (r + n)), zero_comp]

-- With the column family abstract, this computation uses only cochain-map naturality and
-- the bar identities: no reduction of the components of a tensor product is needed.
private lemma diagonal_anticomm (K : ℕ → Cochains k) (V : ℤ → ModuleCat.{u} k)
    (inc : ∀ (n : ℕ) {j r : ℤ}, j = r + n → ((K (n + 1)).X j ⟶ V r))
    (d : ∀ r s : ℤ, r + 1 = s → (V r ⟶ V s)) (B : ∀ r s : ℤ, r - 1 = s → (V r ⟶ V s))
    (down : ∀ n, K (n + 2) ⟶ K (n + 1)) (up : ∀ n, K (n + 1) ⟶ K (n + 2))
    (extEnd : ∀ r {f g : V r ⟶ V r}, (∀ n, inc n rfl ≫ f = inc n rfl ≫ g) → f = g)
    (hB : ∀ (n : ℕ) {j r s : ℤ} (h : j = r + n) (hs : r - 1 = s), inc n h ≫ B r s hs =
      (up n).f j ≫ inc (n + 1) (r := s) (by omega))
    (hd0 : ∀ {j r s : ℤ} (h : j = r + (0 : ℕ)) (hs : r + 1 = s), inc 0 h ≫ d r s hs =
      (K 1).d j (j + 1) ≫ inc 0 (r := s) (by omega))
    (hdS : ∀ (n : ℕ) {j r s : ℤ} (h : j = r + (n + 1 : ℕ)) (hs : r + 1 = s),
      inc (n + 1) h ≫ d r s hs = (-1 : ℤ) ^ (n + 1) •
        ((K (n + 2)).d j (j + 1) ≫ inc (n + 1) (r := s) (by omega)) +
        (down n).f j ≫ inc n (r := s) (by omega))
    (h0 : up 0 ≫ down 0 = 0) (hmix : ∀ n, up (n + 1) ≫ down (n + 1) + down n ≫ up n = 0)
    (r : ℤ) : B r (r - 1) rfl ≫ d (r - 1) r (by omega) +
      d r (r + 1) rfl ≫ B (r + 1) r (by omega) = 0 := by
  apply extEnd r
  intro n
  rw [comp_zero, comp_add, ← Category.assoc, hB, Category.assoc,
    hdS n _ (by omega), comp_add, comp_zsmul, ← Category.assoc (inc n _)]
  cases n with
  | zero =>
    rw [hd0 _ rfl, Category.assoc, hB, HomologicalComplex.Hom.comm_assoc]
    rw [reassoc_of% (eval_zero _ _ h0 (r + (0 : ℕ))), zero_comp, add_zero]
    simp
  | succ n =>
    rw [hdS n _ rfl, add_comp, zsmul_comp, Category.assoc, Category.assoc,
      hB, hB, HomologicalComplex.Hom.comm_assoc,
      eval_mixed _ _ _ _ (hmix n) (r + (n + 1 : ℕ))]
    rw [pow_succ (-1 : ℤ) (n + 1), mul_neg_one, neg_smul]
    abel

private lemma total_anticomm (r : ℤ) : B A r (r - 1) rfl ≫ totalD A (r - 1) r (by omega) +
    totalD A r (r + 1) rfl ≫ B A (r + 1) r (by omega) = 0 := by
  exact diagonal_anticomm (tensorPower A.X) (values A) (incl A) (totalD A) (B A)
    (boundary A) (connesBar A) (fun _ => values_ext A) (incl_B A) (incl_d_zero A) (incl_d_succ A)
    (connesBar_zero_comp_boundary A) (bar_anticomm A) r

open CochainComplex.HomComplex

private def lowerCochain {C : Type*} [Category* C] [Preadditive C] (K : CochainComplex C ℤ)
    (f : ∀ r s : ℤ, r - 1 = s → (K.X r ⟶ K.X s)) : Cochain K K (-1) :=
  Cochain.mk fun r s h => f r s (by omega)

private lemma lower_closed {C : Type*} [Category* C] [Preadditive C] (K : CochainComplex C ℤ)
    (f : ∀ r s : ℤ, r - 1 = s → (K.X r ⟶ K.X s))
    (d : ∀ r s : ℤ, r + 1 = s → (K.X r ⟶ K.X s)) (hd : ∀ r s h, K.d r s = d r s h)
    (hm : ∀ r, f r (r - 1) rfl ≫ d (r - 1) r (by omega) +
      d r (r + 1) rfl ≫ f (r + 1) r (by omega) = 0) (z : Cochain K K (-1))
    (hz : ∀ p q h, z.v p q h = f p q (by omega)) : δ (-1) 0 z = 0 := by
  apply Cochain.ext₀
  intro r
  rw [δ_v (-1) 0 (by omega) _ r r (by omega) (r - 1) (r + 1) rfl rfl,
    Int.negOnePow_zero, one_smul, Cochain.zero_v, hd (r - 1) r (by omega), hd r (r + 1) rfl,
    hz, hz, hm]

private def connesCochain : Cochain (totalComplex A) (totalComplex A) (-1) :=
  lowerCochain (totalComplex A) (B A)

private lemma of_closed {C : Type*} [Category* C] [Preadditive C] (V : ℤ → C)
    (D : ∀ r : ℤ, V r ⟶ V (r + 1)) (sq : ∀ r, D r ≫ D (r + 1) = 0)
    (f : ∀ r s : ℤ, r - 1 = s → (V r ⟶ V s)) (d : ∀ r s : ℤ, r + 1 = s → (V r ⟶ V s))
    (hd : ∀ r s h, (CochainComplex.of V D sq).d r s = d r s h)
    (hm : ∀ r, f r (r - 1) rfl ≫ d (r - 1) r (by omega) +
      d r (r + 1) rfl ≫ f (r + 1) r (by omega) = 0)
    (z : Cochain (CochainComplex.of V D sq) (CochainComplex.of V D sq) (-1))
    (hz : ∀ p q h, z.v p q h = f p q (by omega)) : δ (-1) 0 z = 0 :=
  lower_closed (CochainComplex.of V D sq) f d hd hm z hz

private lemma closed : δ (-1) 0 (connesCochain A) = 0 :=
  of_closed (values A) (D A) (D_sq A) (B A) (totalD A) (total_d A) (total_anticomm A)
    (connesCochain A) (fun _ _ _ => rfl)

private lemma square :
    (connesCochain A).comp (connesCochain A) (show (-1 : ℤ) + (-1) = -2 from rfl) = 0 := by
  apply Cochain.ext
  intro r s h
  rw [Cochain.comp_v _ _ _ r (r - 1) s (by omega) (by omega), Cochain.zero_v]
  exact total_square A r (r - 1) s rfl (by omega)

private def mixed : HochschildMixedModel A where
  total := hochschildTotalModel A
  connes := connesCochain A
  connes_eq r := by
    change B A r (r - 1) rfl ≫ 𝟙 _ = 𝟙 _ ≫ ModuleCat.ofHom (connesDifferential A r)
    simp [B]
  closed := closed A
  square := square A

end MathlibExt.Algebra.Homology.DGHochschildMixedModel

namespace WantedExt.AlgebraicGeometry.DGCyclicMixedModelsWanted

open MathlibExt.Algebra.Homology.DGCyclicBarModels
open MathlibExt.Algebra.Homology.DGCyclicMixedModels

universe u

/-- **The Hochschild mixed complex of a DG algebra.** For a commutative ring $k$ and a DG algebra
$A$ over $k$: a cochain complex $C$ whose degree-$r$ term is identified with
$\bigoplus_{n \ge 0} (A^{\otimes (n+1)})^{r+n}$, with differential $(-1)^n d$ (the internal
differential of $A^{\otimes (n+1)}$) plus the alternating sum $\sum_i (-1)^i d_i$ of the bar faces,
together with a cochain $B$ of degree $-1$ on $C$ satisfying $dB + Bd = 0$ and $B^2 = 0$, given on
the summands by Connes' operator $(1 - t)\,s\,N$, where $t = (-1)^n \tau$ is the signed cyclic
rotation, $N = 1 + t + \dots + t^n$ and $s$ inserts the unit in front
(`HochschildMixedModel A`). -/
@[nolint defsWithUnderscore]
def dg_hochschild_mixed_model (k : Type u) [CommRing k] (A : DGAlgebra k) :
  HochschildMixedModel A :=
  MathlibExt.Algebra.Homology.DGHochschildMixedModel.mixed A

end WantedExt.AlgebraicGeometry.DGCyclicMixedModelsWanted
