/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.GroupTheory.Coprod.Basic
public import Mathlib.GroupTheory.Finiteness
public import Mathlib.GroupTheory.FreeGroup.IsFreeGroup
public import Mathlib.GroupTheory.Index
import Mathlib.GroupTheory.FreeGroup.Reduce
import Mathlib.GroupTheory.SemidirectProduct
import Mathlib.Tactic.Group
import MathlibExt.GroupTheory.FreeGroup.ResiduallyFinite

/-!
# Finitely generated subgroups of free groups as free factors

Every finitely generated subgroup `H` of a free group `F` is a free factor of a subgroup `K` of
finite index. This is usually called Marshall Hall's theorem.

Let `F` be the free group on `I`. It acts on the cosets of `H` by left multiplication. A word
describes a path from each coset: its letters act one after the other, beginning with the last one.
Words for finitely many generators of `H` describe closed paths that start at the coset `H`. Let
`D` be the finite set that consists of the coset `H` and all cosets on these paths. For every
letter `i ∈ I` there is a permutation `σ i` of `D` that agrees with the action of `i` on the cosets
whenever `i` maps an element of `D` into `D` (`FreeGroup.FiniteTrace.complete`). So `F` acts on `D`
by the permutations `σ i`. The stabilizer `K` of the coset `H` under this new action has finite
index and contains `H`.

For `v ∈ D` let `s v` be a word that describes a path inside `D` from the coset `H` to `v`, and let
`s H = 1`. An edge is a pair `(i, v)` with `i ∈ I` and `v ∈ D`. It leads from `v` to `σ i v` and
defines the element `(s (σ i v))⁻¹ * i * s v` of `K`. If `i` maps `v` to `σ i v` also in the action
on the cosets, this element lies in `H`. The other edges form a set `E`. The inclusion of `H` and
the elements that the edges in `E` define give a homomorphism `ψ` from the free product of `H` and
the free group on `E` to `K`. To invert it, label every edge in `E` by its letter in the free group
on `E`, and every other edge by its element of `H`. An element of `K` describes a path that starts
and ends at the coset `H`, and the inverse of `ψ` maps it to the product of the labels on this
path, in the order of the letters of the word, so that the last edge of the path gives the first
factor.
-/

open FreeGroup (of mk)
open FreeGroup.FiniteTrace (states states_cons)
open Monoid.Coprod (inl inr)

section Labels

variable {I D P : Type*} [Group P] (σ : I → Equiv.Perm D) (l : I → D → P)

/- The letters `i` act as the permutations `σ i` of `D`, and the edge from `v` to `σ i v` has the
label `l i v`. A word describes a path from each `v`. This is the product of the labels on it, in
the order of the letters of the word. -/
private def label (w : FreeGroup I) (v : D) : P :=
  (FreeGroup.lift (fun i => (⟨fun v => l i ((σ i)⁻¹ v), σ i⟩ :
    (D → P) ⋊[mulAutArrow] Equiv.Perm D)) w).left (FreeGroup.lift σ w v)

private theorem label_of (i : I) (v : D) : label σ l (of i) v = l i v := by simp [label]

private theorem label_one (v : D) : label σ l 1 v = 1 := by simp [label]

private theorem label_mul (x y : FreeGroup I) (v : D) :
    label σ l (x * y) v = label σ l x (FreeGroup.lift σ y v) * label σ l y v := by
  let f : FreeGroup I →* (D → P) ⋊[mulAutArrow] Equiv.Perm D :=
    FreeGroup.lift fun i => ⟨fun v => l i ((σ i)⁻¹ v), σ i⟩
  have hx : (f x).right = FreeGroup.lift σ x := DFunLike.congr_fun
    (FreeGroup.ext_hom (SemidirectProduct.rightHom.comp f) _ fun i => by simp [f]) x
  change (f (x * y)).left (FreeGroup.lift σ (x * y) v) = _
  rw [map_mul f, map_mul (FreeGroup.lift σ), SemidirectProduct.mul_left, hx]
  change (f x).left _ * (f y).left ((FreeGroup.lift σ x)⁻¹ (FreeGroup.lift σ x _)) = _
  rw [← Equiv.Perm.mul_apply, inv_mul_cancel]; rfl

private theorem label_inv (x : FreeGroup I) (v : D) :
    label σ l x⁻¹ v = (label σ l x (FreeGroup.lift σ x⁻¹ v))⁻¹ := by
  rw [eq_comm, inv_eq_iff_mul_eq_one, ← label_mul, mul_inv_cancel, label_one]

/- Suppose that `ψ` maps the label of each edge to the element that the edge and `s` define. Then
it maps the label of each path to the element that the path and `s` define. -/
private theorem map_label {l : I → D → P} {ψ : P →* FreeGroup I} {s : D → FreeGroup I}
    (h : ∀ i v, ψ (l i v) = (s (σ i v))⁻¹ * of i * s v) (x : FreeGroup I) (v : D) :
    ψ (label σ l x v) = (s (FreeGroup.lift σ x v))⁻¹ * x * s v := by
  induction x using FreeGroup.induction_on generalizing v with
  | one => simp [label_one]
  | of i => rw [label_of, h, FreeGroup.lift_apply_of]
  | inv_of i ih =>
    rw [label_inv, map_inv, ih, ← Equiv.Perm.mul_apply, ← map_mul, mul_inv_cancel, map_one,
      Equiv.Perm.one_apply]
    group
  | mul x y hx hy =>
    rw [label_mul, map_mul, hx, hy, map_mul, Equiv.Perm.mul_apply]
    group

end Labels

section Walks

variable {I X : Type*} [MulAction (FreeGroup I) X] {D : Finset X}

private theorem states_tail {a : I × Bool} {w : List (I × Bool)} {v : X}
    (h : states v (a :: w) ⊆ D) : mk (a :: w) • v ∈ D ∧ states v w ⊆ D := by
  classical
  rw [states_cons] at h
  exact ⟨h (Finset.mem_insert_self ..), fun _ hy => h (Finset.mem_insert_of_mem hy)⟩

/- Every vertex on a path inside `D` is the end of a path inside `D` with the same start. -/
private theorem exists_walk {v y : X} {w : List (I × Bool)} (hw : states v w ⊆ D)
    (hy : y ∈ states v w) : ∃ u : List (I × Bool), states v u ⊆ D ∧ mk u • v = y := by
  classical
  induction w with
  | nil => exact ⟨[], hw, by simpa [← FreeGroup.one_eq_mk, eq_comm] using hy⟩
  | cons a w ih =>
    rw [states_cons] at hy
    obtain rfl | hy := Finset.mem_insert.mp hy
    · exact ⟨a :: w, hw, rfl⟩
    · exact ih (states_tail hw).2 hy

/- If the permutations `σ i` of `D` extend the action and the labels of the edges of the action lie
in a subgroup, then so do the labels of all paths inside `D`. -/
private theorem label_mem {P : Type*} [Group P] {σ : I → Equiv.Perm D}
    (hσ : ∀ (i : I) (v : D) (h : of i • v.val ∈ D), σ i v = ⟨of i • v.val, h⟩) {l : I → D → P}
    {Q : Subgroup P} (hl : ∀ (i : I) (v : D), of i • v.val ∈ D → l i v ∈ Q) (v : D)
    {w : List (I × Bool)} (hw : states v.val w ⊆ D) : label σ l (mk w) v ∈ Q := by
  induction w with
  | nil => rw [← FreeGroup.one_eq_mk, label_one]; exact Q.one_mem
  | cons a w ih =>
    obtain ⟨ha, hw⟩ := states_tail hw
    rw [show mk (a :: w) = mk [a] * mk w from rfl] at ha ⊢
    rw [mul_smul, ← FreeGroup.FiniteTrace.read D σ hσ v w hw] at ha
    rw [label_mul]
    refine Q.mul_mem ?_ (ih hw)
    generalize FreeGroup.lift σ (mk w) v = c at ha
    obtain ⟨i, _ | _⟩ := a
    · -- Traverse the edge that ends at `c` backwards.
      rw [FreeGroup.mk_eq_inv_of] at ha ⊢
      have h : σ i ⟨_, ha⟩ = c :=
        (hσ i ⟨_, ha⟩ (by simp)).trans (Subtype.ext (smul_inv_smul (of i) c.val))
      rw [label_inv, show FreeGroup.lift σ (of i)⁻¹ c = ⟨_, ha⟩ by
        rw [map_inv, Equiv.Perm.inv_eq_iff_eq]; simpa using h.symm, label_of]
      exact Q.inv_mem (hl _ _ (by simp))
    · rw [FreeGroup.mk_eq_of] at ha ⊢
      rw [label_of]
      exact hl _ _ ha

end Walks

universe u

/- For a finitely generated subgroup `H` of a free group there is a homomorphism `j` from a free
group such that the homomorphism from the free product given by the inclusion of `H` and `j` is
injective, with image of finite index. -/
private theorem exists_complement {I : Type u} (H : Subgroup (FreeGroup I)) [Group.FG H] :
    ∃ (E : Type u) (j : FreeGroup E →* FreeGroup I),
      Function.Injective (Monoid.Coprod.lift H.subtype j) ∧
        (Monoid.Coprod.lift H.subtype j).range.FiniteIndex := by
  classical
  let : DecidableEq (FreeGroup I ⧸ H) := Classical.typeDecidableEq _
  -- The cosets on the paths of finitely many generators of `H`.
  obtain ⟨S, hS⟩ := Group.exists_of_isMulFG H
  let o : FreeGroup I ⧸ H := ((1 : FreeGroup I) : FreeGroup I ⧸ H)
  have ho (x : FreeGroup I) : x • o = (x : FreeGroup I ⧸ H) :=
    congrArg ((↑) : FreeGroup I → FreeGroup I ⧸ H) (mul_one x)
  let D := insert o (S.biUnion fun g => states o g.val.toWord)
  let t : D := ⟨o, Finset.mem_insert_self ..⟩
  have hSD {g : H} (hg : g ∈ S) : states o g.val.toWord ⊆ D := fun v hv =>
    Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr ⟨g, hg, hv⟩)
  obtain ⟨σ, hσ⟩ := FreeGroup.FiniteTrace.complete (X := I) D
  let ρ := FreeGroup.lift σ
  -- A path inside `D` from the coset `H` to each vertex.
  have hu (v : D) : ∃ u : List (I × Bool), (v = t → u = []) ∧ states o u ⊆ D ∧ mk u • o = v := by
    by_cases hv : v = t
    · exact ⟨[], fun _ => rfl, by simp [D], by rw [hv, ← FreeGroup.one_eq_mk, one_smul]⟩
    obtain h | h := Finset.mem_insert.mp v.property
    · exact (hv (Subtype.ext h)).elim
    obtain ⟨g, hg, h⟩ := Finset.mem_biUnion.mp h
    exact (exists_walk (hSD hg) h).imp fun u hu => ⟨fun h => (hv h).elim, hu⟩
  choose u hut huD huo using hu
  let s (v : D) := mk (u v)
  have hst : s t = 1 := by simp [s, hut, ← FreeGroup.one_eq_mk]
  have hs (v : D) : ρ (s v) t = v :=
    Subtype.ext ((FreeGroup.FiniteTrace.read D σ hσ t _ (huD v)).trans (huo v))
  have hs' (v : D) : ρ (s v)⁻¹ v = t := by rw [map_inv, Equiv.Perm.inv_eq_iff_eq, hs]
  have hρ (i : I) : ρ (of i) = σ i := FreeGroup.lift_apply_of
  -- The element that an edge defines. It lies in `H` if the edge comes from the action on cosets.
  let k (i : I) (v : D) := (s (σ i v))⁻¹ * of i * s v
  have hk (i : I) (v : D) (h : of i • v.val ∈ D) : k i v ∈ H := by
    have h1 : (s (σ i v) : FreeGroup I ⧸ H) = ((of i * s v : FreeGroup I) : FreeGroup I ⧸ H) := by
      rw [← ho, ← ho, mul_smul, huo, huo, hσ i v h]
    rw [show k i v = (s (σ i v))⁻¹ * (of i * s v) from mul_assoc ..]
    exact QuotientGroup.eq.mp h1
  -- The other edges give free generators of the complement.
  let E := {e : I × D // of e.1 • e.2.val ∉ D}
  let j : FreeGroup E →* FreeGroup I := FreeGroup.lift fun e => k e.val.1 e.val.2
  let ψ := Monoid.Coprod.lift H.subtype j
  let l (i : I) (v : D) : Monoid.Coprod H (FreeGroup E) :=
    if h : of i • v.val ∈ D then inl ⟨k i v, hk i v h⟩ else inr (of ⟨(i, v), h⟩)
  let A := label σ l
  have hAo (i : I) (v : D) : A (of i) v = l i v := label_of ..
  have hAm (x y : FreeGroup I) (v : D) : A (x * y) v = A x (ρ y v) * A y v := label_mul ..
  have hAi (x : FreeGroup I) (v : D) : A x⁻¹ v = (A x (ρ x⁻¹ v))⁻¹ := label_inv ..
  have hψ (x : FreeGroup I) (v : D) : ψ (A x v) = (s (ρ x v))⁻¹ * x * s v :=
    map_label σ (fun i v => by by_cases h : of i • v.val ∈ D <;> simp [l, h, ψ, j, k]) x v
  -- The labels of a path inside `D` that starts at the coset `H` multiply to an element of `H`.
  have hA {w : List (I × Bool)} (hw : states o w ⊆ D) :
      ∃ h : H, h.val = (s (ρ (mk w) t))⁻¹ * mk w ∧ A (mk w) t = inl h := by
    obtain ⟨h, hh⟩ := label_mem hσ (l := l) (Q := (inl : H →* _).range)
      (fun i v h => ⟨⟨k i v, hk i v h⟩, by simp [l, h]⟩) t hw
    have e := (congrArg ψ hh).trans (hψ _ t)
    rw [hst, mul_one] at e
    exact ⟨h, (Monoid.Coprod.lift_apply_inl ..).symm.trans e, hh.symm⟩
  have hsA (v : D) : A (s v) t = 1 := by
    obtain ⟨h, hh, he⟩ := hA (huD v)
    rw [show ρ (mk (u v)) t = v from hs v, inv_mul_cancel] at hh
    rw [he, show h = 1 from Subtype.ext hh, map_one]
  have hSA (g : H) (hg : g ∈ S) : ρ g.val t = t ∧ A g.val t = inl g := by
    have h : ρ g.val t = t := Subtype.ext (by
      have h := FreeGroup.FiniteTrace.read D σ hσ t _ (hSD hg)
      rw [FreeGroup.mk_toWord] at h
      rw [h, ho, QuotientGroup.eq, mul_one]; exact H.inv_mem g.property)
    obtain ⟨g', hg', he⟩ := hA (hSD hg)
    rw [FreeGroup.mk_toWord] at hg' he
    rw [h, hst, inv_one, one_mul] at hg'
    exact ⟨h, he.trans (congrArg inl (Subtype.ext hg'))⟩
  -- On the stabilizer of the coset `H`, the product of the labels is inverse to `ψ`.
  let K := (MulAction.stabilizer (Equiv.Perm D) t).comap ρ
  let φ : K →* Monoid.Coprod H (FreeGroup E) := MonoidHom.mk' (fun x => A x t) fun x y => by
    rw [Subgroup.coe_mul, hAm, show ρ y.val t = t from y.property]
  have hK : ψ.range ≤ K := by
    rw [Monoid.Coprod.range_lift, Subgroup.range_subtype, sup_le_iff]
    constructor
    · have h : (⊤ : Subgroup H) ≤ K.comap H.subtype := by
        rw [← hS, Subgroup.closure_le]
        exact fun g hg => (hSA g hg).1
      exact fun g hg => h (show (⟨g, hg⟩ : H) ∈ ⊤ from trivial)
    · refine FreeGroup.range_lift_le (Set.range_subset_iff.mpr fun e => ?_)
      change ρ ((s (σ e.val.1 e.val.2))⁻¹ * of e.val.1 * s e.val.2) t = t
      rw [map_mul, map_mul, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, hs, hρ, hs']
  have hφ : φ.comp (ψ.codRestrict K fun x => hK ⟨x, rfl⟩) = MonoidHom.id _ := by
    apply Monoid.Coprod.hom_ext
    · exact MonoidHom.eq_of_eqOn_dense hS fun g hg => (hSA g hg).2
    · refine FreeGroup.ext_hom _ _ fun e => ?_
      change A (j (of e)) t = inr (of e)
      rw [show j (of e) = (s (σ e.val.1 e.val.2))⁻¹ * (of e.val.1 * s e.val.2) by
        simp [j, k, mul_assoc], hAm, hAm, map_mul, Equiv.Perm.mul_apply, hs, hρ, hAi, hs', hsA,
        hsA, hAo, inv_one, one_mul, mul_one]
      exact dite_eq_right e.property
  refine ⟨E, j, fun x y h => ?_, ?_⟩
  · exact (show Function.LeftInverse φ (ψ.codRestrict K _) from DFunLike.congr_fun hφ).injective
      (Subtype.ext h)
  · have : K.FiniteIndex := Subgroup.finiteIndex_of_le (ρ.ker_le_comap _)
    refine Subgroup.finiteIndex_of_le (H := K) fun x hx => ⟨A x t, (hψ x t).trans ?_⟩
    rw [show ρ x t = t from hx, hst]; simp

/-- **Finitely generated subgroups of free groups are free factors of subgroups of finite index.**
Let $F$ be a free group, whose rank may be infinite, and let $H$ be a finitely generated subgroup
of $F$. Then there are a subgroup $K$ of finite index in $F$ that contains $H$ and a subgroup $L$
of $K$ such that the inclusions of $H$ and $L$ in $K$ induce an isomorphism $H * L \to K$ from the
free product.

First proof: M. Hall, Jr., Coset representations in free groups, Trans. Amer. Math. Soc. 67 (1949)
(not read; unverified). This formalization makes no claim of independence or priority. -/
public theorem IsFreeGroup.exists_finiteIndex_bijective_lift {F : Type*} [Group F] [IsFreeGroup F]
    {H : Subgroup F} (hH : H.FG) :
    ∃ K L : Subgroup F, K.FiniteIndex ∧ ∃ (hHK : H ≤ K) (hLK : L ≤ K), Function.Bijective
      (Monoid.Coprod.lift (Subgroup.inclusion hHK) (Subgroup.inclusion hLK)) := by
  let e := IsFreeGroup.toFreeGroup F
  have : Group.FG H := (Group.fg_iff_subgroup_fg H).mpr hH
  have : Group.FG (H.map e.toMonoidHom) :=
    Group.fg_of_surjective (e.toMonoidHom.subgroupMap_surjective H)
  obtain ⟨E, j, hj, hf⟩ := exists_complement (H.map e.toMonoidHom)
  let i := e.symm.toMonoidHom.comp j
  have hi : Function.Injective i :=
    e.symm.injective.comp (hj.comp Monoid.Coprod.inr_injective)
  let ψ := Monoid.Coprod.lift H.subtype i.range.subtype
  let r := (e.subgroupMap H).coprodCongr (MonoidHom.ofInjective hi).symm
  have hψ : e.toMonoidHom.comp ψ =
      (Monoid.Coprod.lift (H.map e.toMonoidHom).subtype j).comp r.toMonoidHom :=
    Monoid.Coprod.hom_ext rfl (MonoidHom.ext fun x =>
      (congrArg e (MonoidHom.apply_ofInjective_symm hi x)).symm.trans (e.apply_symm_apply _))
  refine ⟨ψ.range, i.range, ?_, fun h hh => ⟨inl ⟨h, hh⟩, rfl⟩, fun l hl => ⟨inr ⟨l, hl⟩, rfl⟩, ?_⟩
  · refine Subgroup.finiteIndex_of_le
      (H := (Monoid.Coprod.lift (H.map e.toMonoidHom).subtype j).range.comap e.toMonoidHom) ?_
    rintro x ⟨y, hy⟩
    refine ⟨r.symm y, e.injective ((DFunLike.congr_fun hψ _).trans ?_)⟩
    exact (congrArg _ (r.apply_symm_apply y)).trans hy
  · rw [show Monoid.Coprod.lift _ _ = ψ.rangeRestrict from Monoid.Coprod.hom_ext rfl rfl]
    refine ⟨ψ.rangeRestrict_injective_iff.mpr ?_, ψ.rangeRestrict_surjective⟩
    have h : Function.Injective (e.toMonoidHom.comp ψ) := hψ ▸ hj.comp r.injective
    exact Function.Injective.of_comp (f := e) h
