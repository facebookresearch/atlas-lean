/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicGeometry.CurveFrameBoundary
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Submodule
public import Mathlib.CategoryTheory.Preadditive.Biproducts

/-!
# Comparing line bundles by a common subsheaf

On a punctured chart a change of frame is a unit. Clearing denominators
and stabilizing annihilators gives two multiples of frames whose span in
the direct sum projects injectively to each summand. The span need not be
locally free.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry TopologicalSpace
open AlgebraicGeometry.Scheme.Modules

namespace MathlibExt.AlgebraicGeometry.CurveFrameBoundary

universe u

section Algebra

variable {R B : Type u} [CommRing R] [CommRing B] [Algebra R B]

private lemma stabilize [IsNoetherianRing R] (s : R) :
    ∃ N : ℕ, ∀ n : ℕ, ∀ r : R, s ^ (N + n) * r = 0 → s ^ N * r = 0 := by
  let v : ℕ →o Submodule R R := {
    toFun := fun n ↦ LinearMap.ker (LinearMap.mulLeft R (s ^ n))
    monotone' := by
      intro i j hij x hx
      change s ^ i * x = 0 at hx
      change s ^ j * x = 0
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hij
      rw [pow_add, mul_right_comm, hx, zero_mul] }
  obtain ⟨N, h⟩ := monotone_stabilizes_iff_noetherian.mpr (inferInstance : IsNoetherian R R) v
  refine ⟨N, fun n r hr ↦ ?_⟩
  change r ∈ v N
  rw [h (N + n) (by omega)]
  exact hr

private lemma clear [IsNoetherianRing R] (s : R) [IsLocalization.Away s B] (u : Bˣ) :
    ∃ c e : R, (∃ n : ℕ, c ∣ s ^ n) ∧ (∃ n : ℕ, e ∣ s ^ n) ∧
      (∀ r : R, c * r = 0 ↔ e * r = 0) ∧
      algebraMap R B e = algebraMap R B c * u := by
  obtain ⟨m, a, ha⟩ := IsLocalization.Away.surj s (u : B)
  obtain ⟨j, b, hb⟩ := IsLocalization.Away.surj s (↑(u⁻¹) : B)
  have h : algebraMap R B (a * b) = algebraMap R B (s ^ (m + j)) := by
    rw [map_mul, ← ha, ← hb, pow_add, map_mul]
    simp only [map_pow]
    rw [mul_mul_mul_comm, Units.mul_inv, one_mul]
  obtain ⟨⟨_, l, rfl⟩, hl⟩ := (IsLocalization.eq_iff_exists (Submonoid.powers s) B).mp h
  change s ^ l * (a * b) = s ^ l * s ^ (m + j) at hl
  let n := l + (m + j)
  have hab : a * (s ^ l * b) = s ^ n := by unfold n; rw [pow_add, ← hl]; ring
  obtain ⟨N, hN⟩ := stabilize s
  refine ⟨s ^ (N + m), s ^ N * a, ⟨_, dvd_refl _⟩,
    ⟨N + n, s ^ l * b, by rw [pow_add, mul_assoc, hab]⟩, ?_, ?_⟩
  · intro r
    constructor
    · intro hr
      rw [mul_right_comm, hN m r hr, zero_mul]
    · intro hr
      have he : s ^ (N + n) * r = 0 := by
        rw [pow_add, ← hab, ← mul_assoc, mul_right_comm _ (s ^ l * b), hr, zero_mul]
      rw [pow_add, mul_right_comm, hN n r he, zero_mul]
  · rw [map_mul, ← ha, pow_add, map_mul, map_pow, map_pow]
    ring

private lemma local_zero (g : R) [IsLocalization.Away g B] {c e : R}
    (h : ∀ r : R, c * r = 0 → e * r = 0) (y : B)
    (hy : algebraMap R B c * y = 0) : algebraMap R B e * y = 0 := by
  obtain ⟨n, b, hb⟩ := IsLocalization.Away.surj g y
  have hc : algebraMap R B (c * b) = algebraMap R B 0 := by
    rw [map_mul, ← hb, ← mul_assoc, hy, zero_mul, map_zero]
  obtain ⟨a, ha⟩ := (IsLocalization.eq_iff_exists (Submonoid.powers g) B).mp hc
  rw [mul_zero, mul_left_comm] at ha
  have he := congrArg (algebraMap R B) (h _ ha)
  rw [map_mul, map_mul, ← hb, map_zero, mul_left_comm, ← mul_assoc (algebraMap R B e)] at he
  have hu := IsLocalization.map_units B a
  have hv := (IsLocalization.map_units B (⟨g, Submonoid.mem_powers g⟩ : Submonoid.powers g)).pow n
  exact hv.mul_left_eq_zero.mp (hu.mul_right_eq_zero.mp he)

end Algebra

variable {X : Scheme.{u}} {L M P : X.Modules} {U V W : X.Opens}

/-- Restriction of a module section along an inclusion of opens. -/
abbrev res (M : X.Modules) (h : V ≤ U) (a : Γ(M, U)) : Γ(M, V) :=
  M.presheaf.map (homOfLE h).op a

/-- Restrictions compose by `PresheafOfModules.map_comp_apply`. -/
lemma res_res (M : X.Modules) (h : V ≤ U) (k : W ≤ V) (a : Γ(M, U)) :
    res M k (res M h a) = res M (k.trans h) a :=
  (M.val.map_comp_apply (homOfLE h).op (homOfLE k).op a).symm

/-- A morphism commutes with restriction by `CategoryTheory.NatTrans.naturality_apply`. -/
lemma res_app (φ : L ⟶ M) (h : V ≤ U) (a : Γ(L, U)) :
    res M h (φ.app U a) = φ.app V (res L h a) :=
  (NatTrans.naturality_apply φ.mapPresheaf (homOfLE h).op a).symm

/-- Restriction respects scalar multiplication by `AlgebraicGeometry.Scheme.Modules.map_smul`. -/
lemma res_smul (M : X.Modules) (h : V ≤ U) (r : Γ(X, U)) (a : Γ(M, U)) :
    res M h (r • a) = X.presheaf.map (homOfLE h).op r • res M h a :=
  M.map_smul (homOfLE h) r a

/-- The zero section restricts to zero by `map_zero`. -/
lemma res_zero (P : X.Modules) (i : V ≤ W) : res P i 0 = 0 := map_zero _

private lemma res_self (M : X.Modules) (a : Γ(M, U)) : res M le_rfl a = a := by
  change M.presheaf.map (𝟙 (op U)) a = a
  simp

private lemma frame_unit {a b : Γ(L, V)} (ha : IsFrameOn a V) (hb : IsFrameOn b V) :
    ∃ u : Γ(X, V)ˣ, a = (u : Γ(X, V)) • b := by
  have bij (t : Γ(L, V)) (ht : IsFrameOn t V) :
      Function.Bijective (fun g : Γ(X, V) ↦ g • t) := by
    have h := ht.bijective le_rfl le_rfl
    change Function.Bijective (fun g : Γ(X, V) ↦ g • res L le_rfl t) at h
    rwa [res_self] at h
  obtain ⟨u, hu⟩ := (bij b hb).surjective a
  obtain ⟨v, hv⟩ := (bij a ha).surjective b
  dsimp only at hu hv
  have huv : u * v = 1 := (bij a ha).injective (by
    rw [mul_smul, hv, hu, one_smul])
  exact ⟨⟨u, v, huv, (mul_comm _ _).trans huv⟩, hu.symm⟩

/-- The omitted points, indexing the affine charts. -/
abbrev Cover.Point (D : Cover X) := ↥((D.U : Set X)ᶜ)

lemma Cover.inside (D : Cover X) (x : D.Point) : X.basicOpen (D.s x) ≤ D.U := by
  rw [D.basic]
  exact inf_le_right

/-- Given frames on the common open and at a boundary point of a locally
Noetherian scheme, there are two multipliers with equal annihilators. They
divide powers of the local equation and match the frames on the puncture. -/
theorem exists_multipliers [IsLocallyNoetherian X] (D : Cover X) (x : D.Point)
    {a : Γ(L, D.U)} {b : Γ(L, D.V x)} (ha : IsFrameOn a D.U) (hb : IsFrameOn b (D.V x)) :
    ∃ c e : Γ(X, D.V x), (∃ n : ℕ, c ∣ D.s x ^ n) ∧ (∃ n : ℕ, e ∣ D.s x ^ n) ∧
      (∀ r, c * r = 0 ↔ e * r = 0) ∧
      X.presheaf.map (homOfLE (X.basicOpen_le (D.s x))).op c • res L (D.inside x) a =
        res L (X.basicOpen_le (D.s x)) (e • b) := by
  have h := D.inside x
  have k := X.basicOpen_le (D.s x)
  obtain ⟨u, hu⟩ := frame_unit ((ha.map (homOfLE h)).mono h) ((hb.map (homOfLE k)).mono k)
  have : IsNoetherianRing Γ(X, D.V x) :=
    IsLocallyNoetherian.component_noetherian ⟨_, D.affine x⟩
  have := (D.affine x).isLocalization_basicOpen (D.s x)
  obtain ⟨c, e, hc, he, hr, hec⟩ := clear (D.s x) u
  refine ⟨c, e, hc, he, hr, ?_⟩
  change X.presheaf.map (homOfLE k).op e = X.presheaf.map (homOfLE k).op c * u at hec
  change res L h a = (u : Γ(X, X.basicOpen (D.s x))) • res L k b at hu
  rw [res_smul, hec, hu, mul_smul]

section Span

-- Choose a generator at each point, allowing the domain to depend on the point.
private def Near (x : X) (t : Γ(P, U)) (z : Γ(P, W)) : Prop :=
  ∃ (V : X.Opens) (h : V ≤ W) (k : V ≤ U), x ∈ V ∧
    ∃ r : Γ(X, V), res P h z = r • res P k t

private lemma Near.smaller {x : X} {t : Γ(P, U)} {z : Γ(P, W)}
    (hz : Near x t z) (h : V ≤ W) (hx : x ∈ V) : Near x t (res P h z) := by
  obtain ⟨O, i, j, ho, r, hr⟩ := hz
  have l : V ⊓ O ≤ O := inf_le_right
  refine ⟨V ⊓ O, inf_le_left, l.trans j, ⟨hx, ho⟩, X.presheaf.map (homOfLE l).op r, ?_⟩
  rw [res_res, ← res_res P i l, hr, res_smul, res_res]

variable (G : X → (V : X.Opens) → Γ(P, V) → Prop)

private def spanSections (W : X.Opens) : Submodule Γ(X, W) Γ(P, W) where
  carrier := {z | ∀ x ∈ W, ∀ V t, x ∈ V → G x V t → Near x t z}
  zero_mem' := by
    intro x hx V t hxV hg
    refine ⟨W ⊓ V, inf_le_left, inf_le_right, ⟨hx, hxV⟩, 0, ?_⟩
    rw [zero_smul]; exact map_zero _
  add_mem' := by
    intro a b ha hb x hx V t hxV hg
    obtain ⟨A, i, j, hA, r, hr⟩ := ha x hx V t hxV hg
    obtain ⟨B, k, l, hB, s, hs⟩ := hb x hx V t hxV hg
    have p : A ⊓ B ≤ A := inf_le_left
    have q : A ⊓ B ≤ B := inf_le_right
    refine ⟨A ⊓ B, p.trans i, p.trans j, ⟨hA, hB⟩,
      X.presheaf.map (homOfLE p).op r + X.presheaf.map (homOfLE q).op s, ?_⟩
    rw [show res P (p.trans i) (a + b) = res P (p.trans i) a + res P (p.trans i) b from
      map_add _ _ _]
    change res P (p.trans i) a + res P (q.trans k) b = _
    rw [← res_res P i p, ← res_res P k q, hr, hs, res_smul, res_smul, res_res,
      res_res, add_smul]
  smul_mem' := by
    intro r a ha x hx V t hxV hg
    obtain ⟨A, i, j, hA, s, hs⟩ := ha x hx V t hxV hg
    exact ⟨A, i, j, hA, X.presheaf.map (homOfLE i).op r * s, by rw [res_smul, hs, mul_smul]⟩

private def spanSheaf : SheafOfModules.Submodule (R := X.ringCatSheaf) P where
  obj W := spanSections G W.unop
  map := by
    intro W V i a ha
    change res P i.unop.le a ∈ spanSections G V.unop
    exact fun x hx U t hxU ht ↦ (ha x (i.unop.le hx) U t hxU ht).smaller i.unop.le hx
  isSheaf := by
    intro W a ha x hx V t hxV ht
    obtain ⟨O, i, hi, ho⟩ := ha x hx
    change res P i.le a ∈ spanSections G O at hi
    obtain ⟨Y, k, l, hy, r, hr⟩ := hi x ho V t hxV ht
    exact ⟨Y, k.trans i.le, l, hy, r, (res_res P i.le k a).symm.trans hr⟩

end Span

/-- Sections that agree near each point are equal by `TopCat.Presheaf.IsSheaf.section_ext`. -/
lemma ext_of_local {a b : Γ(P, W)}
    (h : ∀ x ∈ W, ∃ (V : X.Opens) (i : V ≤ W), x ∈ V ∧ res P i a = res P i b) :
    a = b :=
  TopCat.Presheaf.IsSheaf.section_ext (F := P.presheaf) (U := Opposite.op W) P.isSheaf h

private def pair (a : Γ(L, U)) (b : Γ(M, U)) : Γ(L ⊞ M, U) :=
  (biprod.inl : L ⟶ L ⊞ M).app U a + (biprod.inr : M ⟶ L ⊞ M).app U b

private lemma fst_pair (a : Γ(L, U)) (b : Γ(M, U)) :
    (biprod.fst : L ⊞ M ⟶ L).app U (pair a b) = a := by
  simp [pair, ← CategoryTheory.comp_apply, ← Hom.comp_app]

private lemma snd_pair (a : Γ(L, U)) (b : Γ(M, U)) :
    (biprod.snd : L ⊞ M ⟶ M).app U (pair a b) = b := by
  simp [pair, ← CategoryTheory.comp_apply, ← Hom.comp_app]

private lemma pair_ext {a b : Γ(L ⊞ M, W)}
    (h : (biprod.fst : L ⊞ M ⟶ L).app W a = (biprod.fst : L ⊞ M ⟶ L).app W b)
    (h' : (biprod.snd : L ⊞ M ⟶ M).app W a = (biprod.snd : L ⊞ M ⟶ M).app W b) :
    a = b := by
  have he (z : Γ(L ⊞ M, W)) : pair ((biprod.fst : L ⊞ M ⟶ L).app W z)
      ((biprod.snd : L ⊞ M ⟶ M).app W z) = z := by
    unfold pair
    rw [← CategoryTheory.comp_apply, ← CategoryTheory.comp_apply, ← Hom.comp_app,
      ← Hom.comp_app, ← AddCommGrpCat.hom_add_apply, ← Hom.add_app, biprod.total]
    rfl
  exact (he a).symm.trans (by rw [h, h', he])

private lemma frame_mul_zero {a : Γ(L, U)} (ha : IsFrameOn a U) (i : W ≤ U)
    (t : Γ(X, U)) (r : Γ(X, W)) :
    r • res L i (t • a) = 0 ↔ X.presheaf.map (homOfLE i).op t * r = 0 := by
  rw [res_smul, ← mul_smul, mul_comm]
  exact ha.smul_eq_zero_iff i i _

private lemma transfer_zero (hU : IsAffineOpen U) {a : Γ(L, U)} {b : Γ(M, U)}
    (ha : IsFrameOn a U) (hb : IsFrameOn b U) {c e : Γ(X, U)}
    (h : ∀ r, c * r = 0 → e * r = 0) (i : W ≤ U) (r : Γ(X, W))
    (hr : r • res L i (c • a) = 0) : r • res M i (e • b) = 0 := by
  apply ext_of_local
  intro x hx
  obtain ⟨g, k, hxg⟩ := hU.exists_basicOpen_le (V := W) ⟨x, hx⟩ (i hx)
  refine ⟨_, k, hxg, ?_⟩
  have h' := congrArg (res L k) hr
  rw [res_smul, res_res, res_zero, frame_mul_zero ha] at h'
  rw [res_smul, res_res, res_zero, frame_mul_zero hb]
  have := hU.isLocalization_basicOpen g
  exact local_zero g h (X.presheaf.map (homOfLE k).op r) h'

section Graph

variable (D : Cover X) (a : Γ(P, D.U)) (b : ∀ x, Γ(P, D.V x))

private inductive Generator : X → (V : X.Opens) → Γ(P, V) → Prop
  | main (x : X) (hx : x ∈ D.U) : Generator x D.U a
  | chart (x : D.Point) : Generator x.val (D.V x) (b x)

private abbrev graphObj : X.Modules :=
  (spanSheaf (Generator D a b)).toSheafOfModules

private abbrev incl : graphObj D a b ⟶ P :=
  (spanSheaf (Generator D a b)).ι

private lemma graph_mono (p : P ⟶ L)
    (ha : IsFrameOn (p.app D.U a) D.U)
    (hb : ∀ (x : D.Point) (W : X.Opens) (i : W ≤ D.V x) (r : Γ(X, W)),
      r • res L i (p.app (D.V x) (b x)) = 0 → r • res P i (b x) = 0) :
    Mono (incl D a b ≫ p) := by
  have hz (V : X.Opens) (z : Γ(graphObj D a b, V))
      (h : (incl D a b ≫ p).app V z = 0) : z = 0 := by
    let y := (incl D a b).app V z
    have hy : y ∈ spanSections (Generator D a b) V := z.property
    have hp : p.app V y = 0 := h
    have aux (x : X) (hx : x ∈ V) (U : X.Opens) (hu : x ∈ U) (t : Γ(P, U))
        (ht : Generator D a b x U t)
        (ht' : ∀ W (i : W ≤ U) (r : Γ(X, W)),
          r • res L i (p.app U t) = 0 → r • res P i t = 0) :
        ∃ (W : X.Opens) (i : W ≤ V), x ∈ W ∧ res P i y = res P i 0 := by
      obtain ⟨W, i, j, hw, r, hr⟩ := hy x hx U t hu ht
      refine ⟨W, i, hw, ?_⟩
      rw [res_zero, hr]
      apply ht' W j r
      rw [res_app, ← Hom.app_smul, ← hr, ← res_app, hp, res_zero]
    suffices y = 0 from Subtype.ext this
    apply ext_of_local
    intro x hx
    by_cases hu : x ∈ D.U
    · refine aux x hx D.U hu a (.main x hu) ?_
      intro W i r hr
      rw [(ha.smul_eq_zero_iff i i r).mp hr, zero_smul]
    · let t : D.Point := ⟨x, hu⟩
      exact aux x hx _ (D.mem t) _ (.chart t) (hb t)
  constructor
  intro Z f g h
  apply Scheme.Modules.hom_ext
  intro V
  ext z
  apply sub_eq_zero.mp
  apply hz V
  rw [map_sub, sub_eq_zero, ← CategoryTheory.comp_apply, ← CategoryTheory.comp_apply,
    ← Hom.comp_app, ← Hom.comp_app, h]

end Graph

/-- A subsheaf equal to the ambient line on the common open, generated at
each boundary point by a specified multiple of a frame on its chart. -/
structure Modification (D : Cover X) {K : X.Modules} (i : K ⟶ L)
    (t : ∀ x, Γ(X, D.V x)) (v : ∀ x, Γ(L, D.V x)) : Prop where
  mono : Mono i
  surj : ∀ W ≤ D.U, Function.Surjective (i.app W)
  frame : ∀ x, IsFrameOn (v x) (D.V x)
  lift : ∀ x, ∃ z, i.app (D.V x) z = t x • v x
  local_dvd : ∀ (x : D.Point) (W : X.Opens), x.val ∈ W → ∀ z : Γ(K, W),
    ∃ (V : X.Opens) (h : V ≤ W) (k : V ≤ D.V x), x.val ∈ V ∧
      ∃ r : Γ(X, V), res L h (i.app W z) = r • res L k (t x • v x)

private lemma graph_modification (D : Cover X) (a : Γ(P, D.U)) (b : ∀ x, Γ(P, D.V x))
    (compat : ∀ x, ∃ z : Γ(X, X.basicOpen (D.s x)),
      res P (X.basicOpen_le (D.s x)) (b x) = z • res P (D.inside x) a)
    (p : P ⟶ L) (ha : IsFrameOn (p.app D.U a) D.U)
    (t : ∀ x, Γ(X, D.V x)) (v : ∀ x, Γ(L, D.V x)) (hv : ∀ x, IsFrameOn (v x) (D.V x))
    (he : ∀ x, p.app (D.V x) (b x) = t x • v x)
    (hb : ∀ (x : D.Point) (W : X.Opens) (i : W ≤ D.V x) (r : Γ(X, W)),
      r • res L i (p.app (D.V x) (b x)) = 0 → r • res P i (b x) = 0) :
    Modification D (incl D a b ≫ p) t v where
  mono := graph_mono D a b p ha hb
  frame := hv
  surj W h := by
    intro y
    obtain ⟨r, hr⟩ := (ha.bijective h h).surjective y
    have hm : a ∈ spanSections (Generator D a b) D.U := by
      intro x hx V s _ hs
      cases hs with
      | main => exact ⟨_, le_rfl, le_rfl, hx, 1, (one_smul _ _).symm⟩
      | chart x => exact (x.property hx).elim
    let z : Γ(graphObj D a b, D.U) := ⟨a, hm⟩
    refine ⟨r • res _ h z, ?_⟩
    rw [Hom.app_smul, ← res_app]
    exact hr
  lift x := by
    have hm : b x ∈ spanSections (Generator D a b) (D.V x) := by
      intro y hy V s _ hs
      cases hs with
      | main y hu =>
        obtain ⟨z, hz⟩ := compat x
        refine ⟨_, X.basicOpen_le _, D.inside x, ?_, z, hz⟩
        rw [D.basic]
        exact ⟨hy, hu⟩
      | chart w =>
        obtain rfl : w = x := Subtype.ext (D.isolate x w.val hy w.property)
        exact ⟨_, le_rfl, le_rfl, hy, 1, (one_smul _ _).symm⟩
    exact ⟨⟨b x, hm⟩, he x⟩
  local_dvd x W hx z := by
    have hz : (incl D a b).app W z ∈ spanSections (Generator D a b) W := z.property
    obtain ⟨V, h, k, hy, r, hr⟩ := hz _ hx _ _ (D.mem x) (.chart x)
    refine ⟨V, h, k, hy, r, ?_⟩
    change res L h (p.app W ((incl D a b).app W z)) = _
    rw [res_app, hr, Hom.app_smul, ← res_app, he]

/-- Two systems of frames admitting matching modifications on each puncture,
with the local multipliers having equal annihilators, have a common subsheaf
realizing both modifications. -/
theorem common_subsheaf (D : Cover X) {a : Γ(L, D.U)} {b : Γ(M, D.U)}
    (ha : IsFrameOn a D.U) (hb : IsFrameOn b D.U)
    {v : ∀ x, Γ(L, D.V x)} {w : ∀ x, Γ(M, D.V x)}
    (hv : ∀ x, IsFrameOn (v x) (D.V x)) (hw : ∀ x, IsFrameOn (w x) (D.V x))
    {c e : ∀ x, Γ(X, D.V x)} (he : ∀ x r, c x * r = 0 ↔ e x * r = 0)
    (h : ∀ x, ∃ z : Γ(X, X.basicOpen (D.s x)),
      res L (X.basicOpen_le (D.s x)) (c x • v x) = z • res L (D.inside x) a ∧
      res M (X.basicOpen_le (D.s x)) (e x • w x) = z • res M (D.inside x) b) :
    ∃ (K : X.Modules) (i : K ⟶ L) (j : K ⟶ M), Modification D i c v ∧ Modification D j e w := by
  let A := pair a b
  let B := fun x ↦ pair (c x • v x) (e x • w x)
  let p : L ⊞ M ⟶ L := biprod.fst
  let q : L ⊞ M ⟶ M := biprod.snd
  have hp (x) : p.app (D.V x) (B x) = c x • v x := fst_pair _ _
  have hq (x) : q.app (D.V x) (B x) = e x • w x := snd_pair _ _
  have compat (x) : ∃ z : Γ(X, X.basicOpen (D.s x)),
      res _ (X.basicOpen_le (D.s x)) (B x) = z • res _ (D.inside x) A := by
    obtain ⟨z, hl, hr⟩ := h x
    refine ⟨z, pair_ext ?_ ?_⟩
    · rw [← res_app, Hom.app_smul, ← res_app, fst_pair, fst_pair]
      exact hl
    · rw [← res_app, Hom.app_smul, ← res_app, snd_pair, snd_pair]
      exact hr
  have hpa : IsFrameOn (p.app D.U A) D.U := by rw [show p.app D.U A = a from fst_pair _ _]; exact ha
  have hqb : IsFrameOn (q.app D.U A) D.U := by rw [show q.app D.U A = b from snd_pair _ _]; exact hb
  refine ⟨_, _, _, graph_modification D A B compat p hpa c v hv hp ?_,
    graph_modification D A B compat q hqb e w hw hq ?_⟩
  · intro x W i r hr
    rw [hp] at hr
    apply pair_ext
    · rw [Hom.app_smul, ← res_app, fst_pair, hr, map_zero]
    · rw [Hom.app_smul, ← res_app, snd_pair, map_zero]
      exact transfer_zero (D.affine x) (hv x) (hw x) (fun r ↦ (he x r).mp) i r hr
  · intro x W i r hr
    rw [hq] at hr
    apply pair_ext
    · rw [Hom.app_smul, ← res_app, fst_pair, map_zero]
      exact transfer_zero (D.affine x) (hw x) (hv x) (fun r ↦ (he x r).mpr) i r hr
    · rw [Hom.app_smul, ← res_app, snd_pair, hr, map_zero]

end MathlibExt.AlgebraicGeometry.CurveFrameBoundary
