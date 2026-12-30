/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.CrystallinePrismaticComparison.Internal.SiteAcyclicity
public import MathlibExt.AlgebraicGeometry.CrystallinePrismaticComparison.Internal.Formality
public import Mathlib.Algebra.Homology.Embedding.CochainComplex

/-!
# Cones of multiplication by a natural number

For `p : ℕ` and a complex `K` of abelian groups indexed by natural numbers, `NCx.cone K p` is the
cone of multiplication by `p`. For a complex of modules it has the cohomology of the mapping cone
of the extension to integral degrees (`NCx.coneEquiv`). For a resolution it is quasi-isomorphic to
the two-term multiplication-by-`p` complex of the resolved group (`NCx.twoCone_qi`).
-/

@[expose] public noncomputable section

universe u v

open CategoryTheory

namespace MathlibExt.CrystallineComparison.Internal

/-- A complex of abelian groups indexed by the natural numbers. -/
structure NCx where
  /-- The terms. -/
  M : ℕ → Type u
  /-- The group in each degree is abelian. -/
  [grp : ∀ q, AddCommGroup (M q)]
  /-- The differential. -/
  d : ∀ q, M q →+ M (q + 1)
  /-- Consecutive differentials compose to zero. -/
  d_d : ∀ q x, d (q + 1) (d q x) = 0

namespace NCx

attribute [instance] NCx.grp

variable (K : NCx.{u})

/-- The total differential on families. -/
def D : (∀ q, K.M q) →+ (∀ q, K.M q) where
  toFun x q := match q with
    | 0 => 0
    | q + 1 => K.d q (x q)
  map_zero' := by
    funext q
    cases q with
    | zero => rfl
    | succ q => exact map_zero _
  map_add' x y := by
    funext q
    cases q with
    | zero => exact (add_zero _).symm
    | succ q => exact map_add _ _ _

@[simp] private theorem D_zero (x : ∀ q, K.M q) : K.D x 0 = 0 := rfl

@[simp] private theorem D_succ (x : ∀ q, K.M q) (q : ℕ) : K.D x (q + 1) = K.d q (x q) := rfl

/-- The total differential on families squares to zero. -/
theorem D_D (x : ∀ q, K.M q) : K.D (K.D x) = 0 := by
  funext q
  cases q with
  | zero => rfl
  | succ q =>
    rw [D_succ]
    cases q with
    | zero => exact map_zero _
    | succ q => exact K.d_d _ _

/-- The families concentrated in a degree. -/
def deg (n : ℤ) : AddSubgroup (∀ q, K.M q) where
  carrier := {x | ∀ q : ℕ, (q : ℤ) ≠ n → x q = 0}
  zero_mem' := fun _ _ => rfl
  add_mem' := fun hx hy q hq => by rw [Pi.add_apply, hx q hq, hy q hq, add_zero]
  neg_mem' := fun hx q hq => by rw [Pi.neg_apply, hx q hq, neg_zero]

/-- The total differential sends a family concentrated in degree `n` to one concentrated in degree
`n + 1`. -/
theorem D_mem {n : ℤ} {x : ∀ q, K.M q} (hx : x ∈ K.deg n) : K.D x ∈ K.deg (n + 1) := by
  intro q hq
  cases q with
  | zero => rfl
  | succ q => rw [D_succ, hx q (by push_cast at hq; omega), map_zero]

/-- The cone of the multiplication by `p`. -/
def cone (p : ℕ) : Gdg.{u} where
  M := (∀ q, K.M q) × (∀ q, K.M q)
  d := AddMonoidHom.mk' (fun x => (-K.D x.1, p • x.1 + K.D x.2)) fun x y => by
    refine Prod.ext ?_ ?_
    · change -K.D (x.1 + y.1) = -K.D x.1 + -K.D y.1
      rw [map_add, neg_add]
    · change p • (x.1 + y.1) + K.D (x.2 + y.2) = (p • x.1 + K.D x.2) + (p • y.1 + K.D y.2)
      rw [map_add, smul_add]
      abel
  H n := (K.deg (n + 1)).prod (K.deg n)
  d_mem n x hx := ⟨(K.deg (n + 1 + 1)).neg_mem (K.D_mem hx.1),
    (K.deg (n + 1)).add_mem ((K.deg (n + 1)).nsmul_mem hx.1 p) (K.D_mem hx.2)⟩
  d_d x := by
    refine Prod.ext ?_ ?_
    · change -K.D (-K.D x.1) = 0
      rw [map_neg, D_D, neg_zero, neg_zero]
    · change p • (-K.D x.1) + K.D (p • x.1 + K.D x.2) = 0
      rw [map_add, map_nsmul, D_D, smul_neg, add_zero, neg_add_cancel]

private theorem cone_d (p : ℕ) (x y : ∀ q, K.M q) :
    (K.cone p).d (x, y) = (-K.D x, p • x + K.D y) := rfl

variable {K} {K' : NCx.{v}}

/-- Maps of complexes. -/
structure Hom (K : NCx.{u}) (K' : NCx.{v}) where
  /-- The components. -/
  f : ∀ q, K.M q →+ K'.M q
  /-- The component maps commute with the differentials. -/
  f_d : ∀ q x, f (q + 1) (K.d q x) = K'.d q (f q x)

namespace Hom

variable (φ : Hom K K')

/-- The map of families. -/
def fam : (∀ q, K.M q) →+ (∀ q, K'.M q) :=
  AddMonoidHom.mk' (fun x q => φ.f q (x q)) fun _ _ => funext fun _ => map_add _ _ _

private theorem fam_apply (x : ∀ q, K.M q) (q : ℕ) : φ.fam x q = φ.f q (x q) := rfl

/-- A map of nonnegatively indexed complexes induces a map on families commuting with the total
differentials. -/
theorem fam_D (x : ∀ q, K.M q) : φ.fam (K.D x) = K'.D (φ.fam x) := by
  funext q
  cases q with
  | zero => exact map_zero (φ.f 0)
  | succ q => exact φ.f_d q _

/-- The induced map on families preserves concentration in any given integer degree. -/
theorem fam_mem {n : ℤ} {x : ∀ q, K.M q} (hx : x ∈ K.deg n) :
    φ.fam x ∈ K'.deg n := fun q hq => by
  rw [fam_apply, hx q hq, map_zero]

/-- The map of cones. -/
def cone (p : ℕ) : Gdg.Hom (K.cone p) (K'.cone p) where
  f := φ.fam.prodMap φ.fam
  f_mem _ _ hx := ⟨φ.fam_mem hx.1, φ.fam_mem hx.2⟩
  f_d x := by
    refine Prod.ext ?_ ?_
    · change φ.fam (-K.D x.1) = -K'.D (φ.fam x.1)
      rw [map_neg, fam_D]
    · change φ.fam (p • x.1 + K.D x.2) = p • φ.fam x.1 + K'.D (φ.fam x.2)
      rw [map_add, map_nsmul, fam_D]

end Hom

/-! ### The cone of a resolution -/

section Two

variable (N : Type u) [AddCommGroup N] (p : ℕ)

/-- The complex `p : N → N` in degrees `-1` and `0`. -/
def two : Gdg.{u} where
  M := N × N
  d := AddMonoidHom.mk' (fun x => (0, p • x.1)) fun x y => by
    refine Prod.ext (add_zero _).symm ?_
    exact smul_add _ _ _
  H n :=
    { carrier := {x | (n ≠ -1 → x.1 = 0) ∧ (n ≠ 0 → x.2 = 0)}
      zero_mem' := ⟨fun _ => rfl, fun _ => rfl⟩
      add_mem' := fun hx hy => ⟨fun h => by rw [Prod.fst_add, hx.1 h, hy.1 h, add_zero],
        fun h => by rw [Prod.snd_add, hx.2 h, hy.2 h, add_zero]⟩
      neg_mem' := fun hx => ⟨fun h => by rw [Prod.fst_neg, hx.1 h, neg_zero],
        fun h => by rw [Prod.snd_neg, hx.2 h, neg_zero]⟩ }
  d_mem n x hx := ⟨fun _ => rfl, fun h => by
    change p • x.1 = 0
    rw [hx.1 (by omega), smul_zero]⟩
  d_d x := Prod.ext rfl (smul_zero _)

variable {N}

/-- The map from the two-term complex to a group in degree zero induced by a homomorphism
annihilating multiples of `p`. -/
def twoRed {N' : Type v} [AddCommGroup N'] (ρ : N →+ N') (hρ : ∀ x, ρ (p • x) = 0) :
    Gdg.Hom (two N p) (Gdg.deg0 N') where
  f := ρ.comp (AddMonoidHom.snd N N)
  f_mem n x hx h := by
    change ρ x.2 = 0
    rw [hx.2 h, map_zero]
  f_d x := hρ x.1

/-- If `N` has no `p`-torsion and `ρ` is surjective with kernel `pN`, `twoRed p ρ` is a
quasi-isomorphism. -/
theorem twoRed_qi {N' : Type v} [AddCommGroup N'] (ρ : N →+ N') (hρ : ∀ x, ρ (p • x) = 0)
    (hs : Function.Surjective ρ) (hk : ∀ x, ρ x = 0 → ∃ y, p • y = x)
    (ht : ∀ x : N, p • x = 0 → x = 0) : (twoRed p ρ hρ).QI := by
  rintro k ⟨a₁, a₂⟩ ⟨ha₁, ha₂⟩ b hb hda hab
  have h1 : a₁ = 0 := ht _ (congrArg Prod.snd hda)
  have h2 : ρ a₂ = 0 := hab
  obtain ⟨u, hu⟩ : ∃ u, p • u = a₂ ∧ (k ≠ -1 → u = 0) := by
    by_cases hk1 : k = -1
    · obtain ⟨u, hu⟩ := hk a₂ h2
      exact ⟨u, hu, fun h => absurd hk1 h⟩
    · exact ⟨0, (smul_zero p).trans (ha₂ (by omega)).symm, fun _ => rfl⟩
  obtain ⟨w, hw⟩ : ∃ w, ρ w = b ∧ (k ≠ 0 → w = 0) := by
    by_cases hk0 : k = 0
    · obtain ⟨w, hw⟩ := hs b
      exact ⟨w, hw, fun h => absurd hk0 h⟩
    · exact ⟨0, (map_zero ρ).trans (hb hk0).symm, fun _ => rfl⟩
  refine ⟨(u, w), ⟨hu.2, hw.2⟩, 0, zero_mem _, Prod.ext h1.symm hu.1, ?_⟩
  exact hw.1.trans (add_zero _).symm

variable (K) in
/-- A family concentrated in degree zero. -/
def sing (x : K.M 0) : ∀ q, K.M q
  | 0 => x
  | _ + 1 => 0

/-- The family supported at zero with value `x` is concentrated in degree `n` if `x` vanishes
whenever `n ≠ 0`. -/
theorem sing_mem {x : K.M 0} {n : ℤ} (h : n ≠ 0 → x = 0) : K.sing x ∈ K.deg n := by
  intro q hq
  cases q with
  | zero => exact h fun h' => hq (by rw [h']; rfl)
  | succ q => rfl

/-- Formation of the family supported at zero is additive. -/
theorem sing_add (x y : K.M 0) : K.sing (x + y) = K.sing x + K.sing y := by
  funext q
  cases q with
  | zero => rfl
  | succ q => exact (add_zero _).symm

/-- A degree-zero cocycle gives a family supported at zero with vanishing total differential. -/
theorem D_sing {x : K.M 0} (h : K.d 0 x = 0) : K.D (K.sing x) = 0 := by
  funext q
  cases q with
  | zero => rfl
  | succ q =>
    rw [D_succ]
    cases q with
    | zero => exact h
    | succ q => exact map_zero _

/-- The map to the cone of a complex given by an augmentation. -/
def twoCone (ε : N →+ K.M 0) (hε : ∀ x, K.d 0 (ε x) = 0) :
    Gdg.Hom (two N p) (K.cone p) where
  f := AddMonoidHom.mk' (fun x => (K.sing (ε x.1), K.sing (ε x.2))) fun x y =>
    Prod.ext ((congrArg K.sing (map_add ε _ _)).trans (sing_add _ _))
      ((congrArg K.sing (map_add ε _ _)).trans (sing_add _ _))
  f_mem n x hx := ⟨sing_mem fun h => by rw [hx.1 (by omega), map_zero],
    sing_mem fun h => by rw [hx.2 h, map_zero]⟩
  f_d x := by
    refine Prod.ext ?_ ?_
    · change K.sing (ε 0) = -K.D (K.sing (ε x.1))
      rw [D_sing (hε _), neg_zero, map_zero]
      funext q
      cases q <;> rfl
    · change K.sing (ε (p • x.1)) = p • K.sing (ε x.1) + K.D (K.sing (ε x.2))
      rw [D_sing (hε _), add_zero, map_nsmul]
      funext q
      cases q with
      | zero => rfl
      | succ q => exact (smul_zero (A := K.M (q + 1)) p).symm

/-- The cone of a resolution. -/
private theorem twoCone_qi (ε : N →+ K.M 0) (hε : ∀ x, K.d 0 (ε x) = 0) (hi : ∀ x, ε x = 0 → x = 0)
    (h0 : ∀ y, K.d 0 y = 0 → ∃ x, ε x = y) (hs : ∀ q y, K.d (q + 1) y = 0 → ∃ x, K.d q x = y) :
    (twoCone p ε hε).QI := by
  have h0' (y : K.M 0) (h : K.d 0 y = 0) : ∃ x, ε x = y ∧ (y = 0 → x = 0) := by
    obtain ⟨x, hx⟩ := h0 y h
    exact ⟨x, hx, fun h' => hi x (hx.trans h')⟩
  have hs' (q : ℕ) (y : K.M (q + 1)) (h : K.d (q + 1) y = 0) :
      ∃ x, K.d q x = y ∧ (y = 0 → x = 0) := by
    by_cases hy : y = 0
    · exact ⟨0, by rw [map_zero, hy], fun _ => rfl⟩
    · obtain ⟨x, hx⟩ := hs q y h
      exact ⟨x, hx, fun h' => absurd h' hy⟩
  rintro k ⟨a₁, a₂⟩ ⟨ha₁, ha₂⟩ ⟨x, y⟩ ⟨hx, hy⟩ hda hab
  have e1 : K.sing (ε a₁) = -K.D x := congrArg Prod.fst hab
  have e2 : K.sing (ε a₂) = p • x + K.D y := congrArg Prod.snd hab
  have hdx (q : ℕ) : K.d q (x q) = 0 := by
    have h := congrFun e1 (q + 1)
    exact neg_eq_zero.mp h.symm
  have h1 : a₁ = 0 := by
    have h := congrFun e1 0
    exact hi _ (h.trans neg_zero)
  obtain ⟨u, hu, hu0⟩ := h0' (x 0) (hdx 0)
  choose w hw hw0 using fun q => hs' q (x (q + 1)) (hdx (q + 1))
  let y' : ∀ q, K.M q := fun q => y q + p • w q
  have hy'0 : a₂ = p • u := by
    have h := congrFun e2 0
    have h2 : ε a₂ = p • x 0 + 0 := h
    rw [← sub_eq_zero]
    apply hi
    rw [map_sub, h2, map_nsmul, hu, add_zero, sub_self]
  have hdy' (q : ℕ) : K.d q (y' q) = 0 := by
    have h : 0 = p • x (q + 1) + K.d q (y q) := congrFun e2 (q + 1)
    rw [map_add, map_nsmul, hw]
    exact (add_comm _ _).trans h.symm
  obtain ⟨t0, ht0, ht00⟩ := h0' (y' 0) (hdy' 0)
  choose t ht htz using fun q => hs' q (y' (q + 1)) (hdy' (q + 1))
  have hwdeg (q : ℕ) (hq : (q : ℤ) ≠ k) : w q = 0 := hw0 q (hx (q + 1) (by push_cast; omega))
  have hy'deg (q : ℕ) (hq : (q : ℤ) ≠ k) : y' q = 0 := by
    change y q + p • w q = 0
    have h : y q = 0 := hy q hq
    rw [hwdeg q hq, h, smul_zero, add_zero]
  refine ⟨(u, t0), ⟨fun h => hu0 (hx 0 (by push_cast; omega)), fun h => ht00 (hy'deg 0 (by
    push_cast; omega))⟩, (w, -t), ⟨fun q hq => hwdeg q (by omega),
      (K.deg (k - 1)).neg_mem fun q hq => htz q (hy'deg (q + 1) (by push_cast; omega))⟩,
        Prod.ext h1.symm hy'0.symm, ?_⟩
  refine Prod.ext (funext fun q => ?_) (funext fun q => ?_)
  · change K.sing (ε u) q = x q + (-K.D w) q
    cases q with
    | zero => exact hu.trans (by rw [Pi.neg_apply, D_zero, neg_zero, add_zero])
    | succ q =>
      rw [Pi.neg_apply, D_succ, hw, add_neg_cancel]
      rfl
  · change K.sing (ε t0) q = y q + (p • w q + (K.D (-t)) q)
    rw [← add_assoc]
    change _ = y' q + _
    cases q with
    | zero => exact ht0.trans (by rw [D_zero, add_zero])
    | succ q =>
      rw [D_succ, Pi.neg_apply, map_neg, ht, add_neg_cancel]
      rfl

end Two

/-! ### Comparison with complexes of modules -/

section Module

open MathlibExt.CrystallineComparison.Internal.PrincipalIdealFormality CochainComplex.HomComplex

variable {R : Type} [CommRing R]

/-- The map on cohomology induced by additive maps to the terms of a complex that commute with the
differentials on homogeneous elements. -/
def cohMap (Y : Gdg.{v}) (L : CochainComplex (ModuleCat.{u} R) ℤ) (e : ∀ n, Y.M →+ L.X n)
    (hd : ∀ m n, m + 1 = n → ∀ y ∈ Y.H m, L.d m n (e m y) = e n (Y.d y)) (n : ℤ) :
    Y.Coh n →+ PrincipalIdealFormality.Coh L n :=
  QuotientAddGroup.map (Y.B n) (Coboundary L n).toAddSubgroup
    { toFun := fun y => ⟨e n y, by
        change L.d n (n + 1) (e n y) = 0
        rw [hd n (n + 1) rfl _ y.2.1, (Gdg.mem_Z.mp y.2).2, map_zero]⟩
      map_zero' := Subtype.ext (map_zero _)
      map_add' := fun x y => Subtype.ext (map_add _ _ _) } fun y hy => by
      obtain ⟨w, hw, hwy⟩ := Gdg.mem_B.mp hy
      exact ⟨e (n - 1) w, (hd (n - 1) n (sub_add_cancel n 1) w hw).trans (congrArg (e n) hwy)⟩

/-- Additive maps to the terms of a module complex that commute with the differentials on
homogeneous elements and restrict there to bijections induce bijections on cohomology. -/
theorem cohMap_bijective (Y : Gdg.{v}) (L : CochainComplex (ModuleCat.{u} R) ℤ)
    (e : ∀ n, Y.M →+ L.X n)
    (hd : ∀ m n, m + 1 = n → ∀ y ∈ Y.H m, L.d m n (e m y) = e n (Y.d y))
    (hi : ∀ n, ∀ y ∈ Y.H n, e n y = 0 → y = 0) (hs : ∀ n x, ∃ y ∈ Y.H n, e n y = x) (n : ℤ) :
    Function.Bijective (cohMap Y L e hd n) := by
  constructor
  · rw [injective_iff_map_eq_zero]
    intro y hy
    obtain ⟨y, rfl⟩ := QuotientAddGroup.mk_surjective y
    obtain ⟨w, hw⟩ : ∃ w, L.d (n - 1) n w = e n y :=
      (QuotientAddGroup.eq_zero_iff _).mp hy
    obtain ⟨w, hwH, rfl⟩ := hs (n - 1) w
    refine (QuotientAddGroup.eq_zero_iff _).mpr (Gdg.mem_B.mpr ⟨w, hwH, ?_⟩)
    have h1 := Y.d_mem _ _ hwH
    rw [sub_add_cancel] at h1
    rw [hd (n - 1) n (sub_add_cancel n 1) w hwH] at hw
    rw [← sub_eq_zero]
    exact hi n _ (sub_mem h1 y.2.1) (by rw [map_sub, hw, sub_self])
  · intro x
    obtain ⟨⟨x, hx⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    obtain ⟨y, hy, rfl⟩ := hs n x
    have hx' : L.d n (n + 1) (e n y) = 0 := hx
    rw [hd n (n + 1) rfl y hy] at hx'
    exact ⟨QuotientAddGroup.mk ⟨y, hy, hi _ _ (Y.d_mem _ _ hy) hx'⟩, rfl⟩

variable (K₀ : CochainComplex (ModuleCat.{u} R) ℕ)

/-- The complex of groups underlying a complex of modules. -/
def ofModule : NCx.{u} where
  M q := K₀.X q
  d q := (K₀.d q (q + 1)).hom.toAddMonoidHom
  d_d q x := congrArg (fun f : K₀.X q ⟶ K₀.X (q + 2) => f x) (K₀.d_comp_d q (q + 1) (q + 2))

/-- The extension of a complex to integral degrees. -/
abbrev extN : CochainComplex (ModuleCat.{u} R) ℤ := K₀.extend ComplexShape.embeddingUpNat

/-- The terms of the extended complex in natural degrees. -/
abbrev xIso (q : ℕ) : (extN K₀).X (Int.ofNat q) ≅ K₀.X q :=
  K₀.extendXIso ComplexShape.embeddingUpNat (i := q) rfl

private theorem xIso_inv_d (q : ℕ) :
    (xIso K₀ q).inv ≫ (extN K₀).d (Int.ofNat q) (Int.ofNat (q + 1)) =
      K₀.d q (q + 1) ≫ (xIso K₀ (q + 1)).inv := by
  have h : (extN K₀).d (Int.ofNat q) (Int.ofNat (q + 1)) =
      (xIso K₀ q).hom ≫ K₀.d q (q + 1) ≫ (xIso K₀ (q + 1)).inv :=
    K₀.extend_d_eq ComplexShape.embeddingUpNat (i := q) (j := q + 1) rfl rfl
  rw [h, Iso.inv_hom_id_assoc]

/-- The comparison of families with the terms of the extended complex. -/
def xi : ∀ n : ℤ, (∀ q, (ofModule K₀).M q) →+ (extN K₀).X n
  | Int.ofNat q => (xIso K₀ q).inv.hom.toAddMonoidHom.comp
      (Pi.evalAddMonoidHom (fun q => (ofModule K₀).M q) q)
  | Int.negSucc _ => 0

private theorem xi_d (m n : ℤ) (h : m + 1 = n) (x : ∀ q, (ofModule K₀).M q) :
    (extN K₀).d m n (xi K₀ m x) = xi K₀ n ((ofModule K₀).D x) := by
  subst h
  rcases m with q | q
  · exact congrArg (fun f : K₀.X q ⟶ (extN K₀).X (Int.ofNat (q + 1)) => f (x q)) (xIso_inv_d K₀ q)
  · have h : xi K₀ (Int.negSucc q) x = 0 := rfl
    rw [h, map_zero]
    cases q with
    | zero => exact (map_zero (xIso K₀ 0).inv.hom).symm
    | succ q => rfl

private theorem xi_injective (n : ℤ) (x : ∀ q, (ofModule K₀).M q) (hx : x ∈ (ofModule K₀).deg n)
    (h : xi K₀ n x = 0) : x = 0 := by
  funext q
  by_cases hq : (q : ℤ) = n
  · subst hq
    have h1 : (xIso K₀ q).inv (x q) = 0 := h
    exact (congrArg (fun f : K₀.X q ⟶ K₀.X q => f (x q)) (xIso K₀ q).inv_hom_id).symm.trans
      ((congrArg (xIso K₀ q).hom h1).trans (map_zero (xIso K₀ q).hom.hom))
  · exact hx q hq

private theorem xi_surjective (n : ℤ) (y : (extN K₀).X n) :
    ∃ x ∈ (ofModule K₀).deg n, xi K₀ n x = y := by
  rcases n with q | q
  · let z : (ofModule K₀).M q := (xIso K₀ q).hom y
    refine ⟨Pi.single q z, fun q' hq' => Pi.single_eq_of_ne (fun h => hq' (by rw [h]; rfl)) _, ?_⟩
    have h1 : xi K₀ (Int.ofNat q) (Pi.single q z) = (xIso K₀ q).inv z :=
      congrArg (xIso K₀ q).inv (Pi.single_eq_same (M := (ofModule K₀).M) q z)
    exact h1.trans (congrArg (fun f : (extN K₀).X (Int.ofNat q) ⟶ (extN K₀).X (Int.ofNat q) => f y)
      (xIso K₀ q).hom_inv_id)
  · refine ⟨0, zero_mem _, ?_⟩
    have h : Limits.IsZero ((extN K₀).X (Int.negSucc q)) :=
      K₀.isZero_extend_X ComplexShape.embeddingUpNat _ fun i hi => by
        change (i : ℤ) = Int.negSucc q at hi
        omega
    have := ModuleCat.subsingleton_of_isZero h
    exact Subsingleton.elim _ _

/-- The comparison of the cone with the terms of the mapping cone. -/
def zeta (r : R) (n : ℤ) : ((∀ q, (ofModule K₀).M q) × (∀ q, (ofModule K₀).M q)) →+
    (CochainComplex.mappingCone (r • 𝟙 (extN K₀))).X n :=
  (((CochainComplex.mappingCone.inl (r • 𝟙 (extN K₀))).v (n + 1) n
    (by omega)).hom.toAddMonoidHom.comp (xi K₀ (n + 1))).coprod
      (((CochainComplex.mappingCone.inr (r • 𝟙 (extN K₀))).f n).hom.toAddMonoidHom.comp (xi K₀ n))

private theorem zeta_apply (r : R) (n : ℤ) (x y : ∀ q, (ofModule K₀).M q) : zeta K₀ r n (x, y) =
    (CochainComplex.mappingCone.inl (r • 𝟙 (extN K₀))).v (n + 1) n (by omega) (xi K₀ (n + 1) x) +
      (CochainComplex.mappingCone.inr (r • 𝟙 (extN K₀))).f n (xi K₀ n y) := rfl

/-- For a nonnegatively indexed module complex and `r` the image of `p : ℕ`, the maps `zeta` in
successive degrees intertwine the two cone differentials. -/
theorem zeta_d (r : R) (p : ℕ) (hr : r = p) (m n : ℤ) (h : m + 1 = n)
    (x : (∀ q, (ofModule K₀).M q) × (∀ q, (ofModule K₀).M q)) :
    (CochainComplex.mappingCone (r • 𝟙 (extN K₀))).d m n (zeta K₀ r m x) =
      zeta K₀ r n (((ofModule K₀).cone p).d x) := by
  subst h
  obtain ⟨x, y⟩ := x
  have h1 : (CochainComplex.mappingCone (r • 𝟙 (extN K₀))).d m (m + 1)
      ((CochainComplex.mappingCone.inl (r • 𝟙 (extN K₀))).v (m + 1) m (by omega)
        (xi K₀ (m + 1) x)) = (CochainComplex.mappingCone.inr (r • 𝟙 (extN K₀))).f (m + 1)
      ((r • 𝟙 (extN K₀)).f (m + 1) (xi K₀ (m + 1) x)) -
    (CochainComplex.mappingCone.inl (r • 𝟙 (extN K₀))).v (m + 1 + 1) (m + 1) (by omega)
      ((extN K₀).d (m + 1) (m + 1 + 1) (xi K₀ (m + 1) x)) := congrArg (fun f => f (xi K₀ (m + 1) x))
    (CochainComplex.mappingCone.inl_v_d (r • 𝟙 (extN K₀)) (m + 1) m (m + 1 + 1) (by omega)
      (by omega))
  have h2 : (CochainComplex.mappingCone (r • 𝟙 (extN K₀))).d m (m + 1)
      ((CochainComplex.mappingCone.inr (r • 𝟙 (extN K₀))).f m (xi K₀ m y)) =
    (CochainComplex.mappingCone.inr (r • 𝟙 (extN K₀))).f (m + 1)
      ((extN K₀).d m (m + 1) (xi K₀ m y)) := congrArg (fun f => f (xi K₀ m y))
    (CochainComplex.mappingCone.inr_f_d (r • 𝟙 (extN K₀)) m (m + 1))
  have h3 : (r • 𝟙 (extN K₀)).f (m + 1) (xi K₀ (m + 1) x) = xi K₀ (m + 1) (p • x) := by
    change r • xi K₀ (m + 1) x = _
    rw [hr, Nat.cast_smul_eq_nsmul, map_nsmul]
  rw [h3, xi_d K₀ (m + 1) (m + 1 + 1) rfl] at h1
  rw [xi_d K₀ m (m + 1) rfl] at h2
  rw [cone_d, zeta_apply, zeta_apply, map_add, h1, h2, map_neg, map_neg, map_add, map_add]
  abel

/-- For every scalar `r` and `p : ℕ`, an element homogeneous of degree `n` in the cone of
multiplication by `p` vanishes if `zeta` for `r` in that degree kills it. -/
theorem zeta_injective (r : R) (p : ℕ) (n : ℤ) (x : ((ofModule K₀).cone p).M)
    (hx : x ∈ ((ofModule K₀).cone p).H n) (h : zeta K₀ r n x = 0) : x = 0 := by
  obtain ⟨x, y⟩ := x
  rw [zeta_apply] at h
  have h1 := congrArg ((CochainComplex.mappingCone.fst (r • 𝟙 (extN K₀))).1.v n (n + 1) rfl) h
  have h2 := congrArg ((CochainComplex.mappingCone.snd (r • 𝟙 (extN K₀))).v n n (add_zero n)) h
  rw [map_add, map_zero, ← ModuleCat.comp_apply, ← ModuleCat.comp_apply,
    CochainComplex.mappingCone.inl_v_fst_v, CochainComplex.mappingCone.inr_f_fst_v] at h1
  rw [map_add, map_zero, ← ModuleCat.comp_apply, ← ModuleCat.comp_apply,
    CochainComplex.mappingCone.inl_v_snd_v, CochainComplex.mappingCone.inr_f_snd_v] at h2
  exact Prod.ext (xi_injective K₀ _ _ hx.1 ((add_zero _).symm.trans h1))
    (xi_injective K₀ _ _ hx.2 ((zero_add _).symm.trans h2))

/-- For every scalar `r` and `p : ℕ`, each element in degree `n` of the mapping cone for `r` has a
preimage under `zeta` homogeneous of degree `n` in the cone for `p`. -/
theorem zeta_surjective (r : R) (p : ℕ) (n : ℤ)
    (z : (CochainComplex.mappingCone (r • 𝟙 (extN K₀))).X n) :
    ∃ x ∈ ((ofModule K₀).cone p).H n, zeta K₀ r n x = z := by
  obtain ⟨x, hx, hx'⟩ := xi_surjective K₀ (n + 1)
    ((CochainComplex.mappingCone.fst (r • 𝟙 (extN K₀))).1.v n (n + 1) rfl z)
  obtain ⟨y, hy, hy'⟩ := xi_surjective K₀ n
    ((CochainComplex.mappingCone.snd (r • 𝟙 (extN K₀))).v n n (add_zero n) z)
  refine ⟨(x, y), ⟨hx, hy⟩, ?_⟩
  rw [zeta_apply, hx', hy']
  exact congrArg (fun f => f z)
    (CochainComplex.mappingCone.id_X (r • 𝟙 (extN K₀)) n (n + 1) rfl)

/-- The cohomology of the mapping cone of multiplication by a natural number. -/
def coneEquiv (r : R) (p : ℕ) (hr : r = p) (n : ℤ) : ((ofModule K₀).cone p).Coh n ≃+
    PrincipalIdealFormality.Coh (CochainComplex.mappingCone (r • 𝟙 (extN K₀))) n :=
  AddEquiv.ofBijective _ (cohMap_bijective ((ofModule K₀).cone p) _ (zeta K₀ r)
    (fun m n h y _ => zeta_d K₀ r p hr m n h y) (zeta_injective K₀ r p) (zeta_surjective K₀ r p) n)

end Module

end NCx

end MathlibExt.CrystallineComparison.Internal

end

/-!
## Global sections of injective resolutions and powers of a covering object

Let `X₀` be an object of a site such that every object is covered by objects mapping to `X₀`, and
let `N` consist of the absolute powers of `X₀`. For a nonnegatively indexed complex `I` of injective
sheaves, assuming sheafification and the indicated limits preserved by the forgetful functor, the
cone of multiplication by `p` on global sections is quasi-isomorphic to the total Čech complex of
the cones on sections over these powers (`exists_globalHom`).
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite Finset

namespace MathlibExt.CrystallineComparison.Internal

variable {C : Type 1} [Category.{0} C] {J : GrothendieckTopology C} {Λ : Type} [CommRing Λ]

/-! ### Elements of limits of presheaves -/

section Limit

variable (F : Cᵒᵖ ⥤ ModuleCat.{1} Λ) [HasLimit F]

/-- Compatible families define elements of the limit. -/
private theorem exists_limit_elem (s : ∀ S : Cᵒᵖ, F.obj S)
    (hs : ∀ {S T : Cᵒᵖ} (f : S ⟶ T), F.map f (s S) = s T) :
    ∃ x : (limit F : ModuleCat.{1} Λ), ∀ S, limit.π F S x = s S := by
  let c : Cone F :=
    { pt := ModuleCat.of Λ (ULift.{1} Λ)
      π :=
        { app := fun S => ModuleCat.ofHom ((LinearMap.toSpanSingleton Λ (F.obj S) (s S)).comp
            ULift.moduleEquiv.toLinearMap)
          naturality := fun S T f => by
            refine ModuleCat.hom_ext (LinearMap.ext fun r => ?_)
            change r.down • s T = F.map f (r.down • s S)
            rw [← hs f]
            exact ((F.map f).hom.map_smul r.down (s S)).symm } }
  refine ⟨limit.lift F c (ULift.up 1), fun S => ?_⟩
  refine (congrArg (fun f : c.pt ⟶ F.obj S => f (ULift.up 1)) (limit.lift_π c S)).trans ?_
  exact one_smul Λ (s S)

private theorem limit_elem_ext [PreservesLimit F (forget (ModuleCat.{1} Λ))]
    (x y : (limit F : ModuleCat.{1} Λ)) (h : ∀ S, limit.π F S x = limit.π F S y) : x = y :=
  Concrete.limit_ext F x y h

private theorem limit_π_map {S T : Cᵒᵖ} (f : S ⟶ T) (x : (limit F : ModuleCat.{1} Λ)) :
    F.map f (limit.π F S x) = limit.π F T x :=
  congrArg (fun g : limit F ⟶ F.obj T => g x) (limit.w F f)

end Limit

/-! ### Global sections and powers of a covering object -/

section Global

variable (F : Sheaf J (ModuleCat.{1} Λ)) [HasLimit F.obj] {X₀ : C} (N : Nerve X₀)
  (hN : ∀ {S : C} (f g : S ⟶ X₀), N.β f = N.β g)
  (hc : ∀ S : C, ∃ R ∈ J S, ∀ (V : C) (v : V ⟶ S), R v → Nonempty (V ⟶ X₀))

include hN hc

omit hN in
private theorem global_ext [PreservesLimit F.obj (forget (ModuleCat.{1} Λ))]
    (x y : (limit F.obj : ModuleCat.{1} Λ))
    (h : limit.π F.obj (op (N.obj 0)) x = limit.π F.obj (op (N.obj 0)) y) : x = y := by
  refine limit_elem_ext F.obj x y fun S => ?_
  obtain ⟨R, hR, hRc⟩ := hc S.unop
  refine sheaf_ext F R hR _ _ fun V v hv => ?_
  obtain ⟨g⟩ := hRc V v hv
  let l : V ⟶ N.obj 0 := N.lift 0 (fun _ => g) fun _ _ => rfl
  have h1 (z : (limit F.obj : ModuleCat.{1} Λ)) : F.obj.map v.op (limit.π F.obj S z) =
      F.obj.map l.op (limit.π F.obj (op (N.obj 0)) z) :=
    (limit_π_map F.obj v.op z).trans (limit_π_map F.obj l.op z).symm
  exact (h1 x).trans ((congrArg (F.obj.map l.op) h).trans (h1 y).symm)

private theorem exists_global (x : F.obj.obj (op (N.obj 0))) (hx : N.cd F.obj 0 x = 0) :
    ∃ y : (limit F.obj : ModuleCat.{1} Λ), limit.π F.obj (op (N.obj 0)) y = x := by
  rw [CoverData.cd_zero_apply, sub_eq_zero] at hx
  have key {S : C} (f g : S ⟶ N.obj 0) : F.obj.map f.op x = F.obj.map g.op x := by
    let l : S ⟶ N.obj 1 := N.lift 1 (fun j => if j = 0 then f ≫ N.π 0 0 else g ≫ N.π 0 0)
      fun j k => hN _ _
    have hf : f = l ≫ N.map fun _ : Fin 1 => (0 : Fin 2) := N.hom_ext _ _ _ fun j => by
      have hj : j = 0 := Fin.ext (by omega)
      rw [Category.assoc, N.map_π, N.lift_π, ite_eq_left rfl, hj]
    have hg : g = l ≫ N.map fun _ : Fin 1 => (1 : Fin 2) := N.hom_ext _ _ _ fun j => by
      have hj : j = 0 := Fin.ext (by omega)
      rw [Category.assoc, N.map_π, N.lift_π, ite_eq_right (by decide), hj]
    rw [hf, hg, op_comp, op_comp, F.obj.map_comp, F.obj.map_comp]
    exact congrArg (F.obj.map l.op) hx.symm
  have hloc (S : C) : ∃ s : F.obj.obj (op S), ∀ (V : C) (v : V ⟶ S) (l : V ⟶ N.obj 0),
      F.obj.map v.op s = F.obj.map l.op x := by
    obtain ⟨R, hR, hRc⟩ := hc S
    let l : ∀ (V : C) (v : V ⟶ S), R v → (V ⟶ N.obj 0) := fun V v hv =>
      N.lift 0 (fun _ => (hRc V v hv).some) fun _ _ => rfl
    obtain ⟨s, hs⟩ := sheaf_glue F R hR (fun V v hv => F.obj.map (l V v hv).op x)
      fun V W v hv w => by
        have h := key (w ≫ l V v hv) (l W (w ≫ v) (R.downward_closed hv w))
        rw [op_comp, F.obj.map_comp] at h
        exact h
    refine ⟨s, fun V v g =>
      sheaf_ext F (R.pullback v) (J.pullback_stable v hR) _ _ fun W w hw => ?_⟩
    have h1 := hs W (w ≫ v) hw
    rw [op_comp, F.obj.map_comp] at h1
    have h2 := key (l W (w ≫ v) hw) (w ≫ g)
    rw [op_comp, F.obj.map_comp] at h2
    exact h1.trans h2
  choose s hs using hloc
  obtain ⟨y, hy⟩ := exists_limit_elem F.obj (fun S => s S.unop) fun {S T} f => by
    obtain ⟨R, hR, hRc⟩ := hc T.unop
    refine sheaf_ext F R hR _ _ fun V v hv => ?_
    obtain ⟨g⟩ := hRc V v hv
    let l : V ⟶ N.obj 0 := N.lift 0 (fun _ => g) fun _ _ => rfl
    have h1 := hs S.unop V (v ≫ f.unop) l
    rw [op_comp, F.obj.map_comp] at h1
    exact h1.trans (hs T.unop V v l).symm
  refine ⟨y, ?_⟩
  rw [hy]
  have h := hs (N.obj 0) (N.obj 0) (𝟙 _) (𝟙 _)
  rwa [op_id, F.obj.map_id] at h

end Global

/-! ### Cones -/

section Cones

variable (I : CochainComplex (Sheaf J (ModuleCat.{1} Λ)) ℕ) (p : ℕ)

/-- The complex of sections over an object. -/
def secN (U : C) : NCx.{1} where
  M q := (I.X q).obj.obj (op U)
  d q := ((I.d q (q + 1)).hom.app (op U)).hom.toAddMonoidHom
  d_d q x := CoverData.sd_sd I q U x

variable {X₀ : C} (N : Nerve X₀)

/-- The Čech differentials as maps of complexes. -/
def secCd (a : ℕ) : NCx.Hom (secN I (N.obj a)) (secN I (N.obj (a + 1))) where
  f q := (N.cd (I.X q).obj a).toAddMonoidHom
  f_d q x := (CoverData.sd_cd I q N a x).symm

/-- On families of sections of a nonnegatively indexed complex of module sheaves, successive Čech
differentials compose to zero. -/
theorem secCd_secCd (a : ℕ) (x : ∀ q, (secN I (N.obj a)).M q) :
    (secCd I N (a + 1)).fam ((secCd I N a).fam x) = 0 :=
  funext fun q => N.cd_cd (I.X q).obj a (x q)

/-- The Čech complex of the cones of the multiplication by `p`. -/
def coneSeq : Gdg.Seq.{1} :=
  Gdg.Seq.ofCommuting (fun a => (secN I (N.obj a)).cone p) (fun a => ((secCd I N a).cone p).f)
    (fun a => ((secCd I N a).cone p).f_mem)
    (fun a x => Prod.ext (secCd_secCd I N a x.1) (secCd_secCd I N a x.2))
    fun a => ((secCd I N a).cone p).f_d

variable [HasLimitsOfShape Cᵒᵖ (ModuleCat.{1} Λ)]

/-- The complex of global sections. -/
abbrev globalN : NCx.{1} :=
  NCx.ofModule (((sheafToPresheaf J (ModuleCat.{1} Λ) ⋙ lim).mapHomologicalComplex _).obj I)

/-- The restriction of global sections to the covering object. -/
private def globalHom : NCx.Hom (globalN I) (secN I (N.obj 0)) where
  f q := (limit.π (I.X q).obj (op (N.obj 0))).hom.toAddMonoidHom
  f_d q x := congrArg (fun f : limit (I.X q).obj ⟶ (I.X (q + 1)).obj.obj (op (N.obj 0)) => f x)
    (limMap_π (I.d q (q + 1)).hom (op (N.obj 0)))

/-- Lifting homogeneous families. -/
private theorem exists_fam {K K' : NCx.{1}} (φ : NCx.Hom K K') {n : ℤ} {y : ∀ q, K'.M q}
    (hy : y ∈ K'.deg n) (h : ∀ q, ∃ x, φ.f q x = y q) : ∃ x ∈ K.deg n, φ.fam x = y := by
  have h' (q : ℕ) : ∃ x, φ.f q x = y q ∧ (y q = 0 → x = 0) := by
    by_cases hq : y q = 0
    · exact ⟨0, by rw [map_zero, hq], fun _ => rfl⟩
    · obtain ⟨x, hx⟩ := h q
      exact ⟨x, hx, fun h0 => absurd h0 hq⟩
  choose x hx hx0 using h'
  exact ⟨x, fun q hq => hx0 q (hy q hq), funext hx⟩

/-- A map of complexes as a map to the target with a trivial sign. -/
private def Gdg.Hom.twistZero {X Y : Gdg.{1}} (φ : Gdg.Hom X Y) :
    Gdg.Hom X (Gdg.twist ((-1) ^ 0) Y) where
  f := φ.f
  f_mem := φ.f_mem
  f_d x := (φ.f_d x).trans (by
    change _ = ((-1) ^ 0 : ℤˣ) • Y.d (φ.f x)
    rw [pow_zero, one_smul])

variable [HasSheafify J (ModuleCat.{1} Λ)]
  [∀ F : Cᵒᵖ ⥤ ModuleCat.{1} Λ, PreservesLimit F (forget (ModuleCat.{1} Λ))]

/-- **Global sections.** For a nonnegatively indexed complex of injective sheaves, the cone on
global sections is quasi-isomorphic to the total Čech complex of the cones over the absolute powers
of an object to which every object locally maps, under the stated sheafification and limit
hypotheses. -/
theorem exists_globalHom (hI : ∀ q, Injective (I.X q))
    (hN : ∀ {S : C} (f g : S ⟶ X₀), N.β f = N.β g)
    (hc : ∀ S : C, ∃ R ∈ J S, ∀ (V : C) (v : V ⟶ S), R v → Nonempty (V ⟶ X₀)) :
    ∃ φ : Gdg.Hom ((globalN I).cone p) (coneSeq I p N).tot, φ.QI := by
  refine Gdg.Seq.qi_augment (S := coneSeq I p N) _ ((globalHom I N).cone p).twistZero (fun x => ?_)
    (fun x hx => ?_) (fun k y hy h => ?_) (fun a k y hy h => ?_) fun k => ⟨(k + 1).toNat,
      fun a ha x hx => ?_⟩
  · have h (x : ∀ q, (globalN I).M q) : (secCd I N 0).fam ((globalHom I N).fam x) = 0 := by
      funext q
      change N.cd (I.X q).obj 0 (limit.π (I.X q).obj (op (N.obj 0)) (x q)) = 0
      rw [CoverData.cd_zero_apply, sub_eq_zero]
      exact (limit_π_map _ _ _).trans (limit_π_map _ _ _).symm
    exact Prod.ext (h x.1) (h x.2)
  · have h (x : ∀ q, (globalN I).M q) (hx : (globalHom I N).fam x = 0) : x = 0 := by
      funext q
      refine global_ext (I.X q) N hc _ _ ?_
      exact (congrFun hx q).trans (map_zero (limit.π (I.X q).obj (op (N.obj 0))).hom).symm
    exact Prod.ext (h _ (congrArg Prod.fst hx)) (h _ (congrArg Prod.snd hx))
  · obtain ⟨x₁, hx₁, h₁⟩ := exists_fam (globalHom I N) hy.1 fun q =>
      exists_global (I.X q) N hN hc (y.1 q) (congrFun (congrArg Prod.fst h) q)
    obtain ⟨x₂, hx₂, h₂⟩ := exists_fam (globalHom I N) hy.2 fun q =>
      exists_global (I.X q) N hN hc (y.2 q) (congrFun (congrArg Prod.snd h) q)
    exact ⟨(x₁, x₂), ⟨hx₁, hx₂⟩, Prod.ext h₁ h₂⟩
  · obtain ⟨x₁, hx₁, h₁⟩ := exists_fam (secCd I N a) hy.1 fun q =>
      have := hI q
      CoverData.good_of_injective (I.X q) N a (y.1 q) (congrFun (congrArg Prod.fst h) q)
    obtain ⟨x₂, hx₂, h₂⟩ := exists_fam (secCd I N a) hy.2 fun q =>
      have := hI q
      CoverData.good_of_injective (I.X q) N a (y.2 q) (congrFun (congrArg Prod.snd h) q)
    exact ⟨(x₁, x₂), ⟨hx₁, hx₂⟩, Prod.ext h₁ h₂⟩
  · have ha' : k + 1 < a := by omega
    exact Prod.ext (funext fun q => hx.1 q (by omega)) (funext fun q => hx.2 q (by omega))

end Cones

/-! ### Resolutions -/

section Resolution

variable (I : CochainComplex (Sheaf J (ModuleCat.{1} Λ)) ℕ) (p : ℕ) {X₀ : C} (N : Nerve X₀)
  (O : Cᵒᵖ ⥤ ModuleCat.{1} Λ)

/-- The Čech complex of the complexes `p : O → O` in degrees `-1` and `0`. -/
def twoSeq : Gdg.Seq.{1} :=
  Gdg.Seq.ofCommuting (fun a => NCx.two (O.obj (op (N.obj a))) p)
    (fun a => (N.cd O a).toAddMonoidHom.prodMap (N.cd O a).toAddMonoidHom)
    (fun a _ _ hx => ⟨fun h => (congrArg (N.cd O a) (hx.1 h)).trans (map_zero _),
      fun h => (congrArg (N.cd O a) (hx.2 h)).trans (map_zero _)⟩)
    (fun a x => Prod.ext (N.cd_cd O a x.1) (N.cd_cd O a x.2))
    fun a x => Prod.ext (map_zero (N.cd O a)) (map_nsmul (N.cd O a) p x.1)

variable {I O}

/-- `I` is a resolution of `O` on every object. -/
structure IsSectionwiseResolution (η : O ⟶ (I.X 0).obj) : Prop where
  /-- Over each object, the augmentation takes values in degree-zero cocycles. -/
  zero : ∀ (U : C) (x : O.obj (op U)), CoverData.sd I 0 U (η.app _ x) = 0
  /-- The augmentation on sections is injective over each object. -/
  injective : ∀ (U : C) (x : O.obj (op U)), η.app _ x = 0 → x = 0
  /-- Every degree-zero cocycle over an object lies in the image of the augmentation. -/
  exact_zero : ∀ (U : C) (y : (I.X 0).obj.obj (op U)), CoverData.sd I 0 U y = 0 →
    ∃ x, η.app _ x = y
  /-- Over every object, each cocycle of positive degree is a coboundary. -/
  exact_succ : ∀ (q : ℕ) (U : C) (y : (I.X (q + 1)).obj.obj (op U)),
    CoverData.sd I (q + 1) U y = 0 → ∃ x, CoverData.sd I q U x = y

variable {η : O ⟶ (I.X 0).obj} (hη : IsSectionwiseResolution η)

/-- The comparison from the Čech sequence of two-term multiplication-by-`p` complexes of `O` to the
Čech sequence of multiplication-by-`p` cones of its sectionwise resolution. -/
def twoToCone : Gdg.Seq.Map (twoSeq p N O) (coneSeq I p N) where
  φ a := (NCx.twoCone (K := secN I (N.obj a)) p (η.app (op (N.obj a))).hom.toAddMonoidHom
    (hη.zero _)).twist _
  φ_h a x := by
    have h (x : O.obj (op (N.obj a))) : (secN I (N.obj (a + 1))).sing (η.app _ (N.cd O a x)) =
        (secCd I N a).fam ((secN I (N.obj a)).sing (η.app _ x)) := by
      funext q
      cases q with
      | zero => exact (N.cd_naturality η a x).symm
      | succ q => exact (map_zero (N.cd (I.X (q + 1)).obj a)).symm
    exact Prod.ext (h x.1) (h x.2)

/-- For a sectionwise resolution, the comparison from the two-term complexes to the cones of
multiplication by `p : ℕ` induces a quasi-isomorphism on total Čech complexes. -/
theorem twoToCone_qi : (twoToCone p N hη).tot.QI :=
  Gdg.Seq.qi_tot _ fun a => (NCx.twoCone_qi (K := secN I (N.obj a)) p
    (η.app (op (N.obj a))).hom.toAddMonoidHom (hη.zero (N.obj a)) (hη.injective (N.obj a))
      (hη.exact_zero (N.obj a)) fun q => hη.exact_succ q (N.obj a)).twist _

end Resolution

section Sheafification

variable (K : CoverData J) (O : Cᵒᵖ ⥤ ModuleCat.{1} Λ)

/-- A presheaf which satisfies descent for the covering maps is a sheaf. -/
theorem isSheaf_of_cov
    (h1 : ∀ {V U : C} (v : V ⟶ U), K.Cov v → ∀ x : O.obj (op U), O.map v.op x = 0 → x = 0)
    (h2 : ∀ {V U : C} (v : V ⟶ U) (hv : K.Cov v) (x : O.obj (op ((K.nerve v hv).obj 0))),
      (K.nerve v hv).cd O 0 x = 0 → ∃ y, O.map (K.toBase v hv).op y = x) :
    Presheaf.IsSheaf J O := by
  have : HasLimitsOfSize.{0, 1} (ModuleCat.{1} Λ) := ModuleCat.hasLimitsOfSize.{0, 1, 1, 0}
  have : PreservesLimitsOfSize.{0, 1} (forget (ModuleCat.{1} Λ)) :=
    ModuleCat.forget_preservesLimitsOfSize.{0, 1, 1, 0}
  rw [Presheaf.isSheaf_iff_isSheaf_comp J O (forget (ModuleCat.{1} Λ)), isSheaf_iff_isSheaf_of_type]
  have h1' {V U : C} (v : V ⟶ U) (hv : K.Cov v) (x y : O.obj (op U))
      (h : O.map v.op x = O.map v.op y) : x = y := by
    rw [← sub_eq_zero]
    exact h1 v hv _ (by rw [map_sub, h, sub_self])
  intro U R hR x hx
  rw [Presieve.compatible_iff_sieveCompatible] at hx
  obtain ⟨V, v, hv, hRv⟩ := K.exists_cov R hR
  let N := K.nerve v hv
  let l : V ⟶ N.obj 0 := N.lift 0 (fun _ => 𝟙 V) fun _ _ => rfl
  have hl : l ≫ K.toBase v hv = v := by
    rw [CoverData.toBase, ← Category.assoc, N.lift_π, Category.id_comp]
  let x₀ : O.obj (op (N.obj 0)) := x (K.toBase v hv) (R.downward_closed hRv (N.π 0 0))
  obtain ⟨y, hy⟩ := h2 v hv x₀ (by
    rw [CoverData.cd_zero_apply, sub_eq_zero]
    have h3 := hx (K.toBase v hv) (N.map fun _ : Fin 1 => (1 : Fin 2))
      (R.downward_closed hRv (N.π 0 0))
    have h4 := hx (K.toBase v hv) (N.map fun _ : Fin 1 => (0 : Fin 2))
      (R.downward_closed hRv (N.π 0 0))
    refine h3.symm.trans (Eq.trans ?_ h4)
    congr 1
    exact K.map_toBase v hv 1 0)
  have hyR (W : C) (w : W ⟶ U) (hw : R w) : O.map w.op y = x w hw := by
    let R' : Sieve W :=
      { arrows := fun T t => ∃ g : T ⟶ N.obj 0, g ≫ K.toBase v hv = t ≫ w
        downward_closed := fun {T T'} t ht t' => by
          obtain ⟨g, hg⟩ := ht
          exact ⟨t' ≫ g, by rw [Category.assoc, hg, Category.assoc]⟩ }
    have hR' : R' ∈ J W := by
      let R₀ : Sieve U :=
        { arrows := fun T t => ∃ g : T ⟶ N.obj 0, g ≫ K.toBase v hv = t
          downward_closed := fun {T T'} t ht t' => by
            obtain ⟨g, hg⟩ := ht
            exact ⟨t' ≫ g, by rw [Category.assoc, hg]⟩ }
      exact J.pullback_stable w (K.mem v hv R₀ ⟨l, hl⟩)
    obtain ⟨T, t, ht, g, hg⟩ := K.exists_cov R' hR'
    apply h1' t ht
    have h3 := hx (K.toBase v hv) g (R.downward_closed hRv (N.π 0 0))
    have h4 := hx w t hw
    refine Eq.trans ?_ h4
    have h5 : x (g ≫ K.toBase v hv) (R.downward_closed (R.downward_closed hRv (N.π 0 0)) g) =
        x (t ≫ w) (R.downward_closed hw t) := by congr 1
    refine Eq.trans ?_ (h3.symm.trans h5)
    change O.map t.op (O.map w.op y) = O.map g.op x₀
    rw [← hy, ← ModuleCat.comp_apply, ← ModuleCat.comp_apply, ← O.map_comp, ← O.map_comp, ← op_comp,
      ← op_comp, hg]
  refine ⟨y, fun W w hw => hyR W w hw, fun y' hy' => ?_⟩
  apply h1' v hv
  exact (hy' v hRv).trans (hyR V v hRv).symm

variable [HasSheafify J (ModuleCat.{1} Λ)] [J.WEqualsLocallyBijective (ModuleCat.{1} Λ)]

/-- The augmentation of a presheaf to an injective resolution of the associated sheaf. -/
def aug (Q : InjectiveResolution ((presheafToSheaf J (ModuleCat.{1} Λ)).obj O)) :
    O ⟶ (Q.cocomplex.X 0).obj := toSheafify J O ≫ (Q.ι.f 0).hom

/-- **Sections of injective resolutions.** Assuming sheafification exists and inverts precisely the
locally bijective maps, let `O` be a sheaf of modules whose Čech complexes for the covering maps
are exact in positive degrees. Then an injective resolution of `O` is a resolution on every object.
-/
theorem isSectionwiseResolution_aug (hO : Presheaf.IsSheaf J O)
    (hG : ∀ {V U : C} (v : V ⟶ U) (hv : K.Cov v), (K.nerve v hv).Good O)
    (Q : InjectiveResolution ((presheafToSheaf J (ModuleCat.{1} Λ)).obj O)) :
    IsSectionwiseResolution (aug O Q) := by
  have : HasLimitsOfSize.{1, 1} (ModuleCat.{1} Λ) := ModuleCat.hasLimitsOfSize.{1, 1, 1, 0}
  have hiso : IsIso (toSheafify J O) := isIso_toSheafify J hO
  have hbij (U : C) : Function.Bijective ((toSheafify J O).app (op U)) := by
    have : IsIso ((toSheafify J O).app (op U)) := inferInstance
    exact ConcreteCategory.bijective_of_isIso _
  have hzero (U : C) (x : O.obj (op U)) : CoverData.sd Q.cocomplex 0 U ((aug O Q).app _ x) = 0 :=
    congrArg (fun f : (presheafToSheaf J (ModuleCat.{1} Λ)).obj O ⟶ Q.cocomplex.X 1 =>
      f.hom.app (op U) ((toSheafify J O).app _ x)) Q.ι_f_zero_comp_complex_d
  let G (U : C) : Sheaf J (ModuleCat.{1} Λ) ⥤ ModuleCat.{1} Λ :=
    sheafToPresheaf J _ ⋙ (evaluation Cᵒᵖ (ModuleCat.{1} Λ)).obj (op U)
  let S : ShortComplex (Sheaf J (ModuleCat.{1} Λ)) :=
    ShortComplex.mk (Q.ι.f 0) (Q.cocomplex.d 0 1) Q.ι_f_zero_comp_complex_d
  have hinj (U : C) (x : O.obj (op U)) (hx : (aug O Q).app _ x = 0) : x = 0 := by
    have h1 : Mono ((G U).map (Q.ι.f 0)) := inferInstance
    rw [ModuleCat.mono_iff_injective] at h1
    have h2 : (toSheafify J O).app (op U) x = 0 :=
      h1 (hx.trans (map_zero ((G U).map (Q.ι.f 0)).hom).symm)
    exact (hbij U).1 (h2.trans (map_zero ((toSheafify J O).app (op U)).hom).symm)
  have hex (U : C) (y : (Q.cocomplex.X 0).obj.obj (op U))
      (hy : CoverData.sd Q.cocomplex 0 U y = 0) : ∃ x, (aug O Q).app _ x = y := by
    have h1 : (S.map (G U)).Exact :=
      Q.exact₀.map_of_mono_of_preservesKernel (G U) inferInstance inferInstance
    rw [ShortComplex.moduleCat_exact_iff] at h1
    obtain ⟨x, hx⟩ := h1 y hy
    obtain ⟨x, rfl⟩ := (hbij U).2 x
    exact ⟨x, hx⟩
  refine ⟨hzero, hinj, hex, fun q U y hy => ?_⟩
  refine CoverData.exact_sections (K := K) (I := Q.cocomplex) (fun q => Q.injective q)
    (fun q => Q.cocomplex_exactAt_succ q) (fun {V U} v hv a x hdx hx => ?_) q y hy
  let N := K.nerve v hv
  obtain ⟨x, rfl⟩ := hex _ x hdx
  obtain ⟨z, hz⟩ := hG v hv a x (hinj _ _ (by rw [← N.cd_naturality]; exact hx))
  exact ⟨(aug O Q).app _ z, hzero _ z, by rw [N.cd_naturality, hz]⟩

end Sheafification

end MathlibExt.CrystallineComparison.Internal

end
