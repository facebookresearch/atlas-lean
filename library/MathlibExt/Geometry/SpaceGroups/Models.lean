/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.Euclidean.Crystallographic.Wallpaper.IntegralGroup
public import MathlibExt.Geometry.SpaceGroups.LatticeAction
import MathlibExt.Geometry.SpaceGroups.Cocycles
import MathlibExt.Geometry.SpaceGroups.Frames
import MathlibExt.Geometry.SpaceGroups.PointGroups
import MathlibExt.Geometry.SpaceGroups.Separation

/-!
# The 230 groups of the catalogue

`rowGroup i` is the group of affine maps of `ℝ³` that belongs to row `i` of `rowTable`.

## Main results

* `exists_conjBy_eq_rowGroup`: every crystallographic group of `ℝ³` is conjugate to one of these
  groups by an affine map whose linear part has positive determinant.
* `eq_of_conjBy_rowGroup`: the groups of two different rows are not conjugate by such a map.
* `exists_isCrystallographicGroup`: each of these groups is conjugate by such a map to a
  crystallographic group of isometries.
* `exists_conjBy_rowGroup_mirrorRow`: the groups of the rows `i` and `mirrorRow i` are conjugate by
  an affine map whose linear part has negative determinant.
* `forall_det_pos_iff`: the linear parts of all elements of `rowGroup i` have positive determinant
  if and only if `i < 54` or `219 ≤ i`.
-/

@[expose] public section

open MathlibExt.Geometry.CrystallographicShared Module
open MathlibExt.Geometry.Wallpaper (conjBy conjBy_mul conjBy_one mem_conjBy toAff toAffHom)

namespace MathlibExt.Geometry.SpaceGroups

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

local notation "τ" => AffineEquiv.constVAdd ℝ (EuclideanSpace ℝ (Fin 3))

/-! ### Affine maps -/

/-- $g(x + y) = A x + g(y)$ for an affine map $g$ with linear part $A$. -/
private theorem apply_add (g : AffineGroup 3) (x y : ℝ³) : g (x + y) = g.linear x + g y :=
  g.map_vadd y x

/-- $g(x) = A x + g(0)$ for an affine map $g$ with linear part $A$. -/
private theorem apply_eq (g : AffineGroup 3) (x : ℝ³) : g x = g.linear x + g 0 := by
  simpa using apply_add g x 0

/-- $(g h)(0) = A\, h(0) + g(0)$ for affine maps $g$, $h$, where $A$ is the linear part of $g$. -/
private theorem mul_apply_zero (g h : AffineGroup 3) : (g * h) 0 = g.linear (h 0) + g 0 :=
  apply_eq g (h 0)

/-- The linear part of a product of affine maps is the product of their linear parts. -/
private theorem linear_mul (g h : AffineGroup 3) : (g * h).linear = g.linear * h.linear :=
  map_mul AffineEquiv.linearHom g h

/-- The linear part of the inverse of an affine map is the inverse of its linear part. -/
private theorem linear_inv (g : AffineGroup 3) : g⁻¹.linear = g.linear⁻¹ :=
  map_inv AffineEquiv.linearHom g

/-- If the affine maps $g$ and $h$ have the same linear part, $g h^{-1}$ is the translation by $g(0)
- h(0)$. -/
private theorem mul_inv_eq_constVAdd {g h : AffineGroup 3} (e : g.linear = h.linear) :
    g * h⁻¹ = τ (g 0 - h 0) := by
  rw [mul_inv_eq_iff_eq_mul]
  ext x : 1
  change g x = g 0 - h 0 + h x
  rw [apply_eq g x, apply_eq h x, e]
  abel

/-- The affine map $x \mapsto e(x) + w$ for a linear automorphism $e$ of $\mathbb{R}^3$ and $w \in
\mathbb{R}^3$. -/
private noncomputable def affineOf (e : ℝ³ ≃ₗ[ℝ] ℝ³) (w : ℝ³) : AffineGroup 3 :=
  τ w * e.toAffineEquiv

/-- The linear part of $x \mapsto e(x) + w$ is $e$. -/
private theorem linear_affineOf (e : ℝ³ ≃ₗ[ℝ] ℝ³) (w : ℝ³) : (affineOf e w).linear = e := by
  rw [affineOf, linear_mul]
  rfl

/-- The map $x \mapsto e(x) + w$ sends $0$ to $w$. -/
private theorem affineOf_zero (e : ℝ³ ≃ₗ[ℝ] ℝ³) (w : ℝ³) : affineOf e w 0 = w := by
  change w + e 0 = w
  rw [map_zero, add_zero]

/-! ### Groups given by integer matrices and translation parts -/

/-- The elements of the group $\Gamma$ are exactly the invertible affine maps $x \mapsto a x + c(a)
+ n$ with $a$ in the list $L$ of integer matrices and $n \in \mathbb{Z}^3$. -/
private def IsGivenBy (Γ : Subgroup (AffineGroup 3)) (L : List IntMat) (c : IntMat → ℝ³) : Prop :=
  ∀ g, g ∈ Γ ↔ ∃ a ∈ L, (g.linear : ℝ³ →ₗ[ℝ] ℝ³) = toLin a ∧ g 0 - c a ∈ intLattice

/-- Every matrix $a$ of the point group of a row `i < 230` has a right inverse in this point group.
-/
private theorem exists_mulMat_eq_oneMat {i : ℕ} (hi : i < 230) {a : IntMat}
    (ha : a ∈ rowMatrices i) : ∃ b ∈ rowMatrices i, mulMat a b = oneMat := by
  have hk := groupIndex_lt hi
  refine exists_mem_of_length_le (R := fun b c ↦ mulMat a b = c) (nodup_pointGroup hk) le_rfl
    (fun b hb ↦ ⟨_, mulMat_mem_pointGroup hk ha hb, rfl⟩) (fun b _ b' _ c h h' ↦ ?_) _
    (oneMat_mem_pointGroup hk)
  apply toLin_injective
  ext v : 1
  have h1 := congrArg (fun m ↦ toLin (adjMat a) (toLin m v)) (h.trans h'.symm)
  simp only [toLin_mulMat, toLin_adjMat_toLin] at h1
  refine smul_right_injective ℝ³ ?_ h1
  rcases detMat_eq_one_or_neg_one hk ha with h | h <;> simp [h]

/-- **The group of a row of the catalogue.** For `i < 230`, the group of the affine maps $x \mapsto
a x + c(a) + n$ of $\mathbb{R}^3$, where $a$ runs through the matrices of the point group of the
`i`-th row of `rowTable`, $c(a)$ is the translation part of $a$ in the row (`rowCocycle`), and $n$
runs through $\mathbb{Z}^3$. -/
noncomputable def rowGroup (i : Fin 230) : Subgroup (AffineGroup 3) where
  carrier := {g | ∃ a ∈ rowMatrices i, (g.linear : ℝ³ →ₗ[ℝ] ℝ³) = toLin a ∧
    g 0 - rowCocycle i a ∈ intLattice}
  one_mem' := by
    refine ⟨oneMat, oneMat_mem_pointGroup (groupIndex_lt i.2), ?_, ?_⟩
    · ext v : 1
      rw [toLin_oneMat]
      rfl
    · change 0 - _ ∈ _
      rw [zero_sub, neg_mem_iff]
      exact (isCocycle_rowCocycle i.2).apply_oneMat (oneMat_mem_pointGroup (groupIndex_lt i.2))
  mul_mem' := by
    rintro g h ⟨a, ha, hga, hg⟩ ⟨b, hb, hhb, hh⟩
    refine ⟨mulMat a b, mulMat_mem_pointGroup (groupIndex_lt i.2) ha hb, ?_, ?_⟩
    · ext v : 1
      rw [toLin_mulMat, ← hga, ← hhb, linear_mul]
      rfl
    · have h1 := isCocycle_rowCocycle i.2 a ha b hb
      have h2 := toLin_mem_intLattice a hh
      have e : g.linear (h 0) = toLin a (h 0) := LinearMap.congr_fun hga _
      rw [mul_apply_zero, e]
      convert add_mem (add_mem h2 hg) h1 using 1
      rw [map_sub]
      abel
  inv_mem' := by
    rintro g ⟨a, ha, hga, hg⟩
    obtain ⟨b, hb, hab⟩ := exists_mulMat_eq_oneMat i.2 ha
    have hl (v : ℝ³) : g⁻¹.linear v = toLin b v := by
      have h1 : g.linear (toLin b v) = v := by
        have := LinearMap.congr_fun hga (toLin b v)
        rw [← toLin_mulMat, hab, toLin_oneMat] at this
        exact this
      rw [linear_inv]
      exact (LinearEquiv.symm_apply_eq _).mpr h1.symm
    refine ⟨b, hb, LinearMap.ext hl, ?_⟩
    have hdet := detMat_eq_one_or_neg_one (groupIndex_lt i.2) ha
    rw [← toLin_mem_intLattice_iff hdet]
    have h1 := isCocycle_rowCocycle i.2 a ha b hb
    have h2 := (isCocycle_rowCocycle i.2).apply_oneMat (oneMat_mem_pointGroup (groupIndex_lt i.2))
    rw [hab] at h1
    have h3 : toLin a (g⁻¹ 0) = -g 0 := by
      have := mul_apply_zero g g⁻¹
      rw [mul_inv_cancel] at this
      have e : g.linear (g⁻¹ 0) = toLin a (g⁻¹ 0) := LinearMap.congr_fun hga _
      rw [e] at this
      exact eq_neg_of_add_eq_zero_left this.symm
    rw [map_sub, h3]
    convert neg_mem (add_mem (add_mem hg h1) h2) using 1
    abel

/-- The group of a row consists of the maps that its matrices and translation parts describe. -/
private theorem isGivenBy_rowGroup (i : Fin 230) :
    IsGivenBy (rowGroup i) (rowMatrices i) (rowCocycle i) := fun _ ↦ Iff.rfl

section Conjugation

variable {Γ : Subgroup (AffineGroup 3)} {L : List IntMat} {c : IntMat → ℝ³}

/-- If $\Gamma$ is given by $L$ and $c$, it contains the map $x \mapsto a x + c(a)$ for each $a \in
L$ of determinant $1$ or $-1$. -/
private theorem IsGivenBy.exists_mem (h : IsGivenBy Γ L c) {a : IntMat} (ha : a ∈ L)
    (hdet : detMat a = 1 ∨ detMat a = -1) :
    affineOf (toLinEquiv a hdet) (c a) ∈ Γ :=
  (h _).mpr ⟨a, ha, by rw [linear_affineOf]; rfl, by
    rw [affineOf_zero, sub_self]
    exact zero_mem _⟩

/-- $(\varphi g \varphi^{-1})(0) = A\, g(0) + \varphi(0) - B\, \varphi(0)$ for affine maps
$\varphi$, $g$, where $A$ is the linear part of $\varphi$ and $B$ that of $\varphi g \varphi^{-1}$.
-/
private theorem conj_apply_zero (φ g : AffineGroup 3) :
    (φ * g * φ⁻¹) 0 = φ.linear (g 0) + φ 0 - (φ * g * φ⁻¹).linear (φ 0) := by
  have h := mul_apply_zero (φ * g * φ⁻¹) φ
  rw [inv_mul_cancel_right, mul_apply_zero φ g] at h
  rw [h]
  abel

/-- If the linear parts of $\varphi$ and $g$ are the integer matrices $m$ and $a$, and $m a = b m$,
then the linear part of $\varphi g \varphi^{-1}$ is $b$. -/
private theorem linear_conj_eq {φ g : AffineGroup 3} {m a b : IntMat}
    (hφ : (φ.linear : ℝ³ →ₗ[ℝ] ℝ³) = toLin m) (hg : (g.linear : ℝ³ →ₗ[ℝ] ℝ³) = toLin a)
    (hab : mulMat m a = mulMat b m) :
    ((φ * g * φ⁻¹).linear : ℝ³ →ₗ[ℝ] ℝ³) = toLin b := by
  ext v : 1
  obtain ⟨u, rfl⟩ := φ.linear.surjective v
  have h1 (v : ℝ³) : φ.linear v = toLin m v := LinearMap.congr_fun hφ v
  rw [linear_mul, linear_mul, linear_inv]
  change φ.linear (g.linear (φ.linear.symm (φ.linear u))) = _
  rw [LinearEquiv.symm_apply_apply, h1, h1, ← toLin_mulMat, ← hab, toLin_mulMat]
  exact congrArg (toLin m) (LinearMap.congr_fun hg u)

/-- Let $\Gamma$ be given by a list $L$ without repetitions and a function $c$, and let $m$ be an
integer matrix of determinant $1$ or $-1$. If $\varphi \colon x \mapsto m x + w$ carries $L$ and $c$
to row `j` in the sense of `IsConjugation`, then $\varphi \Gamma \varphi^{-1}$ is the group of row
`j`. -/
private theorem conjBy_eq_rowGroup (h : IsGivenBy Γ L c) (hL : L.Nodup)
    {j : Fin 230} {m : IntMat} {w : ℝ³}
    (hm : detMat m = 1 ∨ detMat m = -1) (hc : IsConjugation L c j m w) :
    conjBy (affineOf (toLinEquiv m hm) w) Γ = rowGroup j := by
  let φ := affineOf (toLinEquiv m hm) w
  have hφ (v : ℝ³) : φ.linear v = toLin m v := by
    unfold φ
    rw [linear_affineOf]
    rfl
  have hφ0 : φ 0 = w := affineOf_zero _ _
  have key (g : AffineGroup 3) (a b : IntMat) (hga : (g.linear : ℝ³ →ₗ[ℝ] ℝ³) = toLin a)
      (hab : mulMat m a = mulMat b m) :
      ((φ * g * φ⁻¹).linear : ℝ³ →ₗ[ℝ] ℝ³) = toLin b ∧
        (φ * g * φ⁻¹) 0 = toLin m (g 0) + w - toLin b w := by
    have h1 := linear_conj_eq (LinearMap.ext hφ) hga hab
    refine ⟨h1, ?_⟩
    rw [conj_apply_zero, hφ, hφ0]
    exact congrArg (_ - ·) (LinearMap.congr_fun h1 w)
  have hsurj := exists_mem_of_length_le (R := fun a b ↦ mulMat m a = mulMat b m) hL
    hc.length_eq.symm.le (fun a ha ↦ by
      obtain ⟨b, hb, he, -⟩ := hc.exists_mem a ha
      exact ⟨b, hb, he⟩) fun a _ a' _ b h h' ↦ toLin_injective <| LinearMap.ext fun v ↦
        (toLinEquiv m hm).injective (by
          change toLin m _ = toLin m _
          rw [← toLin_mulMat, ← toLin_mulMat, h, h'])
  refine le_antisymm ?_ fun g hg ↦ ?_
  · rintro _ ⟨g, hg, rfl⟩
    obtain ⟨a, ha, hga, hd⟩ := (h g).mp hg
    obtain ⟨b, hb, hab, he⟩ := hc.exists_mem a ha
    obtain ⟨h1, h2⟩ := key g a b hga hab
    refine ⟨b, hb, h1, ?_⟩
    change (φ * g * φ⁻¹) 0 - _ ∈ _
    rw [h2]
    convert add_mem (toLin_mem_intLattice m hd) he using 1
    rw [map_sub]
    abel
  · obtain ⟨b, hb, hgb, hd⟩ := hg
    obtain ⟨a, ha, hab⟩ := hsurj b hb
    obtain ⟨b', hb', hab', he⟩ := hc.exists_mem a ha
    rw [mem_conjBy]
    change φ⁻¹ * g * φ ∈ Γ
    have hg' : φ * (φ⁻¹ * g * φ) * φ⁻¹ = g := by group
    have hbb' : b' = b := by
      refine toLin_injective (LinearMap.ext fun v ↦ ?_)
      obtain ⟨u, rfl⟩ := (toLinEquiv m hm).surjective v
      change toLin b' (toLin m u) = toLin b (toLin m u)
      rw [← toLin_mulMat, ← toLin_mulMat, ← hab, ← hab']
    subst hbb'
    have hlin : ((φ⁻¹ * g * φ).linear : ℝ³ →ₗ[ℝ] ℝ³) = toLin a := by
      ext v : 1
      apply (toLinEquiv m hm).injective
      change toLin m ((φ⁻¹ * g * φ).linear v) = toLin m (toLin a v)
      rw [← hφ, linear_mul, linear_mul, linear_inv]
      change φ.linear (φ.linear.symm (g.linear (φ.linear v))) = _
      rw [LinearEquiv.apply_symm_apply, hφ, ← toLin_mulMat, hab, toLin_mulMat]
      exact LinearMap.congr_fun hgb _
    refine (h _).mpr ⟨a, ha, hlin, ?_⟩
    rw [← toLin_mem_intLattice_iff hm, map_sub]
    have h2 := (key _ a b' hlin hab).2
    rw [hg'] at h2
    convert sub_mem hd he using 1
    rw [h2]
    abel

/-- Let $\Gamma$ be given by the matrices of an entry of `pointGroupTable` and a cocycle modulo
$\mathbb{Z}^3$ on them. The translation by $v$ lies in $\Gamma$ if and only if $v \in \mathbb{Z}^3$.
-/
private theorem mem_intLattice_iff_of_isGivenBy {k : ℕ} (hk : k < 73)
    (hc : IsCocycle (pointGroup k) c) (h : IsGivenBy Γ (pointGroup k) c) (v : ℝ³) :
    τ v ∈ Γ ↔ v ∈ intLattice := by
  have h1 := hc.apply_oneMat (oneMat_mem_pointGroup hk)
  have h0 : τ v 0 = v := add_zero v
  rw [h]
  constructor
  · rintro ⟨a, -, ha, hv⟩
    have : a = oneMat := toLin_injective (by
      rw [← ha]
      ext u : 1
      rw [toLin_oneMat]
      rfl)
    rw [this, h0] at hv
    simpa using add_mem hv h1
  · exact fun hv ↦ ⟨oneMat, oneMat_mem_pointGroup hk, LinearMap.ext fun u ↦ (toLin_oneMat u).symm,
      by rw [h0]; exact sub_mem hv h1⟩

end Conjugation

/-! ### Conjugations between the groups of the catalogue -/

/-- The translation by $v$ lies in the group of a row if and only if $v \in \mathbb{Z}^3$. -/
private theorem constVAdd_mem_rowGroup (i : Fin 230) (v : ℝ³) :
    τ v ∈ rowGroup i ↔ v ∈ intLattice :=
  mem_intLattice_iff_of_isGivenBy (groupIndex_lt i.2) (isCocycle_rowCocycle i.2)
    (isGivenBy_rowGroup i) v

/-- If $\varphi$ conjugates the group of row `i` to that of row `j`, its linear part maps
$\mathbb{Z}^3$ into itself. -/
private theorem linear_mem_intLattice {i j : Fin 230} {φ : AffineGroup 3}
    (h : conjBy φ (rowGroup i) = rowGroup j) {v : ℝ³} (hv : v ∈ intLattice) :
    φ.linear v ∈ intLattice := by
  rw [← constVAdd_mem_rowGroup j, ← h, ← AffineEquiv.mul_constVAdd_mul_inv]
  exact ⟨_, (constVAdd_mem_rowGroup i v).mpr hv, rfl⟩

/-- A linear map of $\mathbb{R}^3$ that sends the standard basis to the integer vectors $x$, $y$,
$z$ is given by the integer matrix with these columns. -/
private theorem eq_toLin {f : ℝ³ →ₗ[ℝ] ℝ³} {x y z : IntVec} (hx : f (toVec (1, 0, 0)) = toVec x)
    (hy : f (toVec (0, 1, 0)) = toVec y) (hz : f (toVec (0, 0, 1)) = toVec z) :
    f = toLin (x, y, z) := by
  refine LinearMap.ext fun v ↦ ?_
  have hv : v = v 0 • toVec (1, 0, 0) + v 1 • toVec (0, 1, 0) + v 2 • toVec (0, 0, 1) := by
    ext i
    fin_cases i <;> simp [toVec]
  rw [hv]
  simp only [map_add, map_smul, hx, hy, hz, toLin_toVec]
  simp [mulVec]

/-- A linear map of $\mathbb{R}^3$ that maps $\mathbb{Z}^3$ into itself is given by an integer
matrix. -/
private theorem exists_eq_toLin {f : ℝ³ →ₗ[ℝ] ℝ³} (hf : ∀ v ∈ intLattice, f v ∈ intLattice) :
    ∃ m, f = toLin m := by
  obtain ⟨x, hx⟩ := exists_toVec_eq (hf _ (toVec_mem_intLattice (1, 0, 0)))
  obtain ⟨y, hy⟩ := exists_toVec_eq (hf _ (toVec_mem_intLattice (0, 1, 0)))
  obtain ⟨z, hz⟩ := exists_toVec_eq (hf _ (toVec_mem_intLattice (0, 0, 1)))
  exact ⟨_, eq_toLin hx.symm hy.symm hz.symm⟩

/-- An integer matrix with a right inverse with integer entries has determinant $1$ or $-1$. -/
private theorem detMat_eq_of_mulMat_eq_oneMat {a b : IntMat} (h : mulMat a b = oneMat) :
    detMat a = 1 ∨ detMat a = -1 :=
  Int.eq_one_or_neg_one_of_mul_eq_one ((detMat_mulMat a b).symm.trans (congrArg detMat h))

/-- If $\varphi \Gamma \varphi^{-1} = \Gamma'$, then $\varphi^{-1} \Gamma' \varphi = \Gamma$. -/
private theorem conjBy_inv {Γ Γ' : Subgroup (AffineGroup 3)} {φ : AffineGroup 3}
    (h : conjBy φ Γ = Γ') : conjBy φ⁻¹ Γ' = Γ := by
  rw [← h, ← conjBy_mul, inv_mul_cancel, conjBy_one]

/-- If $\varphi$ conjugates the group of row `i` to that of row `j`, its linear part is given by an
integer matrix of determinant $1$ or $-1$. -/
private theorem exists_eq_toLin_of_conjBy {i j : Fin 230} {φ : AffineGroup 3}
    (h : conjBy φ (rowGroup i) = rowGroup j) :
    ∃ m, (detMat m = 1 ∨ detMat m = -1) ∧ (φ.linear : ℝ³ →ₗ[ℝ] ℝ³) = toLin m := by
  obtain ⟨m, hm⟩ := exists_eq_toLin (f := φ.linear) fun v hv ↦ linear_mem_intLattice h hv
  obtain ⟨n, hn⟩ := exists_eq_toLin (f := (φ⁻¹).linear) fun v hv ↦
    linear_mem_intLattice (conjBy_inv h) hv
  refine ⟨m, detMat_eq_of_mulMat_eq_oneMat (b := n) (toLin_injective ?_), hm⟩
  ext v : 1
  rw [toLin_mulMat, toLin_oneMat, ← hm, ← hn, linear_inv]
  exact φ.linear.apply_symm_apply v

/-- Let $\varphi$ conjugate the group of row `i` to that of row `j`, let its linear part be the
integer matrix $m$, and let $a$ be a matrix of the point group of row `i` with translation part
$c(a)$. The point group of row `j` contains a matrix $b$, with translation part $d(b)$, such that $m
a = b m$ and $m\, c(a) + \varphi(0) - (b\, \varphi(0) + d(b)) \in \mathbb{Z}^3$. -/
private theorem exists_mem_rowMatrices_of_conjBy {i j : Fin 230} {φ : AffineGroup 3}
    (h : conjBy φ (rowGroup i) = rowGroup j) {m : IntMat}
    (hm : (φ.linear : ℝ³ →ₗ[ℝ] ℝ³) = toLin m) {a : IntMat} (ha : a ∈ rowMatrices i) :
    ∃ b ∈ rowMatrices j, mulMat m a = mulMat b m ∧
      toLin m (rowCocycle i a) + φ 0 - (toLin b (φ 0) + rowCocycle j b) ∈ intLattice := by
  let g := affineOf (toLinEquiv a (detMat_eq_one_or_neg_one (groupIndex_lt i.2) ha))
    (rowCocycle i a)
  have hg : φ * g * φ⁻¹ ∈ rowGroup j := by
    rw [← h]
    exact ⟨g, (isGivenBy_rowGroup i).exists_mem ha _, rfl⟩
  obtain ⟨b, hb, hgb, hd⟩ := hg
  refine ⟨b, hb, toLin_injective (LinearMap.ext fun v ↦ ?_), ?_⟩
  · have h1 := LinearMap.congr_fun hgb (φ.linear v)
    rw [linear_mul, linear_mul, linear_inv] at h1
    change φ.linear (g.linear (φ.linear.symm (φ.linear v))) = _ at h1
    rw [LinearEquiv.symm_apply_apply, linear_affineOf] at h1
    rw [toLin_mulMat, toLin_mulMat, ← hm]
    exact h1
  · have h1 : (φ * g * φ⁻¹).linear (φ 0) = toLin b (φ 0) := LinearMap.congr_fun hgb _
    have h2 : φ.linear (g 0) = toLin m (rowCocycle i a) := by
      rw [← hm]
      exact congrArg φ.linear (affineOf_zero _ _)
    rw [conj_apply_zero, h1, h2] at hd
    rwa [← sub_sub]

/-- If an affine map conjugates the group of row `i` to that of row `j`, the point group of row `i`
has at most as many matrices as that of row `j`. -/
private theorem length_rowMatrices_le {i j : Fin 230} {φ : AffineGroup 3}
    (h : conjBy φ (rowGroup i) = rowGroup j) : (rowMatrices i).length ≤ (rowMatrices j).length := by
  obtain ⟨m, hdet, hm⟩ := exists_eq_toLin_of_conjBy h
  choose! f hf using fun a ha ↦ exists_mem_rowMatrices_of_conjBy h hm (a := a) ha
  refine (List.length_map f).symm.trans_le (List.Subperm.length_le (List.Nodup.subperm ?_ ?_))
  · refine (nodup_pointGroup (groupIndex_lt i.2)).map_on fun a ha b hb he ↦ ?_
    refine toLin_injective (LinearMap.ext fun v ↦ (toLinEquiv m hdet).injective ?_)
    change toLin m _ = toLin m _
    rw [← toLin_mulMat, ← toLin_mulMat, (hf a ha).2.1, (hf b hb).2.1, he]
  · intro b hb
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hb
    exact (hf a ha).1

/-- **Different groups of the catalogue are not conjugate by an orientation-preserving affine map.**
Let $\Gamma_i$ and $\Gamma_j$ be the groups of the rows `i` and `j` (`rowGroup`). If $\varphi
\Gamma_i \varphi^{-1} = \Gamma_j$ for an invertible affine map $\varphi$ of $\mathbb{R}^3$ whose
linear part has positive determinant, then $i = j$. -/
theorem eq_of_conjBy_rowGroup {i j : Fin 230} {φ : AffineGroup 3}
    (hφ : 0 < LinearMap.det (φ.linear : ℝ³ →ₗ[ℝ] ℝ³)) (h : conjBy φ (rowGroup i) = rowGroup j) :
    i = j := by
  obtain ⟨m, hdet, hm⟩ := exists_eq_toLin_of_conjBy h
  have hm1 : detMat m = 1 := by
    refine hdet.resolve_right fun hn ↦ ?_
    rw [hm, det_toLin, hn] at hφ
    norm_num at hφ
  exact Fin.ext (eq_of_isConjugation i.2 j.2 hm1 (w := φ 0)
    ⟨le_antisymm (length_rowMatrices_le h) (length_rowMatrices_le (conjBy_inv h)),
      fun a ha ↦ exists_mem_rowMatrices_of_conjBy h hm ha⟩)

/-- **Mirror images in the catalogue.** For each row `i` there is an invertible affine map $\varphi$
of $\mathbb{R}^3$ whose linear part has negative determinant and which conjugates the group of row
`i` to the group of row `mirrorRow i`: $\varphi \Gamma_i \varphi^{-1} = \Gamma_{i'}$ with $i'$ =
`mirrorRow i`. -/
theorem exists_conjBy_rowGroup_mirrorRow (i : Fin 230) : ∃ φ : AffineGroup 3,
    LinearMap.det (φ.linear : ℝ³ →ₗ[ℝ] ℝ³) < 0 ∧
      conjBy φ (rowGroup i) = rowGroup ⟨mirrorRow i, mirrorRow_lt i.2⟩ := by
  obtain ⟨m, w, hm, h⟩ := exists_mirror_isConjugation i.2
  refine ⟨affineOf (toLinEquiv m (Or.inr hm)) w, ?_, conjBy_eq_rowGroup (isGivenBy_rowGroup i)
    (nodup_pointGroup (groupIndex_lt i.2)) (j := ⟨mirrorRow i, mirrorRow_lt i.2⟩) _ h⟩
  rw [linear_affineOf]
  change LinearMap.det (toLin m) < 0
  rw [det_toLin, hm]
  norm_num

/-- **The orientation-preserving groups of the catalogue.** The linear parts of all elements of the
group of row `i` have positive determinant if and only if `i < 54` or `219 ≤ i`. -/
theorem forall_det_pos_iff (i : Fin 230) :
    (∀ g ∈ rowGroup i, 0 < LinearMap.det (g.linear : ℝ³ →ₗ[ℝ] ℝ³)) ↔
      i.val < 54 ∨ 219 ≤ i.val := by
  rw [← forall_detMat_pos_iff i.2]
  constructor
  · intro h a ha
    have h1 := h _ ((isGivenBy_rowGroup i).exists_mem ha
      (detMat_eq_one_or_neg_one (groupIndex_lt i.2) ha))
    rw [linear_affineOf] at h1
    change 0 < LinearMap.det (toLin a) at h1
    rw [det_toLin] at h1
    exact_mod_cast h1
  · rintro h g ⟨a, ha, hga, -⟩
    rw [hga, det_toLin]
    exact_mod_cast h a ha

/-! ### Every crystallographic group is conjugate to a group of the catalogue -/

/-- Each of the five lists of `frames`, together with the opposites of its vectors, contains the
standard basis. -/
private theorem basis_mem_signedVecs {r : List IntVec} (hr : r ∈ frames) :
    (1, 0, 0) ∈ signedVecs r ∧ (0, 1, 0) ∈ signedVecs r ∧ (0, 0, 1) ∈ signedVecs r := by
  simp only [frames, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl <;> simp [signedVecs]

/-- The determinant of the linear part of a product of affine maps is the product of the
determinants of their linear parts. -/
private theorem det_linear_mul (g h : AffineGroup 3) :
    LinearMap.det ((g * h).linear : ℝ³ →ₗ[ℝ] ℝ³) =
      LinearMap.det (g.linear : ℝ³ →ₗ[ℝ] ℝ³) * LinearMap.det (h.linear : ℝ³ →ₗ[ℝ] ℝ³) := by
  rw [linear_mul, ← LinearMap.det_comp]
  rfl

/-- Let $\Gamma$ be a group of invertible affine maps of $\mathbb{R}^3$ whose translations are
exactly those by vectors of $\mathbb{Z}^3$ and whose linear parts are exactly the matrices of an
entry of `pointGroupTable`. Then $\Gamma$ is given by these matrices and some cocycle modulo
$\mathbb{Z}^3$ on them. -/
private theorem exists_isGivenBy {Γ : Subgroup (AffineGroup 3)} {k : ℕ} (hk : k < 73)
    (htr : ∀ v, τ v ∈ Γ ↔ v ∈ intLattice)
    (h1 : ∀ g ∈ Γ, ∃ b ∈ pointGroup k, (g.linear : ℝ³ →ₗ[ℝ] ℝ³) = toLin b)
    (h2 : ∀ b ∈ pointGroup k, ∃ g ∈ Γ, (g.linear : ℝ³ →ₗ[ℝ] ℝ³) = toLin b) :
    ∃ c, IsCocycle (pointGroup k) c ∧ IsGivenBy Γ (pointGroup k) c := by
  choose! f hfΓ hf using h2
  have hdiff {g h : AffineGroup 3} (hg : g ∈ Γ) (hh : h ∈ Γ) (e : g.linear = h.linear) :
      g 0 - h 0 ∈ intLattice := by
    rw [← htr, ← mul_inv_eq_constVAdd e]
    exact Γ.mul_mem hg (Γ.inv_mem hh)
  refine ⟨fun b ↦ f b 0, fun a ha b hb ↦ ?_, fun g ↦ ⟨fun hg ↦ ?_, ?_⟩⟩
  · have hab := mulMat_mem_pointGroup hk ha hb
    have h3 := hdiff (Γ.mul_mem (hfΓ a ha) (hfΓ b hb)) (hfΓ _ hab)
      (LinearEquiv.toLinearMap_injective (by
        ext v : 1
        rw [hf _ hab, toLin_mulMat, ← hf a ha, ← hf b hb, linear_mul]
        rfl))
    rw [mul_apply_zero] at h3
    have h4 : (f a).linear (f b 0) = toLin a (f b 0) := LinearMap.congr_fun (hf a ha) _
    rwa [h4] at h3
  · obtain ⟨b, hb, hgb⟩ := h1 g hg
    exact ⟨b, hb, hgb, hdiff hg (hfΓ b hb)
      (LinearEquiv.toLinearMap_injective (hgb.trans (hf b hb).symm))⟩
  · rintro ⟨b, hb, hgb, hd⟩
    have h3 := mul_inv_eq_constVAdd
      (LinearEquiv.toLinearMap_injective (hgb.trans (hf b hb).symm))
    rw [mul_inv_eq_iff_eq_mul] at h3
    rw [h3]
    exact Γ.mul_mem ((htr _).mpr hd) (hfΓ b hb)

/-- **The catalogue is complete.** Let $G$ be a crystallographic group of isometries of
$\mathbb{R}^3$: it is discrete and contains translations by three linearly independent vectors. Some
invertible affine map $\varphi$ of $\mathbb{R}^3$ whose linear part has positive determinant
conjugates $G$, seen as a group of affine maps, to the group of one of the 230 rows of the catalogue
(`rowGroup`). -/
theorem exists_conjBy_eq_rowGroup {G : Subgroup (EuclideanIsom 3)}
    (hG : IsCrystallographicGroup G) : ∃ (i : Fin 230) (φ : AffineGroup 3),
      0 < LinearMap.det (φ.linear : ℝ³ →ₗ[ℝ] ℝ³) ∧ conjBy φ (toAff G) = rowGroup i := by
  obtain ⟨r, hr, C, hC, hCv, hCg⟩ := exists_frame hG
  let Γ := conjBy C.toAffineEquiv (toAff G)
  have hlin (g : AffineGroup 3) (hg : g ∈ Γ) (x : IntVec) (hx : x ∈ signedVecs r) :
      ∃ y ∈ signedVecs r, g.linear (toVec x) = toVec y := by
    obtain ⟨_, ⟨g, hg, rfl⟩, rfl⟩ := hg
    obtain ⟨y, hy, he⟩ := hCg g hg x hx
    exact ⟨y, hy, he⟩
  have htr (v : ℝ³) : τ v ∈ Γ ↔ v ∈ intLattice := by
    have h1 : C.toAffineEquiv⁻¹ * τ v * C.toAffineEquiv = τ (C.symm v) := by
      rw [AffineEquiv.inv_mul_constVAdd_mul]
      rfl
    rw [mem_conjBy, h1]
    have h2 : τ (C.symm v) ∈ toAff G ↔ AffineIsometryEquiv.constVAdd ℝ ℝ³ (C.symm v) ∈ G := by
      constructor
      · rintro ⟨g, hg, he⟩
        have : g = AffineIsometryEquiv.constVAdd ℝ ℝ³ (C.symm v) := by
          ext x : 1
          exact congrArg (fun f : AffineGroup 3 ↦ f x) he
        exact this ▸ hg
      · exact fun h ↦ ⟨_, h, rfl⟩
    rw [h2, hCv, LinearEquiv.apply_symm_apply]
  have hmat (g : AffineGroup 3) (hg : g ∈ Γ) : ∃ a, (g.linear : ℝ³ →ₗ[ℝ] ℝ³) = toLin a ∧
      ∀ v ∈ signedVecs r, mulVec a v ∈ signedVecs r := by
    obtain ⟨b₁, b₂, b₃⟩ := basis_mem_signedVecs hr
    obtain ⟨x, -, hx⟩ := hlin g hg _ b₁
    obtain ⟨y, -, hy⟩ := hlin g hg _ b₂
    obtain ⟨z, -, hz⟩ := hlin g hg _ b₃
    have h1 : (g.linear : ℝ³ →ₗ[ℝ] ℝ³) = toLin (x, y, z) := eq_toLin hx hy hz
    refine ⟨_, h1, fun v hv ↦ ?_⟩
    obtain ⟨u, hu, he⟩ := hlin g hg v hv
    have h2 : toLin (x, y, z) (toVec v) = toVec u := h1 ▸ he
    rw [toLin_toVec] at h2
    exact toVec_injective h2 ▸ hu
  let P (a : IntMat) : Prop := ∃ g ∈ Γ, (g.linear : ℝ³ →ₗ[ℝ] ℝ³) = toLin a
  have hPmul (a b : IntMat) (ha : P a) (hb : P b) : P (mulMat a b) := by
    obtain ⟨g, hg, hga⟩ := ha
    obtain ⟨h, hh, hhb⟩ := hb
    refine ⟨g * h, Γ.mul_mem hg hh, LinearMap.ext fun v ↦ ?_⟩
    rw [toLin_mulMat, ← hga, ← hhb, linear_mul]
    rfl
  obtain ⟨k, hk, m, hm, hm₁, hm₂⟩ := exists_conj_pointGroup hr (P := P)
    ⟨1, Γ.one_mem, LinearMap.ext fun v ↦ (toLin_oneMat v).symm⟩ hPmul
    (fun a ha ↦ by
      refine ⟨?_, ?_⟩
      · obtain ⟨g, hg, hga⟩ := ha
        obtain ⟨b, hgb, -⟩ := hmat g⁻¹ (Γ.inv_mem hg)
        refine detMat_eq_of_mulMat_eq_oneMat (b := b) (toLin_injective (LinearMap.ext fun v ↦ ?_))
        rw [toLin_mulMat, toLin_oneMat, ← hga, ← hgb, linear_inv]
        exact g.linear.apply_symm_apply v
      · obtain ⟨g, hg, hga⟩ := ha
        obtain ⟨b, hgb, hb⟩ := hmat g hg
        obtain rfl := toLin_injective (hga.symm.trans hgb)
        exact fun v hv ↦ hb v (List.mem_append_left _ hv))
  let ψ := affineOf (toLinEquiv m (Or.inl hm)) 0
  have hψ : (ψ.linear : ℝ³ →ₗ[ℝ] ℝ³) = toLin m := by
    unfold ψ
    rw [linear_affineOf]
    rfl
  have htr₂ (v : ℝ³) : τ v ∈ conjBy ψ Γ ↔ v ∈ intLattice := by
    rw [mem_conjBy, AffineEquiv.inv_mul_constVAdd_mul, htr,
      ← toLin_mem_intLattice_iff (Or.inl hm), ← hψ]
    exact iff_of_eq (congrArg (· ∈ intLattice) (ψ.linear.apply_symm_apply v))
  obtain ⟨c, hc, hΓc⟩ := exists_isGivenBy (Γ := conjBy ψ Γ) hk htr₂ (by
      rintro _ ⟨g, hg, rfl⟩
      obtain ⟨a, hga, -⟩ := hmat g hg
      obtain ⟨b, hb, hab⟩ := hm₁ a ⟨g, hg, hga⟩
      exact ⟨b, hb, linear_conj_eq hψ hga hab⟩) (by
    intro b hb
    obtain ⟨a, ⟨g, hg, hga⟩, hab⟩ := hm₂ b hb
    exact ⟨_, ⟨g, hg, rfl⟩, linear_conj_eq hψ hga hab⟩)
  obtain ⟨j, hj, m', w, hm', hc'⟩ := exists_isConjugation hk hc
  refine ⟨⟨j, hj⟩, affineOf (toLinEquiv m' (Or.inl hm')) w * (ψ * C.toAffineEquiv), ?_, ?_⟩
  · have h1 : LinearMap.det ((affineOf (toLinEquiv m' (Or.inl hm')) w).linear : ℝ³ →ₗ[ℝ] ℝ³) =
        1 := by
      rw [linear_affineOf]
      change LinearMap.det (toLin m') = 1
      rw [det_toLin, hm', Int.cast_one]
    rw [det_linear_mul, det_linear_mul, h1, hψ, det_toLin, hm, Int.cast_one, one_mul, one_mul]
    exact hC
  · rw [conjBy_mul, conjBy_mul]
    exact conjBy_eq_rowGroup hΓc (nodup_pointGroup hk) (j := ⟨j, hj⟩) _ hc'

/-! ### The groups of the catalogue are crystallographic -/

/-- For a finite group $P$ of linear automorphisms of $\mathbb{R}^3$ there is a linear automorphism
$C$ of $\mathbb{R}^3$ such that $\lVert C p v \rVert = \lVert C v \rVert$ for all $p \in P$ and $v
\in \mathbb{R}^3$. -/
private theorem exists_norm_eq (P : Subgroup (ℝ³ ≃ₗ[ℝ] ℝ³)) [Finite P] :
    ∃ C : ℝ³ ≃ₗ[ℝ] ℝ³, ∀ p ∈ P, ∀ v, ‖C (p v)‖ = ‖C v‖ := by
  classical
  let _ := Fintype.ofFinite P
  let W := PiLp 2 fun _ : P ↦ ℝ³
  let F : ℝ³ →ₗ[ℝ] W :=
    { toFun := fun v ↦ WithLp.toLp 2 fun p : P ↦ p.val v
      map_add' := fun v w ↦ by
        ext p : 1
        exact map_add p.val v w
      map_smul' := fun t v ↦ by
        ext p : 1
        exact map_smul p.val t v }
  have hF : Function.Injective F := fun v w h ↦ congrArg (fun x : W ↦ x (1 : P)) h
  let e := LinearEquiv.ofInjective F hF
  have hr : finrank ℝ (LinearMap.range F) = 3 := by
    rw [← e.finrank_eq]
    simp
  let b := (stdOrthonormalBasis ℝ (LinearMap.range F)).reindex (finCongr hr)
  have hnorm (v : ℝ³) : ‖b.repr (e v)‖ = ‖F v‖ := b.repr.norm_map (e v)
  refine ⟨e.trans b.repr.toLinearEquiv, fun p hp v ↦ ?_⟩
  change ‖b.repr (e (p v))‖ = ‖b.repr (e v)‖
  rw [hnorm, hnorm, ← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), PiLp.norm_sq_eq_of_L2,
    PiLp.norm_sq_eq_of_L2]
  exact Equiv.sum_comp (Equiv.mulRight (⟨p, hp⟩ : P)) fun q : P ↦ ‖q.val v‖ ^ 2

/-- Only finitely many points of $\mathbb{Z}^3$ have norm at most $r$. -/
private theorem finite_intLattice_inter (r : ℝ) : {v : ℝ³ | v ∈ intLattice ∧ ‖v‖ ≤ r}.Finite := by
  obtain ⟨K, hK⟩ := exists_nat_ge r
  refine (((Finset.Icc (-K : ℤ) K ×ˢ Finset.Icc (-K : ℤ) K ×ˢ Finset.Icc (-K : ℤ) K :
    Finset IntVec) : Set IntVec).toFinite.image toVec).subset ?_
  rintro v ⟨hv, hvr⟩
  obtain ⟨x, rfl⟩ := exists_toVec_eq hv
  have hbound (n : ℤ) (i : Fin 3) (hn : toVec x i = n) : n ∈ Finset.Icc (-K : ℤ) K := by
    have h := (PiLp.norm_apply_le (toVec x) i).trans (hvr.trans hK)
    rw [hn, Real.norm_eq_abs] at h
    obtain ⟨h₁, h₂⟩ := abs_le.mp h
    exact Finset.mem_Icc.mpr ⟨by exact_mod_cast h₁, by exact_mod_cast h₂⟩
  refine ⟨x, ?_, rfl⟩
  simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe]
  exact ⟨hbound _ 0 rfl, hbound _ 1 rfl, hbound _ 2 rfl⟩

/-- Only finitely many elements $g$ of the group of a row satisfy $\lVert g(0) \rVert \le r$. -/
private theorem finite_rowGroup_inter (i : Fin 230) (r : ℝ) :
    {g : AffineGroup 3 | g ∈ rowGroup i ∧ ‖g 0‖ ≤ r}.Finite := by
  have : Finite {a // a ∈ rowMatrices i} := (List.finite_toSet _).to_subtype
  refine (Set.finite_iUnion fun a : {a // a ∈ rowMatrices i} ↦
    (finite_intLattice_inter (r + ‖rowCocycle i a‖)).image fun v ↦
      affineOf (toLinEquiv a (detMat_eq_one_or_neg_one (groupIndex_lt i.2) a.2))
        (v + rowCocycle i a)).subset ?_
  rintro g ⟨⟨a, ha, hga, hg⟩, hgr⟩
  refine Set.mem_iUnion.mpr ⟨⟨a, ha⟩, g 0 - rowCocycle i a,
    ⟨hg, (norm_sub_le _ _).trans (by gcongr)⟩, ?_⟩
  ext x : 1
  dsimp only
  rw [apply_eq, linear_affineOf, affineOf_zero, sub_add_cancel, apply_eq g x]
  exact congrArg (· + g 0) (LinearMap.congr_fun hga x).symm

/-- The linear parts of the elements of the group of a row form a finite group. -/
private theorem finite_map_linearHom (i : Fin 230) :
    Finite ((rowGroup i).map (AffineEquiv.linearHom : AffineGroup 3 →* ℝ³ ≃ₗ[ℝ] ℝ³)) := by
  have : Finite {a // a ∈ rowMatrices i} := (List.finite_toSet _).to_subtype
  refine Set.Finite.to_subtype ((Set.finite_range fun a : {a // a ∈ rowMatrices i} ↦
    toLinEquiv a (detMat_eq_one_or_neg_one (groupIndex_lt i.2) a.2)).subset ?_)
  rintro _ ⟨g, ⟨a, ha, hga, -⟩, rfl⟩
  exact ⟨⟨a, ha⟩, LinearEquiv.toLinearMap_injective hga.symm⟩

/-- **Every group of the catalogue is realized by isometries.** For each row `i` there are a
crystallographic group $G$ of isometries of $\mathbb{R}^3$, that is, a discrete one that contains
translations by three linearly independent vectors, and an invertible affine map $\varphi$ of
$\mathbb{R}^3$ whose linear part has positive determinant such that $\varphi$ conjugates $G$, seen
as a group of affine maps, to the group of row `i` (`rowGroup`). -/
theorem exists_isCrystallographicGroup (i : Fin 230) : ∃ G : Subgroup (EuclideanIsom 3),
    IsCrystallographicGroup G ∧ ∃ φ : AffineGroup 3,
      0 < LinearMap.det (φ.linear : ℝ³ →ₗ[ℝ] ℝ³) ∧ conjBy φ (toAff G) = rowGroup i := by
  have := finite_map_linearHom i
  obtain ⟨C, hdet, hC⟩ : ∃ C : ℝ³ ≃ₗ[ℝ] ℝ³, 0 < LinearMap.det (C.symm : ℝ³ →ₗ[ℝ] ℝ³) ∧
      ∀ g ∈ rowGroup i, ∀ v, ‖C (g.linear v)‖ = ‖C v‖ := by
    obtain ⟨C, hC⟩ := exists_norm_eq ((rowGroup i).map AffineEquiv.linearHom)
    have hC' (g : AffineGroup 3) (hg : g ∈ rowGroup i) (v : ℝ³) : ‖C (g.linear v)‖ = ‖C v‖ :=
      hC _ ⟨g, hg, rfl⟩ v
    rcases lt_or_gt_of_ne (LinearEquiv.isUnit_det' C.symm).ne_zero with hneg | hpos
    · refine ⟨C.trans (LinearEquiv.neg ℝ), ?_, fun g hg v ↦ ?_⟩
      · have : ((C.trans (LinearEquiv.neg ℝ)).symm : ℝ³ →ₗ[ℝ] ℝ³) =
            (-1 : ℝ) • (C.symm : ℝ³ →ₗ[ℝ] ℝ³) := by
          ext v : 1
          change (C.trans (LinearEquiv.neg ℝ)).symm v = (-1 : ℝ) • C.symm v
          rw [LinearEquiv.symm_apply_eq]
          change v = -C ((-1 : ℝ) • C.symm v)
          rw [map_smul, LinearEquiv.apply_symm_apply, neg_one_smul, neg_neg]
        rw [this, LinearMap.det_smul, finrank_euclideanSpace_fin]
        linarith
      · change ‖-C (g.linear v)‖ = ‖-C v‖
        rw [norm_neg, norm_neg, hC' g hg]
    · exact ⟨C, hpos, hC'⟩
  let A : AffineGroup 3 := C.toAffineEquiv
  let G := (conjBy A (rowGroup i)).comap toAffHom
  have hG : toAff G = conjBy A (rowGroup i) := by
    refine le_antisymm (Subgroup.map_comap_le _ _) ?_
    rintro _ ⟨g, hg, rfl⟩
    have hn (v : ℝ³) : ‖(A * g * A⁻¹).linear v‖ = ‖v‖ := by
      rw [linear_mul, linear_mul, linear_inv]
      change ‖C (g.linear (C.symm v))‖ = ‖v‖
      rw [hC g hg, LinearEquiv.apply_symm_apply]
    exact ⟨⟨A * g * A⁻¹, hn⟩, ⟨g, hg, rfl⟩, rfl⟩
  refine ⟨G, ⟨fun x ε _ ↦ ?_, fun j ↦ C (EuclideanSpace.basisFun (Fin 3) ℝ j), ?_, fun j ↦ ?_⟩,
    A⁻¹, ?_, by rw [hG, ← conjBy_mul, inv_mul_cancel, conjBy_one]⟩
  · let D := (C.symm : ℝ³ →ₗ[ℝ] ℝ³).toContinuousLinearMap
    have hinj : Function.Injective fun g : EuclideanIsom 3 ↦ A⁻¹ * toAffHom g * A := fun f g h ↦
      AffineIsometryEquiv.toAffineEquiv_injective (mul_left_cancel (mul_right_cancel h))
    refine ((finite_rowGroup_inter i (‖D‖ * (‖x‖ + (ε + ‖x‖)))).preimage hinj.injOn).subset ?_
    rintro g ⟨hg, hgx⟩
    refine ⟨mem_conjBy.mp hg, ?_⟩
    have h0 : (A⁻¹ * toAffHom g * A) 0 = D (g 0) := by
      change C.symm (g (C 0)) = C.symm (g 0)
      rw [map_zero]
    rw [h0]
    refine (D.le_opNorm _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
    rw [← dist_zero_right]
    refine (dist_triangle _ (g x) _).trans (add_le_add ?_ ?_)
    · rw [g.isometry.dist_eq, dist_zero_left]
    · exact (dist_triangle _ x _).trans (add_le_add hgx (dist_zero_right _).le)
  · exact (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.linearIndependent.map' C.toLinearMap C.ker
  · refine ⟨AffineIsometryEquiv.constVAdd ℝ ℝ³ (C (EuclideanSpace.basisFun (Fin 3) ℝ j)), ?_,
      fun x ↦ add_comm _ _⟩
    refine ⟨τ (EuclideanSpace.basisFun (Fin 3) ℝ j), (constVAdd_mem_rowGroup i _).mpr fun l ↦ ?_,
      AffineEquiv.mul_constVAdd_mul_inv A _⟩
    exact ⟨if l = j then 1 else 0, by simp [PiLp.single_apply]⟩
  · rw [linear_inv]
    exact hdet

end MathlibExt.Geometry.SpaceGroups
