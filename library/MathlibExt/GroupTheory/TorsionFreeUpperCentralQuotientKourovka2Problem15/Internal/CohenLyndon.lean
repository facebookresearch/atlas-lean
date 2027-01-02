/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Group.Action.Sigma
public import Mathlib.GroupTheory.FreeGroup.Basic
public import Mathlib.GroupTheory.GroupAction.Quotient
public import MathlibExt.GroupTheory.TorsionFreeUpperCentralQuotientKourovka2Problem15.Internal.Relators

import Mathlib.Algebra.Group.Commute.Hom
import Mathlib.Tactic.Group
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Consequences of the Cohen–Lyndon property

This file states the Cohen–Lyndon property for the relators of a stage (`CohenLyndon`) and proves
two consequences for the next normal subgroup `N'`: every power of `z` in `N'` lies in `N`
(`zpow_of_cohenLyndon`), and, for `n > 0` and a relator `r` of infinite order modulo `N⟨z⟩`, the
power `rᵃ` lies in `N'⟨z⟩` only if `n` divides `a` (`apex_of_cohenLyndon`).
-/

@[expose] public section

open Subgroup

namespace MathlibExt.GroupTheory.PeriodicCentralQuotient.Internal

open SmallCancellation.Internal

variable {Γ : Type} [Group Γ]

/-- Let `π : E →* Q` have kernel `⟨z⟩` and let `s : K →* E` be a homomorphic section over a subgroup
`K` of `Q`. A power of `z` in a subgroup of the range of `s` equals `1`. -/
private theorem zpow_eq_one_of_section {E Q : Type} [Group E] [Group Q] (π : E →* Q) (z : E)
    (hker : π.ker = zpowers z) (K : Subgroup Q) (s : K →* E) (hs : ∀ k, π (s k) = k)
    (Khat : Subgroup E) (hK : Khat ≤ s.range) (j : ℤ) (h : z ^ j ∈ Khat) : z ^ j = 1 := by
  obtain ⟨k, hk⟩ := hK h
  have h1 : π (z ^ j) = 1 := by
    have : z ^ j ∈ π.ker := hker ▸ zpow_mem_zpowers z j
    exact this
  have h2 : (k : Q) = 1 := by rw [← hs k, hk, h1]
  have h3 : k = 1 := Subtype.ext h2
  rw [← hk, h3, map_one]

/-- For `π : E →* Q` and `K` normal in `Q`, let `s : K →* E` intertwine conjugation by `π e` with
conjugation by `e` for all `e : E`. Its range contains the normal closure of each subset of that
range. -/
private theorem normalClosure_le_range {E Q : Type} [Group E] [Group Q] (π : E →* Q)
    (K : Subgroup Q) (hKn : K.Normal) (s : K →* E)
    (hequi : ∀ (e : E) (k : K), s ⟨π e * k * (π e)⁻¹, hKn.conj_mem _ k.2 _⟩ = e * s k * e⁻¹)
    (X : Set E) (hX : X ⊆ s.range) : normalClosure X ≤ s.range := by
  have hn : s.range.Normal := ⟨fun x hx e => by
    obtain ⟨k, rfl⟩ := hx
    exact ⟨_, hequi e k⟩⟩
  exact (normalClosure_le_normal hX)

/-- **A kernel generator in a free filling**: let `π : E →* Q` have kernel `⟨z⟩`, and let `K` be a
normal subgroup of `Q` containing a `Q`-equivariant family `r c`, `c ∈ C`, and free on the elements
`r (ι c')`, `c' ∈ C'`, where the points `ι c'` meet every orbit of `K` in `C`. If the family has an
`E`-equivariant lift `rh` to `E`, then the only power of `z` in the normal closure of the elements
`rh c` is `1`. -/
private theorem central_survives {E Q C C' : Type} [Group E] [Group Q] [MulAction Q C]
    (π : E →* Q) (z : E) (hker : π.ker = zpowers z)
    (K : Subgroup Q) (hKn : K.Normal)
    (r : C → Q) (hrK : ∀ c, r c ∈ K) (hreq : ∀ (q : Q) c, r (q • c) = q * r c * q⁻¹)
    (ι : C' → C) (htrans : ∀ c, ∃ k ∈ K, ∃ c', c = k • ι c')
    (φ : FreeGroup C' ≃* K) (hφ : ∀ c', (φ (FreeGroup.of c') : Q) = r (ι c'))
    (rh : C → E) (hrh : ∀ c, π (rh c) = r c)
    (hrheq : ∀ (e : E) c, rh (π e • c) = e * rh c * e⁻¹) :
    ∀ j : ℤ, z ^ j ∈ normalClosure (Set.range rh) → z ^ j = 1 := by
  let f : C' → E := fun c' => rh (ι c')
  let s : K →* E := (FreeGroup.lift f).comp φ.symm.toMonoidHom
  have hπl : π.comp (FreeGroup.lift f) = K.subtype.comp φ.toMonoidHom := by
    ext c'
    simp [f, hrh, hφ]
  have h1 : ∀ k : K, π (s k) = k := by
    intro k
    have := congrArg (fun F => F (φ.symm k)) hπl
    simpa [s] using this
  have hsφ : ∀ c', s ⟨r (ι c'), hrK _⟩ = rh (ι c') := by
    intro c'
    have : (⟨r (ι c'), hrK _⟩ : K) = φ (FreeGroup.of c') := Subtype.ext (hφ c').symm
    rw [this]
    simp [s, f]
  have h2 : ∀ c, s ⟨r c, hrK c⟩ = rh c := by
    intro c
    obtain ⟨k, hk, c', rfl⟩ := htrans c
    have e1 : (⟨r (k • ι c'), hrK _⟩ : K) =
        ⟨k, hk⟩ * ⟨r (ι c'), hrK _⟩ * (⟨k, hk⟩ : K)⁻¹ := Subtype.ext (hreq k (ι c'))
    rw [e1, map_mul, map_mul, map_inv, hsφ]
    have e2 : k = π (s ⟨k, hk⟩) := (h1 ⟨k, hk⟩).symm
    conv_rhs => rw [e2]
    rw [hrheq]
  have h3 : ∀ (e : E) (k : K),
      s ⟨π e * k * (π e)⁻¹, hKn.conj_mem _ k.2 _⟩ = e * s k * e⁻¹ := by
    intro e
    let cj : K →* K := ((MulAut.conj (π e)).toMonoidHom.comp K.subtype).codRestrict K
      (fun k => hKn.conj_mem _ k.2 _)
    let A1 : K →* E := s.comp cj
    let A2 : K →* E := (MulAut.conj e).toMonoidHom.comp s
    have hA : A1.comp φ.toMonoidHom = A2.comp φ.toMonoidHom := by
      ext c'
      have hk : (φ (FreeGroup.of c') : K) = ⟨r (ι c'), hrK _⟩ := Subtype.ext (hφ c')
      simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, hk, A1, A2, cj]
      have e3 : (MonoidHom.codRestrict ((MulAut.conj (π e)).toMonoidHom.comp K.subtype) K
          (fun k => hKn.conj_mem _ k.2 _) ⟨r (ι c'), hrK _⟩ : K) = ⟨r (π e • ι c'), hrK _⟩ :=
        Subtype.ext (by simp [hreq])
      rw [e3, h2, hsφ, hrheq]
      simp
    have hA' : A1 = A2 := (MonoidHom.cancel_right φ.surjective).1 hA
    intro k
    have := congrArg (fun F => F k) hA'
    simpa [A1, A2, cj] using this
  have h4 : normalClosure (Set.range rh) ≤ s.range :=
    normalClosure_le_range π K hKn s h3 _ (by rintro _ ⟨c, rfl⟩; exact ⟨_, h2 c⟩)
  intro j hj
  exact zpow_eq_one_of_section π z hker K s h1 _ h4 j hj

/-- The map `Γ ⧸ N → Γ ⧸ N⟨z⟩` has kernel generated by the image of `z`. -/
private theorem ker_mapNz {z : Γ} (N : Subgroup Γ) [N.Normal] [(N ⊔ zpowers z).Normal] :
    (QuotientGroup.map N (N ⊔ zpowers z) (MonoidHom.id Γ) le_sup_left).ker =
      zpowers ((z : Γ ⧸ N)) := by
  ext x
  induction x using QuotientGroup.induction_on with | H g =>
  rw [MonoidHom.mem_ker]
  change ((g : Γ ⧸ (N ⊔ zpowers z))) = 1 ↔ _
  rw [QuotientGroup.eq_one_iff]
  constructor
  · intro hg
    obtain ⟨u, hu, w, hw, rfl⟩ := mem_sup_of_normal_left.1 hg
    obtain ⟨k, rfl⟩ := mem_zpowers_iff.1 hw
    refine mem_zpowers_iff.2 ⟨k, ?_⟩
    rw [← QuotientGroup.mk_zpow, QuotientGroup.eq]
    have : (z ^ k)⁻¹ * (u * z ^ k) = (z ^ k)⁻¹ * u * (z ^ k)⁻¹⁻¹ := by group
    rw [this]; exact ‹N.Normal›.conj_mem _ hu _
  · intro hg
    obtain ⟨k, hk⟩ := mem_zpowers_iff.1 hg
    rw [← QuotientGroup.mk_zpow, QuotientGroup.eq] at hk
    have : g = z ^ k * ((z ^ k)⁻¹ * g) := by group
    rw [this]
    exact mul_mem (mem_sup_right (zpow_mem_zpowers z k)) (mem_sup_left hk)

/-- If the image of `N'` in `Γ ⧸ N` lies in `normalClosure X` and this normal closure contains no
nonidentity power of the image of `z`, then every power of `z` in `N'` lies in `N`. -/
private theorem zpow_of_lift {z : Γ} (N N' : Subgroup Γ) [N.Normal] (X : Set (Γ ⧸ N))
    (hN' : ∀ g ∈ N', (g : Γ ⧸ N) ∈ normalClosure X)
    (hsurv : ∀ j : ℤ, (z : Γ ⧸ N) ^ j ∈ normalClosure X → (z : Γ ⧸ N) ^ j = 1)
    (j : ℤ) (h : z ^ j ∈ N') : z ^ j ∈ N := by
  have := hsurv j (by rw [← QuotientGroup.mk_zpow]; exact hN' _ h)
  rw [← QuotientGroup.mk_zpow, QuotientGroup.eq_one_iff] at this
  exact this

section CL
variable {z : Γ} {N : Subgroup Γ} [N.Normal] [(N ⊔ zpowers z).Normal]

/-- The projection `Γ ⧸ N → Γ ⧸ N⟨z⟩`. -/
private noncomputable abbrev piNz (N : Subgroup Γ) (z : Γ) [N.Normal] [(N ⊔ zpowers z).Normal] :
    (Γ ⧸ N) →* (Γ ⧸ (N ⊔ zpowers z)) :=
  QuotientGroup.map N (N ⊔ zpowers z) (MonoidHom.id Γ) le_sup_left

/-- A lift of elements of `Γ ⧸ N⟨z⟩` to `Γ ⧸ N`. -/
private noncomputable def liftE (x : Γ ⧸ (N ⊔ zpowers z)) : Γ ⧸ N := ((Quotient.out x : Γ) : Γ ⧸ N)

private theorem pi_mk (g : Γ) : piNz N z (g : Γ ⧸ N) = (g : Γ ⧸ (N ⊔ zpowers z)) := rfl

private theorem pi_liftE (x : Γ ⧸ (N ⊔ zpowers z)) : piNz N z (liftE x) = x := by
  unfold liftE; rw [pi_mk]; exact QuotientGroup.out_eq' x

/-- Two lifts of the same element differ by a power of `z`. -/
private theorem lift_eq_mul_zpow {a b : Γ ⧸ N} (h : piNz N z a = piNz N z b) :
    ∃ i : ℤ, b = a * (z : Γ ⧸ N) ^ i := by
  have hk : a⁻¹ * b ∈ (piNz N z).ker := by
    rw [MonoidHom.mem_ker, map_mul, map_inv, h, inv_mul_cancel]
  rw [ker_mapNz] at hk
  obtain ⟨i, hi⟩ := mem_zpowers_iff.1 hk
  exact ⟨i, by rw [hi, mul_inv_cancel_left]⟩

omit [(N ⊔ zpowers z).Normal] in
private theorem zE_central (hz : ∀ g, z * g = g * z) (x : Γ ⧸ N) (i : ℤ) :
    Commute x ((z : Γ ⧸ N) ^ i) := by
  induction x using QuotientGroup.induction_on with | H g =>
  rw [← QuotientGroup.mk_zpow]
  have : Commute g (z ^ i) := (Commute.zpow_left (show Commute z g from hz g) i).symm
  exact (this.map (QuotientGroup.mk' N))

/-- The apices, as an index type: for each `R ∈ Rel`, the left cosets of `⟨R⟩` in `Γ ⧸ N⟨z⟩`. -/
abbrev CLC (z : Γ) (N : Subgroup Γ) [(N ⊔ zpowers z).Normal] (Rel : Set Γ) : Type :=
  Σ R : Rel, (Γ ⧸ (N ⊔ zpowers z)) ⧸ zpowers ((R.1 : Γ ⧸ (N ⊔ zpowers z)))

/-- The rotation `x Rⁿ x⁻¹` at the apex `x ⟨R⟩`. -/
noncomputable def rCL (n : ℕ) {Rel : Set Γ} (c : CLC z N Rel) : Γ ⧸ (N ⊔ zpowers z) :=
  Quotient.liftOn' c.2 (fun x => x * (c.1.1 : Γ ⧸ (N ⊔ zpowers z)) ^ n * x⁻¹) (by
    intro a b hab
    rw [QuotientGroup.leftRel_apply] at hab
    obtain ⟨j, hj⟩ := mem_zpowers_iff.1 hab
    have hb : b = a * (c.1.1 : Γ ⧸ (N ⊔ zpowers z)) ^ j := by rw [hj, mul_inv_cancel_left]
    change a * (c.1.1 : Γ ⧸ (N ⊔ zpowers z)) ^ n * a⁻¹ =
      b * (c.1.1 : Γ ⧸ (N ⊔ zpowers z)) ^ n * b⁻¹
    rw [hb]
    have hc : Commute ((c.1.1 : Γ ⧸ (N ⊔ zpowers z)) ^ j) ((c.1.1 : Γ ⧸ (N ⊔ zpowers z)) ^ n) :=
      ((Commute.refl _).zpow_left j).pow_right n
    calc a * (c.1.1 : Γ ⧸ (N ⊔ zpowers z)) ^ n * a⁻¹
        = a * ((c.1.1 : Γ ⧸ (N ⊔ zpowers z)) ^ n * (c.1.1 : Γ ⧸ (N ⊔ zpowers z)) ^ j) *
          ((c.1.1 : Γ ⧸ (N ⊔ zpowers z)) ^ j)⁻¹ * a⁻¹ := by group
      _ = a * ((c.1.1 : Γ ⧸ (N ⊔ zpowers z)) ^ j * (c.1.1 : Γ ⧸ (N ⊔ zpowers z)) ^ n) *
          ((c.1.1 : Γ ⧸ (N ⊔ zpowers z)) ^ j)⁻¹ * a⁻¹ := by rw [hc.eq]
      _ = a * (c.1.1 : Γ ⧸ (N ⊔ zpowers z)) ^ j * (c.1.1 : Γ ⧸ (N ⊔ zpowers z)) ^ n *
          (a * (c.1.1 : Γ ⧸ (N ⊔ zpowers z)) ^ j)⁻¹ := by group)

/-- The lifted relator at an apex: `x̂ Rⁿ z⁻¹ x̂⁻¹` in `Γ ⧸ N`. -/
private noncomputable def rhCL (hz : ∀ g, z * g = g * z) (n : ℕ) {Rel : Set Γ} (c : CLC z N Rel) :
    Γ ⧸ N :=
  Quotient.liftOn' c.2 (fun x => liftE x * ((c.1.1 ^ n * z⁻¹ : Γ) : Γ ⧸ N) * (liftE x)⁻¹) (by
    intro a b hab
    rw [QuotientGroup.leftRel_apply] at hab
    obtain ⟨j, hj⟩ := mem_zpowers_iff.1 hab
    have hb : b = a * (c.1.1 : Γ ⧸ (N ⊔ zpowers z)) ^ j := by rw [hj, mul_inv_cancel_left]
    obtain ⟨i, hi⟩ := lift_eq_mul_zpow (N := N) (z := z)
      (a := liftE a * ((c.1.1 : Γ) : Γ ⧸ N) ^ j) (b := liftE b) (by
        rw [pi_liftE, map_mul, pi_liftE, map_zpow, pi_mk, hb])
    set X : Γ ⧸ N := ((c.1.1 ^ n * z⁻¹ : Γ) : Γ ⧸ N) with hX
    change liftE a * X * (liftE a)⁻¹ = liftE b * X * (liftE b)⁻¹
    rw [hi]
    have c1 := zE_central (N := N) hz X i
    have c2 : Commute (((c.1.1 : Γ) : Γ ⧸ N) ^ j) X := by
      have e : X = ((c.1.1 : Γ) : Γ ⧸ N) ^ n * (z : Γ ⧸ N) ^ (-1 : ℤ) := by
        rw [hX, QuotientGroup.mk_mul, QuotientGroup.mk_pow, QuotientGroup.mk_inv, zpow_neg_one]
      rw [e]
      exact (((Commute.refl _).zpow_left j).pow_right n).mul_right (zE_central hz _ (-1))
    symm
    calc liftE a * ((c.1.1 : Γ) : Γ ⧸ N) ^ j * (z : Γ ⧸ N) ^ i * X *
          (liftE a * ((c.1.1 : Γ) : Γ ⧸ N) ^ j * (z : Γ ⧸ N) ^ i)⁻¹
        = liftE a * (((c.1.1 : Γ) : Γ ⧸ N) ^ j * (((z : Γ ⧸ N) ^ i * X) *
            ((z : Γ ⧸ N) ^ i)⁻¹) * (((c.1.1 : Γ) : Γ ⧸ N) ^ j)⁻¹) * (liftE a)⁻¹ := by group
      _ = liftE a * X * (liftE a)⁻¹ := by
          rw [← c1.eq, mul_inv_cancel_right, c2.eq, mul_inv_cancel_right])

omit [N.Normal] in
private theorem rCL_smul (n : ℕ) {Rel : Set Γ} (q : Γ ⧸ (N ⊔ zpowers z)) (c : CLC z N Rel) :
    rCL n (q • c) = q * rCL n c * q⁻¹ := by
  obtain ⟨R, x⟩ := c
  induction x using Quotient.inductionOn' with | h x =>
  change (q * x) * (R.1 : Γ ⧸ (N ⊔ zpowers z)) ^ n * (q * x)⁻¹ =
    q * (x * (R.1 : Γ ⧸ (N ⊔ zpowers z)) ^ n * x⁻¹) * q⁻¹
  group

private theorem pi_rhCL (hz : ∀ g, z * g = g * z) (n : ℕ) {Rel : Set Γ} (c : CLC z N Rel) :
    piNz N z (rhCL hz n c) = rCL n c := by
  obtain ⟨R, x⟩ := c
  induction x using Quotient.inductionOn' with | h x =>
  change piNz N z (liftE x * ((R.1 ^ n * z⁻¹ : Γ) : Γ ⧸ N) * (liftE x)⁻¹) =
    x * (R.1 : Γ ⧸ (N ⊔ zpowers z)) ^ n * x⁻¹
  rw [map_mul, map_mul, map_inv, pi_liftE, pi_mk, QuotientGroup.mk_mul, QuotientGroup.mk_pow,
    QuotientGroup.mk_inv]
  have hz1 : ((z : Γ) : Γ ⧸ (N ⊔ zpowers z)) = 1 :=
    (QuotientGroup.eq_one_iff _).2 (mem_sup_right (mem_zpowers z))
  rw [hz1, inv_one, mul_one]

private theorem rhCL_smul (hz : ∀ g, z * g = g * z) (n : ℕ) {Rel : Set Γ} (e : Γ ⧸ N)
    (c : CLC z N Rel) : rhCL hz n (piNz N z e • c) = e * rhCL hz n c * e⁻¹ := by
  obtain ⟨R, x⟩ := c
  induction x using Quotient.inductionOn' with | h x =>
  change liftE (piNz N z e * x) * ((R.1 ^ n * z⁻¹ : Γ) : Γ ⧸ N) * (liftE (piNz N z e * x))⁻¹ =
    e * (liftE x * ((R.1 ^ n * z⁻¹ : Γ) : Γ ⧸ N) * (liftE x)⁻¹) * e⁻¹
  obtain ⟨i, hi⟩ := lift_eq_mul_zpow (N := N) (z := z) (a := e * liftE x)
    (b := liftE (piNz N z e * x)) (by rw [pi_liftE, map_mul, pi_liftE])
  rw [hi]
  have c1 := zE_central (N := N) hz (((R.1 ^ n * z⁻¹ : Γ) : Γ ⧸ N)) i
  calc e * liftE x * (z : Γ ⧸ N) ^ i * ((R.1 ^ n * z⁻¹ : Γ) : Γ ⧸ N) *
        (e * liftE x * (z : Γ ⧸ N) ^ i)⁻¹
      = e * liftE x * ((z : Γ ⧸ N) ^ i * ((R.1 ^ n * z⁻¹ : Γ) : Γ ⧸ N) *
          ((z : Γ ⧸ N) ^ i)⁻¹) * (liftE x)⁻¹ * e⁻¹ := by group
    _ = e * (liftE x * ((R.1 ^ n * z⁻¹ : Γ) : Γ ⧸ N) * (liftE x)⁻¹) * e⁻¹ := by
        rw [← c1.eq, mul_inv_cancel_right]; group

private theorem rhCL_base (hz : ∀ g, z * g = g * z) (n : ℕ) {Rel : Set Γ} (R : Rel) :
    rhCL hz n (⟨R, QuotientGroup.mk 1⟩ : CLC z N Rel) = ((R.1 ^ n * z⁻¹ : Γ) : Γ ⧸ N) := by
  change liftE (1 : Γ ⧸ (N ⊔ zpowers z)) * ((R.1 ^ n * z⁻¹ : Γ) : Γ ⧸ N) *
    (liftE (1 : Γ ⧸ (N ⊔ zpowers z)))⁻¹ = _
  obtain ⟨i, hi⟩ := lift_eq_mul_zpow (N := N) (z := z) (a := 1)
    (b := liftE (1 : Γ ⧸ (N ⊔ zpowers z))) (by rw [pi_liftE, map_one])
  rw [hi, one_mul]
  have c1 := zE_central (N := N) hz (((R.1 ^ n * z⁻¹ : Γ) : Γ ⧸ N)) i
  rw [← c1.eq, mul_inv_cancel_right]

/-- The **Cohen–Lyndon property** of a relator set in `Γ ⧸ N⟨z⟩`: the normal subgroup generated by
the rotations `x Rⁿ x⁻¹` is free on the rotations at a set of apices that meets every orbit of
apices under this subgroup. -/
def CohenLyndon (z : Γ) (N : Subgroup Γ) [(N ⊔ zpowers z).Normal] (n : ℕ) (Rel : Set Γ) : Prop :=
  ∃ (C' : Type) (ι : C' → CLC z N Rel),
    (∀ c, ∃ k ∈ normalClosure (Set.range (rCL (z := z) (N := N) (Rel := Rel) n)), ∃ c',
      c = k • ι c') ∧
    ∃ φ : FreeGroup C' ≃* normalClosure (Set.range (rCL (z := z) (N := N) (Rel := Rel) n)),
      ∀ c', (φ (FreeGroup.of c') : Γ ⧸ (N ⊔ zpowers z)) = rCL n (ι c')

/-- **The central element survives**: for a relator set with the Cohen–Lyndon property, every power
of `z` in the next normal subgroup lies in `N`. -/
theorem zpow_of_cohenLyndon (hz : ∀ g, z * g = g * z) (n : ℕ) (Rel : Set Γ)
    (h : CohenLyndon z N n Rel) (j : ℤ) (hj : z ^ j ∈ nextN z n N Rel) : z ^ j ∈ N := by
  obtain ⟨C', ι, htrans, φ, hφ⟩ := h
  have hsurv := central_survives (piNz N z) (z : Γ ⧸ N) (ker_mapNz N)
    (normalClosure (Set.range (rCL (z := z) (N := N) (Rel := Rel) n))) normalClosure_normal
    (rCL n) (fun c => subset_normalClosure ⟨c, rfl⟩) (rCL_smul n) ι htrans φ hφ (rhCL hz n)
    (pi_rhCL hz n) (rhCL_smul hz n)
  apply zpow_of_lift N (nextN z n N Rel) (Set.range (rhCL hz n)) _ hsurv j hj
  intro g hg
  have hcomap : nextN z n N Rel ≤ (normalClosure (Set.range
      (rhCL (N := N) hz n (Rel := Rel)))).comap (QuotientGroup.mk' N) := by
    apply sup_le
    · intro u hu
      rw [Subgroup.mem_comap, QuotientGroup.mk'_apply, (QuotientGroup.eq_one_iff u).2 hu]
      exact one_mem _
    · apply normalClosure_le_normal
      rintro _ ⟨R, hR, rfl⟩
      rw [SetLike.mem_coe, Subgroup.mem_comap, QuotientGroup.mk'_apply,
        ← rhCL_base (N := N) hz n (⟨R, hR⟩ : Rel)]
      exact subset_normalClosure ⟨_, rfl⟩
  exact hcomap hg

end CL

section APEX
variable {z : Γ} {N : Subgroup Γ} [(N ⊔ zpowers z).Normal]

/-- The normal closure of the rotations. -/
private noncomputable abbrev KCL (z : Γ) (N : Subgroup Γ) [(N ⊔ zpowers z).Normal] (n : ℕ)
    (Rel : Set Γ) : Subgroup (Γ ⧸ (N ⊔ zpowers z)) :=
  normalClosure (Set.range (rCL (z := z) (N := N) (Rel := Rel) n))

/-- A conjugate of a basis element of a free group is not a proper power. -/
private theorem of_conj_not_pow {C' : Type} (c' : C') (g w : FreeGroup C') (m : ℕ) (hm : 2 ≤ m)
    (h : g * FreeGroup.of c' * g⁻¹ = w ^ m) : False := by
  have e := congrArg (fun x => Multiplicative.toAdd
    (FreeGroup.lift (fun _ : C' => Multiplicative.ofAdd (1 : ℤ)) x)) h
  simp only [map_mul, map_inv, map_pow, FreeGroup.lift_apply_of, toAdd_mul, toAdd_inv, toAdd_ofAdd,
    toAdd_pow, nsmul_eq_mul, add_neg_cancel_comm] at e
  have := Int.eq_one_of_mul_eq_one_right (by positivity) e.symm
  omega

/-- For `n > 0` and a relator set with the Cohen–Lyndon property, a power `rᵃ` of a relator `r` of
infinite order modulo `N⟨z⟩` lies in `N'⟨z⟩`, where `N'` is the next normal subgroup, only if `n`
divides `a`. -/
theorem apex_of_cohenLyndon (n : ℕ) (hn : 0 < n) (Rel : Set Γ) (h : CohenLyndon z N n Rel)
    (r : Γ) (hr : r ∈ Rel) (hlox : ∀ m : ℤ, r ^ m ∈ N ⊔ zpowers z → m = 0) (a : ℤ)
    (ha : r ^ a ∈ nextN z n N Rel ⊔ zpowers z) : (n : ℤ) ∣ a := by
  classical
  obtain ⟨C', ι, htrans, φ, hφ⟩ := h
  -- images in `Q`
  have hcomap : nextN z n N Rel ⊔ zpowers z ≤
      (KCL z N n Rel).comap (QuotientGroup.mk' (N ⊔ zpowers z)) := by
    apply sup_le
    · apply sup_le
      · intro u hu
        rw [Subgroup.mem_comap, QuotientGroup.mk'_apply,
          (QuotientGroup.eq_one_iff u).2 (mem_sup_left hu)]
        exact one_mem _
      · apply normalClosure_le_normal
        rintro _ ⟨R, hR, rfl⟩
        rw [SetLike.mem_coe, Subgroup.mem_comap, QuotientGroup.mk'_apply]
        have hz1 : ((z : Γ) : Γ ⧸ (N ⊔ zpowers z)) = 1 :=
          (QuotientGroup.eq_one_iff _).2 (mem_sup_right (mem_zpowers z))
        have : ((R ^ n * z⁻¹ : Γ) : Γ ⧸ (N ⊔ zpowers z)) = rCL (z := z) (N := N) n
            (⟨⟨R, hR⟩, QuotientGroup.mk 1⟩ : CLC z N Rel) := by
          change _ = 1 * (R : Γ ⧸ (N ⊔ zpowers z)) ^ n * 1⁻¹
          rw [QuotientGroup.mk_mul, QuotientGroup.mk_pow, QuotientGroup.mk_inv, hz1]; group
        rw [this]; exact subset_normalClosure ⟨_, rfl⟩
    · intro u hu
      obtain ⟨k, rfl⟩ := mem_zpowers_iff.1 hu
      rw [Subgroup.mem_comap, QuotientGroup.mk'_apply,
        (QuotientGroup.eq_one_iff _).2 (mem_sup_right (zpow_mem_zpowers z k))]
      exact one_mem _
  have hra : (r : Γ ⧸ (N ⊔ zpowers z)) ^ a ∈ KCL z N n Rel := by
    have := hcomap ha
    rwa [Subgroup.mem_comap, QuotientGroup.mk'_apply, QuotientGroup.mk_zpow] at this
  have hc0 : rCL (z := z) (N := N) n (⟨⟨r, hr⟩, QuotientGroup.mk 1⟩ : CLC z N Rel) =
      (r : Γ ⧸ (N ⊔ zpowers z)) ^ n := by
    change 1 * (r : Γ ⧸ (N ⊔ zpowers z)) ^ n * 1⁻¹ = _; group
  have hrn : (r : Γ ⧸ (N ⊔ zpowers z)) ^ (n : ℤ) ∈ KCL z N n Rel := by
    rw [zpow_natCast, ← hc0]; exact subset_normalClosure ⟨_, rfl⟩
  -- r has infinite order in Q
  have hinf : ∀ m : ℤ, (r : Γ ⧸ (N ⊔ zpowers z)) ^ m = 1 → m = 0 := fun m hm =>
    hlox m ((QuotientGroup.eq_one_iff _).1 (by rw [QuotientGroup.mk_zpow]; exact hm))
  by_cases ha0 : a = 0
  · rw [ha0]; exact dvd_zero _
  -- d = gcd(a, n) and r^d ∈ K
  set d : ℕ := Int.gcd a n with hd
  have hdpos : 0 < d := Int.gcd_pos_of_ne_zero_left _ ha0
  have hrd : (r : Γ ⧸ (N ⊔ zpowers z)) ^ (d : ℤ) ∈ KCL z N n Rel := by
    have hb := Int.gcd_eq_gcd_ab a n
    rw [← hd] at hb
    rw [hb, zpow_add, zpow_mul, zpow_mul]
    exact mul_mem (zpow_mem hra _) (zpow_mem hrn _)
  obtain ⟨m, hm⟩ : (d : ℤ) ∣ n := Int.gcd_dvd_right _ _
  have hmpos : 0 < m := by
    have : (0 : ℤ) < d * m := by rw [← hm]; exact_mod_cast hn
    exact pos_of_mul_pos_right this (by exact_mod_cast hdpos.le)
  by_cases hm1 : m = 1
  · rw [hm, hm1, mul_one]; exact Int.gcd_dvd_left _ _
  exfalso
  obtain ⟨m', rfl⟩ : ∃ m' : ℕ, m = m' := ⟨m.toNat, (Int.toNat_of_nonneg hmpos.le).symm⟩
  have hm2 : 2 ≤ m' := by
    have : (1 : ℤ) < m' := lt_of_le_of_ne (by exact_mod_cast hmpos) (Ne.symm hm1)
    exact_mod_cast this
  -- the apex of `r` is `k • ι c'`, so `rⁿ = k (basis element) k⁻¹`
  obtain ⟨k, hk, c', hc'⟩ := htrans ⟨⟨r, hr⟩, QuotientGroup.mk 1⟩
  have e1 : (r : Γ ⧸ (N ⊔ zpowers z)) ^ n = k * rCL (z := z) (N := N) n (ι c') * k⁻¹ := by
    rw [← hc0, hc', rCL_smul]
  have e2 : (⟨k, hk⟩ : KCL z N n Rel) * φ (FreeGroup.of c') * (⟨k, hk⟩ : KCL z N n Rel)⁻¹ =
      (⟨(r : Γ ⧸ (N ⊔ zpowers z)) ^ (d : ℤ), hrd⟩ : KCL z N n Rel) ^ m' := by
    apply Subtype.ext
    simp only [Subgroup.coe_mul, Subgroup.coe_inv, Subgroup.coe_pow, hφ]
    rw [← e1, ← zpow_natCast ((r : Γ ⧸ (N ⊔ zpowers z)) ^ (d : ℤ)), ← zpow_mul, ← zpow_natCast, hm]
  have e3 := congrArg φ.symm e2
  rw [map_mul, map_mul, map_inv, map_pow, MulEquiv.symm_apply_apply] at e3
  exact of_conj_not_pow c' _ _ m' hm2 e3

end APEX

end MathlibExt.GroupTheory.PeriodicCentralQuotient.Internal
