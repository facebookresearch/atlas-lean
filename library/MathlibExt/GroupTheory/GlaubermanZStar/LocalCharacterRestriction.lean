/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.GroupTheory.GlaubermanZStar.PrincipalCharacters
public import Mathlib.GroupTheory.Subgroup.Centralizer
import MathlibExt.GroupTheory.GlaubermanZStar.BrauerSecond

/-!
# Character restriction from principal idempotent comparison

The local and global principal idempotents need agree only on centralizer coefficients
and only after reduction. For an element of order dividing four the difference summand has
vanishing trace there and on its odd translates. On the remaining summand the odd normal
subgroup acts trivially.
-/

namespace MathlibExt.GroupTheory.GlaubermanZStar

open MonoidAlgebra IsLocalRing Subgroup BurnsidePaqb

variable {R G : Type*} [CommRing R] [Group G]

private theorem embed_of (H : Subgroup G) (h : H) :
    mapDomainAlgHom R R H.subtype (of R H h) = of R G h.val := by
  change mapDomain H.subtype (single h 1) = single h.val 1
  exact mapDomain_single

private theorem cut_right (H : Subgroup G) (a : MonoidAlgebra R G) (b : MonoidAlgebra R H) :
    comapDomain H.subtype H.subtype_injective (a * mapDomainAlgHom R R H.subtype b) =
      comapDomain H.subtype H.subtype_injective a * b := by
  induction b using MonoidAlgebra.induction_on with
  | of h =>
    rw [embed_of]
    ext x
    change (a * single h.val 1).coeff x.val = (comapDomain H.subtype H.subtype_injective a *
      single h 1).coeff x
    simp only [coeff_mul_single_apply, mul_one]
    rfl
  | add b c hb hc => rw [map_add, mul_add, comapDomain_add, hb, hc, mul_add]
  | smul r b hb =>
    rw [map_smul, mul_smul_comm, mul_smul_comm, ← hb]
    ext x
    rfl

private theorem equal_trace_on_fixed_summand {V : Type*} [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ G V) (φ : R →+* ℂ) {e d : MonoidAlgebra R G} {z y : G}
    (he : ρ.asAlgebraHom (mapRingHom G φ e) = 1) (hyd : of R G y * d = d)
    (hv : ∀ x ∈ ({z, z * y} : Set G), LinearMap.trace ℂ V
      (ρ x * ρ.asAlgebraHom (mapRingHom G φ (e * (1 - d)))) = 0) :
    ρ.character (z * y) = ρ.character z := by
  let L := ρ.asAlgebraHom.toRingHom.comp (mapRingHom G φ)
  have ho (w : G) : L (of R G w) = ρ w := by simp [L, of_apply]
  have hdy : ρ y * L d = L d := by
    rw [← ho, ← map_mul, hyd]
  have hχ (x : G) (hx : x ∈ ({z, z * y} : Set G)) :
      ρ.character x = LinearMap.trace ℂ V (ρ x * L d) := by
    have h := hv x hx
    change LinearMap.trace ℂ V (ρ x * L (e * (1 - d))) = 0 at h
    have h1 : L e = 1 := he
    rwa [L.map_mul, h1, one_mul, L.map_sub, L.map_one, mul_sub, mul_one, map_sub, sub_eq_zero] at h
  rw [hχ (z * y) (by simp), hχ z (by simp), ρ.map_mul, mul_assoc, hdy]

/-- **Restriction to the odd core from Brauer correspondence.** Let $G$ be finite and $R$ a
commutative Noetherian local ring of residue characteristic two mapping to $\mathbb C$. Let
$z^4=1$ and $H=C_G(z)$. Suppose the global and local principal idempotents have equal
reduced coefficients at each element of $H$. If $y$ belongs to a normal odd-order subgroup
of $H$, then every ordinary character $\chi$ of the principal block of $G$ satisfies
$\chi(zy)=\chi(z)$.

Source: [E. C. Dade, *Character Theory Pertaining to Finite Simple Groups*
(§13, Thms. 13.11 and 13.27, Prop. 13.28; §15, proof of Lemma 15.11)][dade1971blocknotes]. -/
public theorem restriction_of_brauer_comparison {G : Type} [Group G] [Fintype G]
    [IsNoetherianRing R] [IsLocalRing R] [CharP (ResidueField R) 2] (φ : R →+* ℂ)
    (z : G) (hz : z ^ 4 = 1) (N : Subgroup (centralizer ({z} : Set G))) [N.Normal]
    (hN : Odd (Nat.card N)) (y : N) (i : Irr G) (hi : i ∈ principalBlock G φ)
    (hcomp : ∀ x : centralizer ({z} : Set G), residue R ((principalIdempotent R G).val.coeff x) =
      residue R ((principalIdempotent R (centralizer ({z} : Set G))).val.coeff x)) :
    Irr.charFun G i (z * y.val.val) = Irr.charFun G i z := by
  classical
  let H := centralizer ({z} : Set G)
  let e := (principalIdempotent R G).val
  let f := (principalIdempotent R H).val
  let J := mapDomainAlgHom R R H.subtype
  let d := J f
  let a := e * (1 - d)
  let ρ : Representation ℂ G (Irr.repBundle G i).val := (Irr.repBundle G i).val.ρ
  have he : e * e = e := congrArg Subtype.val (principal_spec R G).1.eq
  have hd : d * d = d := by
    rw [show d = J f from rfl, ← map_mul]
    exact congrArg J (congrArg Subtype.val (principal_spec R H).1.eq)
  have hcc (x : MonoidAlgebra R G) : Commute x e :=
    Subalgebra.mem_center_iff.mp (principalIdempotent R G).property x
  have hc (x : H) : Commute (of R G x.val) d := by
    change of R G x.val * d = d * of R G x.val
    simpa only [map_mul, embed_of, J, d, f] using congrArg J
      (Subalgebra.mem_center_iff.mp (principalIdempotent R H).property (of R H x))
  have hyd : of R G y.val.val * d = d := by
    have hy := odd_normal_le_principal_stabilizer (principal_spec R H).2.2 N hN y.property
    change of R H y.val * f = f at hy
    simpa only [map_mul, embed_of, d, J] using congrArg J hy
  have h1 : ρ.asAlgebraHom (mapRingHom G φ e) = 1 := mem_principalBlock_iff.mp hi
  have ha : a * a = a := by
    change (e * (1 - d)) * (e * (1 - d)) = _
    rw [(hcc (1 - d)).mul_mul_mul_comm, he]
    simp [a, mul_sub, sub_mul, hd]
  have hfix (g : G) (hg : MulAut.conj z g = g) : residue R (a.coeff g) = 0 := by
    have hgH : g ∈ H := mem_centralizer_singleton_iff.mpr (mul_inv_eq_iff_eq_mul.mp hg).symm
    let cut := comapDomain H.subtype H.subtype_injective (R := R)
    let F := mapRingHom H (residue R)
    have hcut : cut a = cut e * (1 - f) := by
      have h := cut_right H e (1 - f)
      simpa only [map_sub, map_one] using h
    have hcut' : F (cut e) = F f := by ext x; exact hcomp x
    have hff : f * f = f := congrArg Subtype.val (principal_spec R H).1.eq
    have hzero : F (cut a) = 0 := by
      rw [hcut, map_mul, hcut', ← map_mul, mul_sub, mul_one, hff, sub_self, map_zero]
    exact congrArg (fun v : MonoidAlgebra (ResidueField R) H ↦ v.coeff ⟨g, hgH⟩) hzero
  have hca (v : H) : Commute (of R G v.val) a :=
    (hcc _).mul_right ((Commute.one_right _).sub_right (hc v))
  have hzH : z ∈ H := mem_centralizer_singleton_iff.mpr (Commute.refl _)
  have hyo : Odd (orderOf y.val.val) := by
    rw [orderOf_coe, orderOf_coe]
    exact hN.of_dvd_nat (orderOf_dvd_natCard y)
  rw [Irr.charFun_eq_repBundle_char, Irr.charFun_eq_repBundle_char]
  apply equal_trace_on_fixed_summand ρ φ h1 hyd
  intro x hx
  rcases hx with hx | hx
  · subst x
    simpa only [mul_one] using trace_zero_of_brauer_kernel φ ρ z 1 hz (by simp)
      (Commute.one_right z) a ha (hca ⟨z, hzH⟩) (by rw [map_one]; exact Commute.one_left _) hfix
  · change x = z * y.val.val at hx
    subst x
    exact trace_zero_of_brauer_kernel φ ρ z y.val.val hz hyo
      (mem_centralizer_singleton_iff.mp y.val.property).symm a ha (hca ⟨z, hzH⟩) (hca y.val) hfix

end MathlibExt.GroupTheory.GlaubermanZStar
