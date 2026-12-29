/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.KrophollerGroup.Internal.Actions
public import MathlibExt.RepresentationTheory.Rep.PermutationDimension

/-!
# An exact sequence for the Kropholler group

Let `G` be the Kropholler group and `V` the rational permutation module of its sites. This file
constructs an exact sequence of `ℚG`-modules `0 ⟶ V ⟶ V³ ⟶ V³ ⟶ V ⟶ ℚ ⟶ 0`, whose differentials
are given by the right translations of the sites by `x`, `y` and `t⁻¹`, which commute with the
action of `G`.

## Main definitions

* `rightX`, `rightY`, `rightT`: the right translations of the sites by `x`, `y` and `t⁻¹`.
* `siteRep`, `siteRep₃`: the permutation module `V` and its third power.
* `augmentation`, `diff₁`, `diff₂`, `diff₃`: the maps of the exact sequence.

## Main results

* `diff₁_augmentation_exact`, `diff₂_diff₁_exact`, `diff₃_diff₂_exact`, `diff₃_mono`,
  `augmentation_epi`: exactness.
-/

@[expose] public section

namespace MathlibExt.GroupTheory.KrophollerGroup

open CategoryTheory CohomologicalDimensionJustNonPolycyclicKourovka12Problem41Wanted
open scoped MonoidAlgebra

/-! ### Right translations of the sites -/

/-- Multiplication by the golden ratio. -/
@[simps] def mulOmega : (ℤ × ℤ) ≃+ (ℤ × ℤ) where
  toFun u := (u.2, u.1 + u.2)
  invFun u := (u.2 - u.1, u.1)
  left_inv u := by ext <;> simp
  right_inv u := by ext <;> simp
  map_add' u v := by ext <;> simp [add_add_add_comm]

/-- Multiplication by `ω` sends `(a, b)` to `(b, a + b)`. -/
add_decl_doc mulOmega_apply

/-- Division by `ω` sends `(a, b)` to `(b - a, a)`. -/
add_decl_doc mulOmega_symm_apply

private lemma mulOmega_omegaPow (n : ℤ) : mulOmega (omegaPow n) = omegaPow (n + 1) := by
  have h := Int.fib_add_two (n - 1)
  rw [show n - 1 + 2 = n + 1 by ring, sub_add_cancel] at h
  ext <;> simp [omegaPow, h]

/-- Right translation by `x`. -/
@[simps] def rightX : Equiv.Perm Site where
  toFun p := ⟨p.level, p.point + (1, 0)⟩
  invFun p := ⟨p.level, p.point - (1, 0)⟩
  left_inv p := by ext <;> simp
  right_inv p := by ext <;> simp

/-- Right translation by `x` preserves the level. -/
add_decl_doc rightX_apply_level

/-- Right translation by `x` adds `(1, 0)` to the lattice point. -/
add_decl_doc rightX_apply_point

/-- Right translation by `x⁻¹` preserves the level. -/
add_decl_doc rightX_symm_apply_level

/-- Right translation by `x⁻¹` subtracts `(1, 0)` from the lattice point. -/
add_decl_doc rightX_symm_apply_point

/-- Right translation by `y`. -/
@[simps] def rightY : Equiv.Perm Site where
  toFun p := ⟨p.level, p.point + (0, 1)⟩
  invFun p := ⟨p.level, p.point - (0, 1)⟩
  left_inv p := by ext <;> simp
  right_inv p := by ext <;> simp

/-- Right translation by `y` preserves the level. -/
add_decl_doc rightY_apply_level

/-- Right translation by `y` adds `(0, 1)` to the lattice point. -/
add_decl_doc rightY_apply_point

/-- Right translation by `y⁻¹` preserves the level. -/
add_decl_doc rightY_symm_apply_level

/-- Right translation by `y⁻¹` subtracts `(0, 1)` from the lattice point. -/
add_decl_doc rightY_symm_apply_point

/-- Right translation by `t⁻¹`. -/
@[simps] def rightT : Equiv.Perm Site where
  toFun p := ⟨p.level + 1, mulOmega p.point⟩
  invFun p := ⟨p.level - 1, mulOmega.symm p.point⟩
  left_inv p := by ext <;> simp
  right_inv p := by ext <;> simp

/-- Right translation by `t⁻¹` raises the level by one. -/
add_decl_doc rightT_apply_level

/-- Right translation by `t⁻¹` acts on lattice points by `mulOmega`. -/
add_decl_doc rightT_apply_point

/-- Right translation by `t` lowers the level by one. -/
add_decl_doc rightT_symm_apply_level

/-- Right translation by `t` acts on lattice points by `mulOmega.symm`. -/
add_decl_doc rightT_symm_apply_point

private lemma rightX_smul (g : KrophollerGroup) (p : Site) : rightX (g • p) = g • rightX p :=
  equivariant_of_gen rightX (fun p => by simp [genX_smul, rightX, add_right_comm])
    (fun p => by simp [genY_smul, rightX, add_right_comm])
    (fun p => by simp [genT_smul, rightX]) g p

private lemma rightY_smul (g : KrophollerGroup) (p : Site) : rightY (g • p) = g • rightY p :=
  equivariant_of_gen rightY (fun p => by simp [genX_smul, rightY, add_right_comm])
    (fun p => by simp [genY_smul, rightY, add_right_comm])
    (fun p => by simp [genT_smul, rightY]) g p

private lemma rightT_smul (g : KrophollerGroup) (p : Site) : rightT (g • p) = g • rightT p :=
  equivariant_of_gen rightT
    (fun p => by
      rw [genX_smul, genX_smul]
      refine Site.ext rfl ?_
      rw [rightT_apply_point, rightT_apply_point, rightT_apply_level, map_add, mulOmega_omegaPow])
    (fun p => by
      rw [genY_smul, genY_smul]
      refine Site.ext rfl ?_
      rw [rightT_apply_point, rightT_apply_point, rightT_apply_level, map_add, mulOmega_omegaPow])
    (fun p => by rw [genT_smul, genT_smul]; ext <;> simp) g p

/-! ### The kernels of the push-forwards -/

open MonoidAlgebra (mapDomainLinearMap)

private lemma push_push {S S' S'' : Type*} (f : S → S') (g : S' → S'') (v : ℚ[S]) :
    mapDomainLinearMap ℚ ℚ g (mapDomainLinearMap ℚ ℚ f v) = mapDomainLinearMap ℚ ℚ (g ∘ f) v :=
  (LinearMap.congr_fun (MonoidAlgebra.mapDomainLinearMap_comp (R := ℚ) (S := ℚ) f g) v).symm

private lemma push_eq_push {S S' S₁ S₂ : Type*} {f : S → S₁} {g : S₁ → S'} {f' : S → S₂}
    {g' : S₂ → S'}
    (h : ∀ s, g (f s) = g' (f' s)) (v : ℚ[S]) :
    mapDomainLinearMap ℚ ℚ g (mapDomainLinearMap ℚ ℚ f v) =
      mapDomainLinearMap ℚ ℚ g' (mapDomainLinearMap ℚ ℚ f' v) := by
  rw [push_push, push_push, show g ∘ f = g' ∘ f' from funext h]

/-- The push-forward along right translation by `x`. -/
noncomputable abbrev rx : ℚ[Site] →ₗ[ℚ] ℚ[Site] := mapDomainLinearMap ℚ ℚ rightX
/-- The push-forward along right translation by `y`. -/
noncomputable abbrev ry : ℚ[Site] →ₗ[ℚ] ℚ[Site] := mapDomainLinearMap ℚ ℚ rightY
/-- The push-forward along right translation by `t⁻¹`. -/
noncomputable abbrev rt : ℚ[Site] →ₗ[ℚ] ℚ[Site] := mapDomainLinearMap ℚ ℚ rightT

private lemma rx_ry (v : ℚ[Site]) : rx (ry v) = ry (rx v) :=
  push_eq_push (fun p => by ext <;> simp) v

private lemma rt_rx (v : ℚ[Site]) : rt (rx v) = ry (rt v) :=
  push_eq_push (fun p => by ext <;> simp [add_right_comm]) v

private lemma rt_ry (v : ℚ[Site]) : rt (ry v) = rx (ry (rt v)) := by
  rw [push_push rightT rightY]
  exact push_eq_push (fun p => by ext <;> simp [add_assoc]) v

/- Forgetting the first coordinate of a site. -/
private def forgetX (p : Site) : ℤ × ℤ := (p.level, p.point.2)

/- Raising the last coordinate by one. -/
private def raise (q : ℤ × ℤ) : ℤ × ℤ := (q.1, q.2 + 1)

private lemma eq_zero_of_rx {v : ℚ[Site]} (h : rx v = v) : v = 0 :=
  MonoidAlgebra.eq_zero_of_mapDomain_eq_self rightX (fun p => p.point.1) (fun p => by simp) h

private lemma eq_zero_of_ry {v : ℚ[Site]} (h : ry v = v) : v = 0 :=
  MonoidAlgebra.eq_zero_of_mapDomain_eq_self rightY (fun p => p.point.2) (fun p => by simp) h

private lemma iterate_raise (q : ℤ × ℤ) (k : ℕ) : raise^[k] q = (q.1, q.2 + k) := by
  induction k with
  | zero => simp
  | succ k ih => rw [Function.iterate_succ_apply', ih]; simp [raise, add_assoc]

private lemma iterate_rightX (p : Site) (k : ℕ) :
    rightX^[k] p = ⟨p.level, p.point + ((k : ℤ), 0)⟩ := by
  induction k with
  | zero => ext <;> simp
  | succ k ih => rw [Function.iterate_succ_apply', ih]; ext <;> simp [add_assoc]

private lemma iterate_add_one (n : ℤ) (k : ℕ) : (fun m : ℤ => m + 1)^[k] n = n + k := by
  induction k with
  | zero => simp
  | succ k ih => rw [Function.iterate_succ_apply', ih]; push_cast; ring

/- Two integers become equal after adding suitable natural numbers. -/
private lemma exists_nat_add (a b : ℤ) : ∃ i j : ℕ, a + i = b + j :=
  ⟨(b - a).toNat, (a - b).toNat, by lia⟩

private lemma exists_of_forgetX {v : ℚ[Site]} (h : mapDomainLinearMap ℚ ℚ forgetX v = 0) :
    ∃ w, v = rx w - w := by
  obtain ⟨g, hg⟩ := MonoidAlgebra.exists_eq_sub_mapDomain rightX forgetX
    (fun q => ⟨⟨q.1, (0, q.2)⟩, rfl⟩) (fun p q hpq => by
      obtain ⟨i, j, hij⟩ := exists_nat_add p.point.1 q.point.1
      refine ⟨i, j, ?_⟩
      rw [iterate_rightX, iterate_rightX]
      simp only [forgetX, Prod.mk.injEq] at hpq
      ext <;> simp [hpq.1, hpq.2, hij]) h
  refine ⟨-g, ?_⟩
  rw [map_neg, sub_neg_eq_add, neg_add_eq_sub]
  exact hg

private lemma forgetX_rx (v : ℚ[Site]) :
    mapDomainLinearMap ℚ ℚ forgetX (rx v) = mapDomainLinearMap ℚ ℚ forgetX v := by
  rw [push_push, show forgetX ∘ rightX = forgetX from funext fun p => by simp [forgetX]]

private lemma forgetX_ry (v : ℚ[Site]) :
    mapDomainLinearMap ℚ ℚ forgetX (ry v) =
      mapDomainLinearMap ℚ ℚ raise (mapDomainLinearMap ℚ ℚ forgetX v) :=
  push_eq_push (fun p => by simp [forgetX, raise]) v

private lemma level_rx (v : ℚ[Site]) :
    mapDomainLinearMap ℚ ℚ Site.level (rx v) = mapDomainLinearMap ℚ ℚ Site.level v := by
  rw [push_push]; rfl

private lemma level_ry (v : ℚ[Site]) :
    mapDomainLinearMap ℚ ℚ Site.level (ry v) = mapDomainLinearMap ℚ ℚ Site.level v := by
  rw [push_push]; rfl

private lemma level_rt (v : ℚ[Site]) :
    mapDomainLinearMap ℚ ℚ Site.level (rt v) =
      mapDomainLinearMap ℚ ℚ (fun n => n + 1) (mapDomainLinearMap ℚ ℚ Site.level v) :=
  push_eq_push (f := rightT) (f' := Site.level) (g' := fun n => n + 1) (fun _ => rfl) v

/- Relations between `rx - 1` and `ry - 1`. -/
private lemma exists_of_rx_ry {a b : ℚ[Site]} (h : (rx a - a) + (ry b - b) = 0) :
    ∃ p, a = p - ry p ∧ b = rx p - p := by
  have h1 : mapDomainLinearMap ℚ ℚ forgetX b = 0 := by
    refine MonoidAlgebra.eq_zero_of_mapDomain_eq_self raise (fun q => q.2) (fun q => rfl) ?_
    have := congrArg (mapDomainLinearMap ℚ ℚ forgetX) h
    rw [map_add, map_sub, map_sub, forgetX_rx, forgetX_ry, sub_self, zero_add, map_zero,
      sub_eq_zero] at this
    exact this
  obtain ⟨p, rfl⟩ := exists_of_forgetX h1
  refine ⟨p, ?_, rfl⟩
  have h2 : a + ry p - p = 0 := by
    refine eq_zero_of_rx ?_
    rw [map_sub, ← rx_ry] at h
    rw [map_sub, map_add, ← sub_eq_zero, ← h]
    abel
  rw [← sub_eq_zero, ← h2]
  abel

/- The kernel of the push-forward to the levels. -/
private lemma exists_of_level {v : ℚ[Site]} (h : mapDomainLinearMap ℚ ℚ Site.level v = 0) :
    ∃ a b, v = (rx a - a) + (ry b - b) := by
  have h0 : mapDomainLinearMap ℚ ℚ Prod.fst (mapDomainLinearMap ℚ ℚ forgetX v) = 0 := by
    rw [push_push]; exact h
  obtain ⟨w, hw⟩ := MonoidAlgebra.exists_eq_sub_mapDomain raise Prod.fst
    Prod.fst_surjective (fun p q hpq => by
      obtain ⟨i, j, hij⟩ := exists_nat_add p.2 q.2
      refine ⟨i, j, ?_⟩
      rw [iterate_raise, iterate_raise]
      ext
      · exact hpq
      · exact hij) h0
  obtain ⟨w', rfl⟩ : ∃ w', mapDomainLinearMap ℚ ℚ forgetX w' = w :=
    MonoidAlgebra.mapDomainLinearMap_surjective (fun q => ⟨⟨q.1, (0, q.2)⟩, rfl⟩) w
  have h1 : mapDomainLinearMap ℚ ℚ forgetX (v - (w' - ry w')) = 0 := by
    rw [map_sub, map_sub, forgetX_ry, sub_eq_zero]
    exact hw
  obtain ⟨a, ha⟩ := exists_of_forgetX h1
  refine ⟨a, -w', ?_⟩
  rw [← ha, map_neg]
  abel

/- The kernel of the augmentation. -/
private lemma exists_of_sum {v : ℚ[Site]} (h : mapDomainLinearMap ℚ ℚ (fun _ => ()) v = 0) :
    ∃ a b c, v = (rx a - a) + (ry b - b) + (rt c - c) := by
  have h0 : mapDomainLinearMap ℚ ℚ (fun _ => ()) (mapDomainLinearMap ℚ ℚ Site.level v) = 0 := by
    rw [push_push]; exact h
  obtain ⟨w, hw⟩ := MonoidAlgebra.exists_eq_sub_mapDomain (fun n : ℤ => n + 1) (fun _ => ())
    (fun _ => ⟨0, rfl⟩) (fun p q _ => by
      obtain ⟨i, j, hij⟩ := exists_nat_add p q
      exact ⟨i, j, by rw [iterate_add_one, iterate_add_one, hij]⟩) h0
  obtain ⟨w', rfl⟩ : ∃ w', mapDomainLinearMap ℚ ℚ Site.level w' = w :=
    MonoidAlgebra.mapDomainLinearMap_surjective (fun n => ⟨⟨n, 0⟩, rfl⟩) w
  have h1 : mapDomainLinearMap ℚ ℚ Site.level (v - (w' - rt w')) = 0 := by
    rw [map_sub, map_sub, level_rt, sub_eq_zero]
    exact hw
  obtain ⟨a, b, hab⟩ := exists_of_level h1
  refine ⟨a, b, -w', ?_⟩
  rw [← hab, map_neg]
  abel

/- If `(rt - 1) c` lies in the sum of the images of `rx - 1` and `ry - 1`, so does `c`. -/
private lemma exists_of_rt {a b c : ℚ[Site]} (h : (rx a - a) + (ry b - b) + (rt c - c) = 0) :
    ∃ q r, c = (rx q - q) + (ry r - r) := by
  refine exists_of_level (MonoidAlgebra.eq_zero_of_mapDomain_eq_self (fun n : ℤ => n + 1) id
    (fun _ => rfl) ?_)
  have := congrArg (mapDomainLinearMap ℚ ℚ Site.level) h
  rw [map_add, map_add, map_sub, map_sub, map_sub, level_rx, level_ry, level_rt, sub_self,
    sub_self, zero_add, zero_add, map_zero, sub_eq_zero] at this
  exact this

/-! ### The differentials -/

/-- The permutation module of the sites. -/
noncomputable abbrev siteRep : Rep ℚ KrophollerGroup := Rep.ofMulAction ℚ KrophollerGroup Site

/-- The third power of the permutation module of the sites. -/
noncomputable abbrev siteRep₃ : Rep ℚ KrophollerGroup := siteRep.prod (siteRep.prod siteRep)

private lemma push_smul {f : Site → Site} (hf : ∀ (g : KrophollerGroup) (p : Site), f
    (g • p) = g • f p)
    (g : KrophollerGroup) (v : ℚ[Site]) :
    mapDomainLinearMap ℚ ℚ f (Representation.ofMulAction ℚ KrophollerGroup Site g v) =
      Representation.ofMulAction ℚ KrophollerGroup Site g (mapDomainLinearMap ℚ ℚ f v) :=
  push_eq_push (f := (g • ·)) (g' := (g • ·)) (hf g) v

/-- The augmentation `V ⟶ ℚ`. -/
noncomputable def augmentation : siteRep ⟶ Rep.trivial ℚ KrophollerGroup ℚ :=
  Rep.ofMulActionHom _ (fun _ => (1 : ℚ)) (fun _ _ => rfl)

@[simp]
private lemma augmentation_single (p : Site) (r : ℚ) : augmentation.hom
    (MonoidAlgebra.single p r) = r :=
  (Rep.ofMulActionHom_single (Rep.trivial ℚ KrophollerGroup ℚ) (fun _ : Site => (1 : ℚ))
    (fun _ _ => rfl) p r).trans (mul_one r)

/-- The underlying module of `V³`. -/
abbrev Triple : Type := ℚ[Site] × ℚ[Site] × ℚ[Site]

/-- The differential `V³ ⟶ V`, `(a, b, c) ↦ (rx - 1) a + (ry - 1) b + (rt - 1) c`. -/
noncomputable def linear₁ : Triple →ₗ[ℚ] ℚ[Site] where
  toFun v := (rx v.1 - v.1) + (ry v.2.1 - v.2.1) + (rt v.2.2 - v.2.2)
  map_add' v w := by simp only [Prod.fst_add, Prod.snd_add, map_add]; abel
  map_smul' c v := by
    simp only [Prod.smul_fst, Prod.smul_snd, map_smul, RingHom.id_apply, smul_add, smul_sub]

/-- The differential `V³ ⟶ V³` given by the three relations between the right translations. -/
noncomputable def linear₂ : Triple →ₗ[ℚ] Triple where
  toFun v := ((v.1 - ry v.1) + v.2.1 - ry (rt v.2.2),
    (rx v.1 - v.1) - rt v.2.1 + v.2.2 - rt v.2.2, (rx v.2.1 - v.2.1) + (ry v.2.2 - v.2.2))
  map_add' v w := by
    simp only [Prod.fst_add, Prod.snd_add, map_add, Prod.mk_add_mk]
    congr 1
    · abel
    · congr 1 <;> abel
  map_smul' c v := by
    simp only [Prod.smul_fst, Prod.smul_snd, map_smul, RingHom.id_apply, smul_add, smul_sub,
      Prod.smul_mk]

/-- The differential `V ⟶ V³`, `e ↦ (-e - ry (rt e), (1 - ry) e, (rx - 1) e)`. -/
noncomputable def linear₃ : ℚ[Site] →ₗ[ℚ] Triple where
  toFun e := (-e - ry (rt e), e - ry e, rx e - e)
  map_add' v w := by
    simp only [map_add, Prod.mk_add_mk]
    congr 1
    · abel
    · congr 1 <;> abel
  map_smul' c v := by
    simp only [map_smul, RingHom.id_apply, smul_sub, Prod.smul_mk, smul_neg]

private lemma linear₁_linear₂ (v : Triple) : linear₁ (linear₂ v) = 0 := by
  simp only [linear₁, linear₂, LinearMap.coe_mk, AddHom.coe_mk, map_add, map_sub, rt_rx, rt_ry,
    rx_ry]
  abel

private lemma linear₂_linear₃ (e : ℚ[Site]) : linear₂ (linear₃ e) = 0 := by
  simp only [linear₂, linear₃, LinearMap.coe_mk, AddHom.coe_mk, map_sub, map_neg, rt_rx, rt_ry,
    rx_ry, Prod.mk_eq_zero]
  refine ⟨?_, ?_, ?_⟩ <;> abel

private lemma linear₁_exact (v : Triple) (h : linear₁ v = 0) : ∃ w, linear₂ w = v := by
  obtain ⟨a, b, c⟩ := v
  obtain ⟨q, r, rfl⟩ := exists_of_rt h
  have h0 := linear₁_linear₂ (0, q, r)
  have h1 : linear₁ ((a, b, (rx q - q) + (ry r - r)) - linear₂ (0, q, r)) = 0 := by
    rw [map_sub, h, h0, sub_zero]
  have h2 : (a, b, (rx q - q) + (ry r - r)) - linear₂ (0, q, r) =
      (a - (q - ry (rt r)), b - (-rt q + r - rt r), 0) := by
    simp only [linear₂, LinearMap.coe_mk, AddHom.coe_mk, map_zero, Prod.mk_sub_mk, sub_self,
      zero_add, zero_sub]
  rw [h2] at h1
  obtain ⟨p, hp, hp'⟩ := exists_of_rx_ry (a := a - (q - ry (rt r))) (b := b - (-rt q + r - rt r))
    (by simpa [linear₁] using h1)
  refine ⟨(p, q, r), ?_⟩
  simp only [linear₂, LinearMap.coe_mk, AddHom.coe_mk, ← hp, ← hp', Prod.mk.injEq, and_true]
  constructor <;> abel

private lemma linear₂_exact (v : Triple) (h : linear₂ v = 0) : ∃ e, linear₃ e = v := by
  obtain ⟨p, q, r⟩ := v
  have h3 : (rx q - q) + (ry r - r) = 0 := congrArg (fun v : Triple => v.2.2) h
  obtain ⟨e, rfl, rfl⟩ := exists_of_rx_ry h3
  have h1 : linear₂ ((p, e - ry e, rx e - e) - linear₃ e) = 0 := by
    rw [map_sub, h, linear₂_linear₃, sub_zero]
  have h2 : (p, e - ry e, rx e - e) - linear₃ e = (p + e + ry (rt e), 0, 0) := by
    simp only [linear₃, LinearMap.coe_mk, AddHom.coe_mk, Prod.mk_sub_mk, sub_self]
    congr 1
    abel
  rw [h2] at h1
  have h4 : p + e + ry (rt e) = 0 := by
    refine eq_zero_of_ry ?_
    have := congrArg (fun v : Triple => v.1) h1
    simp only [linear₂, LinearMap.coe_mk, AddHom.coe_mk, map_zero, add_zero, sub_zero,
      Prod.fst_zero] at this
    exact (sub_eq_zero.1 this).symm
  refine ⟨e, ?_⟩
  simp only [linear₃, LinearMap.coe_mk, AddHom.coe_mk, Prod.mk.injEq, and_true]
  rw [← sub_eq_zero, ← neg_eq_zero, ← h4]
  abel

private lemma linear₃_injective : Function.Injective linear₃ := by
  rw [injective_iff_map_eq_zero]
  intro e h
  exact eq_zero_of_rx (sub_eq_zero.1 (congrArg (fun v : Triple => v.2.2) h))

/-- The differential `V³ ⟶ V` as a morphism of representations. -/
noncomputable def diff₁ : siteRep₃ ⟶ siteRep :=
  Rep.ofHom (LinearMap.intertwiningMap_of_isIntertwiningMap _ _ linear₁ (by
    rintro g ⟨a, b, c⟩
    simp only [Representation.prod_apply_apply, linear₁, LinearMap.coe_mk, AddHom.coe_mk,
      push_smul rightX_smul, push_smul rightY_smul, push_smul rightT_smul, map_add, map_sub]))

/-- The differential `V³ ⟶ V³` as a morphism of representations. -/
noncomputable def diff₂ : siteRep₃ ⟶ siteRep₃ :=
  Rep.ofHom (LinearMap.intertwiningMap_of_isIntertwiningMap _ _ linear₂ (by
    rintro g ⟨a, b, c⟩
    simp only [Representation.prod_apply_apply, linear₂, LinearMap.coe_mk, AddHom.coe_mk,
      push_smul rightX_smul, push_smul rightY_smul, push_smul rightT_smul, map_add, map_sub]))

/-- The differential `V ⟶ V³` as a morphism of representations. -/
noncomputable def diff₃ : siteRep ⟶ siteRep₃ :=
  Rep.ofHom (LinearMap.intertwiningMap_of_isIntertwiningMap _ _ linear₃ (by
    rintro g e
    simp only [Representation.prod_apply_apply, linear₃, LinearMap.coe_mk, AddHom.coe_mk,
      push_smul rightX_smul, push_smul rightY_smul, push_smul rightT_smul, map_neg, map_sub]))

/-- The first differential vanishes on the image of the second. -/
lemma diff₂_comp_diff₁ : diff₂ ≫ diff₁ = 0 := by
  refine Rep.hom_ext (Representation.IntertwiningMap.ext ?_)
  exact LinearMap.ext linear₁_linear₂

/-- The second differential vanishes on the image of the third. -/
lemma diff₃_comp_diff₂ : diff₃ ≫ diff₂ = 0 := by
  refine Rep.hom_ext (Representation.IntertwiningMap.ext ?_)
  exact LinearMap.ext linear₂_linear₃

private lemma push_unit (v : ℚ[Site]) :
    mapDomainLinearMap ℚ ℚ (fun _ => ()) v = .single () (augmentation.hom v) := by
  have h : mapDomainLinearMap ℚ ℚ (fun _ : Site => ()) =
      MonoidAlgebra.lsingle () ∘ₗ augmentation.hom.toLinearMap := by
    refine MonoidAlgebra.lhom_ext' fun p => LinearMap.ext_ring ?_
    simp only [LinearMap.comp_apply, MonoidAlgebra.lsingle_apply,
      MonoidAlgebra.mapDomainLinearMap_single]
    congr 1
    exact (augmentation_single p 1).symm
  exact LinearMap.congr_fun h v

/-- The augmentation vanishes on the image of the first differential. -/
lemma diff₁_comp_augmentation : diff₁ ≫ augmentation = 0 := by
  refine Rep.hom_ext (Representation.IntertwiningMap.ext (LinearMap.ext fun v => ?_))
  have h : mapDomainLinearMap ℚ ℚ (fun _ => ()) (linear₁ v) = 0 := by
    have hc : ∀ f : Site → Site, ∀ w : ℚ[Site],
        mapDomainLinearMap ℚ ℚ (fun _ => ()) (mapDomainLinearMap ℚ ℚ f w) =
          mapDomainLinearMap ℚ ℚ (fun _ => ()) w := fun f w => push_push f _ w
    simp only [linear₁, LinearMap.coe_mk, AddHom.coe_mk, map_add, map_sub, hc, sub_self, add_zero]
  rw [push_unit] at h
  exact MonoidAlgebra.single_eq_zero.1 h

/-- The image of the first differential is the kernel of the augmentation. -/
lemma diff₁_augmentation_exact :
    (ShortComplex.mk diff₁ augmentation diff₁_comp_augmentation).Exact :=
  Rep.exact_of_forall fun v hv => by
    obtain ⟨a, b, c, h⟩ := exists_of_sum (v := v) (by
      rw [push_unit]; exact MonoidAlgebra.single_eq_zero.2 hv)
    exact ⟨(a, b, c), h.symm⟩

/-- The image of the second differential is the kernel of the first. -/
lemma diff₂_diff₁_exact : (ShortComplex.mk diff₂ diff₁ diff₂_comp_diff₁).Exact :=
  Rep.exact_of_forall linear₁_exact

/-- The image of the third differential is the kernel of the second. -/
lemma diff₃_diff₂_exact : (ShortComplex.mk diff₃ diff₂ diff₃_comp_diff₂).Exact :=
  Rep.exact_of_forall linear₂_exact

/-- The third differential is a monomorphism. -/
instance diff₃_mono : Mono diff₃ := (Rep.mono_iff_injective _).2 linear₃_injective

/-- The augmentation is an epimorphism. -/
instance augmentation_epi : Epi augmentation := (Rep.epi_iff_surjective _).2 fun r =>
  ⟨MonoidAlgebra.single origin r, augmentation_single origin r⟩

end MathlibExt.GroupTheory.KrophollerGroup
