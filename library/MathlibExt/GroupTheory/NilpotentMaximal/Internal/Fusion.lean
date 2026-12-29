/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.NilpotentMaximal.Internal.Transvections
public import MathlibExt.GroupTheory.NilpotentMaximal.Internal.CriticalAction
public import MathlibExt.GroupTheory.NilpotentMaximal.Internal.DihedralCentralizer
import Mathlib.Tactic

/-!
# Excluding normal four-groups in a maximal Sylow 2-subgroup of a finite nonabelian simple group
-/

namespace NilpotentMaximal.Internal

open MathlibExt.GroupTheory.TwoAutomorphismSquare (IsMaxAbelian thompson_eq_of_forall_le)
open MathlibExt.GroupTheory.TwoAutomorphismSquare renaming
  thompson → JJ, thompson_le → JJ_le, normalizer_le_normalizer_thompson → nz_le_JJ
open HeinekenWitness.Key renaming
  innerCenter → ZZ
open Subgroup renaming
  mem_centralizer_singleton_iff → mem_St

/-! ## Refinement to Sylow point stabilizers -/

open Subgroup PNilp

namespace Clq

variable {G : Type} [Group G] [Finite G] {S : Sylow 2 G} {z : G} {E : Subgroup G} {e : G}
variable {μ : Subgroup G → ℕ} {a b : G}

lemma Red.refine_syl (R : Red S z e μ a b) (N : NC S z E e)
    (hμ : ∀ P Q : Subgroup G, P < Q → μ P < μ Q) :
    ∃ c d, Red S z e μ c d ∧ MaxP (frame (St c ⊓ St d)) (St c ⊓ frame (St c ⊓ St d)) := by
  set P := St a ⊓ St b
  set M := frame P
  have hPM : P ≤ M := Subgroup.le_normalizer.trans (nz_le_JJ P)
  have hPa : P < St a := by
    refine lt_of_le_of_ne inf_le_left fun he ↦ R.ne ?_
    refine (N.cen.eq_of_cent R.ha R.hb fun x hx ↦ ?_).symm
    have hxP : x ∈ P := by rw [he]; exact mem_St.mpr hx
    exact mem_St.mp hxP.2
  obtain ⟨y, hya, hyP, hyn⟩ := exists_nz (N.cen.isPGroup_cent R.ha) hPa
  obtain ⟨T, hT, haT⟩ := exists_maxP (H := M) (R := St a ⊓ M)
    ((N.cen.isPGroup_cent R.ha).to_le inf_le_left) inf_le_right
  obtain ⟨c, hc, hTc⟩ := N.cen.exists_St hT.2.1
  have hPC : P ≤ St c := (le_inf (show P ≤ St a from inf_le_left) hPM).trans (haT.trans hTc)
  have hcP : c ∈ P := ⟨mem_St.mpr (mem_St.mp (hPC R.a_mem)).symm,
    mem_St.mpr (mem_St.mp (hPC R.b_mem)).symm⟩
  have hbig : P < St a ⊓ St c := lt_of_le_of_ne (le_inf inf_le_left hPC) fun h ↦ hyP
    (h.symm ▸ (show y ∈ St a ⊓ St c from ⟨hya, hTc (haT ⟨hya, nz_le_JJ _ hyn⟩)⟩))
  have hac := (R.max _ R.ha _ hc (hμ _ _ hbig)).mono hbig.le
  obtain ⟨k, hk, hb⟩ := R.conj
  set d := k * c * k⁻¹
  have hd : d ∈ conjugatesOf z := by
    obtain ⟨g, rfl⟩ := isConj_iff.mp hc
    exact isConj_iff.mpr ⟨k * g, by unfold d; group⟩
  have hbd : StOn S z e b d P := by
    rw [hb]; exact (StOn_conj_iff N R.ha hc hk).mpr hac
  have hbad : ¬ StOn S z e c d P := fun hs ↦ R.unst ((hac.trans hs).trans hbd.symm)
  have hPd : P ≤ St d := by
    intro x hx
    apply mem_St_conj.mpr
    apply hPC
    have := nz_conj (Subgroup.inv_mem _ hk) hx
    rwa [inv_inv] at this
  have heq : St c ⊓ St d = P := by
    refine (le_inf hPC hPd).eq_or_lt.resolve_right ?_ |>.symm
    exact fun h ↦ hbad ((R.max _ hc _ hd (hμ _ _ h)).mono h.le)
  have hsm : St c ⊓ M = T := hT.2.2 _ ((N.cen.isPGroup_cent hc).to_le inf_le_left)
    (le_inf hTc hT.1) inf_le_right
  have hsn : St c ⊓ nz P = St a ⊓ nz P := R.syl.2.2 _
    ((N.cen.isPGroup_cent hc).to_le inf_le_left)
    (fun x hx ↦ ⟨hTc (haT ⟨hx.1, nz_le_JJ _ hx.2⟩), hx.2⟩) inf_le_right
  refine ⟨c, d, ⟨hc, hd, mem_St.mp (hPd hcP), ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · intro h; apply hbad; rw [h]; exact fun _ _ ↦ Iff.rfl
  · rw [heq]; exact hbad
  · rw [heq]; exact R.max
  · rw [heq]; exact ⟨k, hk, rfl⟩
  · rw [heq]; change MaxP (nz P) (St c ⊓ nz P); rw [hsn]; exact R.syl
  · rw [heq]; change MaxP M (St c ⊓ M); rwa [hsm]

end Clq

/-! ## Existence of an abelian subgroup moving a point -/

open Subgroup PNilp

namespace Clq

variable {G : Type} [Group G] [Finite G] {S : Sylow 2 G} {z : G} {E : Subgroup G} {e : G}
variable {μ : Subgroup G → ℕ} {a b : G}

lemma mem_max {T A : Subgroup G} (hA : IsMaxAbelian T A) {x : G} (hx : x ∈ T)
    (hc : ∀ y ∈ A, y * x = x * y) : x ∈ A := by
  have h := sup_comm (K := zpowers x) (maxAb_comm hA) (by
    intro u hu v hv
    obtain ⟨i, rfl⟩ := Subgroup.mem_zpowers_iff.mp hu
    obtain ⟨j, rfl⟩ := Subgroup.mem_zpowers_iff.mp hv
    exact ((Commute.refl x).zpow_zpow i j).eq) (by
    intro y hy v hv
    obtain ⟨i, rfl⟩ := Subgroup.mem_zpowers_iff.mp hv
    exact ((show Commute y x from hc y hy).zpow_right i).eq)
  have heq := Subgroup.eq_of_le_of_card_ge le_sup_left (maxAb_card_le hA _
    (sup_le hA.le (Subgroup.zpowers_le.mpr hx)) h)
  rw [heq]; exact Subgroup.mem_sup_right (Subgroup.mem_zpowers _)

lemma center_J {P : Subgroup G} : ZZ P ≤ JJ P := by
  obtain ⟨A, hA⟩ := exists_isMaxAb P
  intro x hx
  obtain ⟨h, c⟩ := mem_ZZ.mp hx
  exact hA.le_thompson (mem_max hA h fun y hy ↦ c y (hA.le hy))

lemma frame_le {P : Subgroup G} : P ≤ frame P := Subgroup.le_normalizer.trans (nz_le_JJ P)

lemma Red.axis_le (R : Red S z e μ a b) : axis (frame (St a ⊓ St b)) a ≤ ZZ (JJ (St a ⊓ St b)) := by
  have h : a ∈ ZZ (St a ⊓ St b) := mem_ZZ.mpr ⟨R.a_mem, fun _ hx ↦ Red.a_cen hx⟩
  have h' : a ∈ ZZ (JJ (St a ⊓ St b)) := mem_ZZ.mpr
    ⟨center_J h, fun _ hx ↦ Red.a_cen (JJ_le _ hx)⟩
  refine (Subgroup.closure_le _).mpr ?_
  rintro _ ⟨m, hm, rfl⟩
  exact nz_conj (nz_le_ZZ _ hm) h'

lemma Red.axis_cent (R : Red S z e μ a b) :
    Cent (axis (frame (St a ⊓ St b)) a) ≤ St a ⊓ St b := by
  obtain ⟨k, hk, he⟩ := R.conj
  intro x hx
  refine ⟨mem_St.mpr (Subgroup.mem_centralizer_iff.mp hx a (subset_closure
    (show a ∈ FF.orb (frame (St a ⊓ St b)) a from ⟨1, Subgroup.one_mem _, by group⟩))).symm,
    mem_St.mpr (Subgroup.mem_centralizer_iff.mp hx b (subset_closure
    (show b ∈ FF.orb (frame (St a ⊓ St b)) a from ⟨k, nz_le_JJ _ hk, he⟩))).symm⟩

lemma Red.actionData (R : Red S z e μ a b) (N : NC S z E e)
    (hT : MaxP (frame (St a ⊓ St b)) (St a ⊓ frame (St a ⊓ St b))) :
    ActionData (frame (St a ⊓ St b)) (St a ⊓ frame (St a ⊓ St b))
      (axis (frame (St a ⊓ St b)) a) a := by
  set P := St a ⊓ St b
  set T := St a ⊓ frame P
  have hPT : P ≤ T := le_inf inf_le_left frame_le
  have hV := R.axis_le
  refine ⟨hT, rfl, rfl, hV.trans ((ZZ_le _).trans ((JJ_le _).trans hPT)),
    fun u hu v hv ↦ (mem_ZZ.mp (hV hv)).2 u (ZZ_le _ (hV hu)), ?_⟩
  by_contra hn
  push Not at hn
  have hJ := thompson_eq_of_forall_le hPT fun A hA ↦ (hn A hA).trans R.axis_cent
  have hnz : St a ≤ frame P := by
    by_contra h
    have hlt : T < St a := lt_of_le_of_ne inf_le_left fun h' ↦ h
      (show St a ≤ frame P by rw [← h']; exact inf_le_right)
    obtain ⟨y, hy, hyT, hny⟩ := exists_nz (N.cen.isPGroup_cent R.ha) hlt
    apply hyT
    exact ⟨hy, by unfold frame; rw [hJ]; exact nz_le_JJ _ hny⟩
  obtain ⟨k, hk, hb⟩ := R.conj
  have hP : P ≠ ⊥ := fun h ↦ N.cen.ne_one R.ha
      (Subgroup.mem_bot.mp (h ▸ R.a_mem : a ∈ (⊥ : Subgroup G)))
  have ha := N.cen.comm_of_normalize R.ha (JJ_ne_bot hP)
    (fun _ hx ↦ Red.a_cen (JJ_le _ hx)) (fun s hs _ hx ↦ nz_conj (hnz (mem_St.mpr hs)) hx)
    (fun _ hx ↦ nz_conj (nz_le_JJ _ hk) hx)
  exact R.ne (hb.trans (mul_inv_eq_iff_eq_mul.mpr ha)).symm

end Clq

/-! ## The obstruction to joint quadratic action -/

open Subgroup PNilp

namespace Clq

variable {G : Type} [Group G] [Finite G] {S : Sylow 2 G} {z : G} {E : Subgroup G} {e : G}
variable {μ : Subgroup G → ℕ} {a b : G}

lemma norm_witness {D P T : Subgroup G} (hp : IsPGroup 2 T) (hPT : P ≤ T) (hDT : D ≤ T)
    (hn : P ≤ nz D) (hdp : ¬ D ≤ P) : ∃ d ∈ D, d ∈ nz P ∧ d ∉ P := by
  have hlt : P < P ⊔ D := lt_of_le_of_ne le_sup_left fun h ↦ hdp (sup_eq_left.mp h.symm)
  obtain ⟨x, hx, hxP, hxn⟩ := exists_nz (hp.to_le (sup_le hPT hDT)) hlt
  rw [← SetLike.mem_coe, coe_mul_of_left_le_normalizer_right P D hn] at hx
  obtain ⟨p, hp, d, hd, rfl⟩ := hx
  change p ∈ P at hp
  exact ⟨d, hd, (Subgroup.mul_mem_cancel_left _ (Subgroup.le_normalizer hp)).mp hxn,
    fun h ↦ hxP (P.mul_mem hp h)⟩

lemma Red.quad_false (R : Red S z e μ a b) (N : NC S z E e)
    (hμ : ∀ P Q : Subgroup G, P < Q → μ P < μ Q) {g : G} (hg : a = g * z * g⁻¹)
    {A : Subgroup G}
    (hA : Pack (St a ⊓ frame (St a ⊓ St b)) (axis (frame (St a ⊓ St b)) a) A)
    (hQ : ∀ h ∈ normalizer ((St a ⊓ St b : Subgroup G) : Set G),
      Together (spread (St a ⊓ frame (St a ⊓ St b)) A) (ep e g h)) : False := by
  set P := St a ⊓ St b
  set T := St a ⊓ frame P
  set D := spread T A
  have hPT : P ≤ T := le_inf inf_le_left frame_le
  have hDT : D ≤ T := spread_le hA.max.le
  have hdp : ¬ D ≤ P := by
    intro h
    have hAP : IsMaxAbelian P A := ⟨(le_spread T A).trans h, hA.max.le_centralizer,
      fun B hB hC ↦ hA.max.card_le B (hB.trans hPT) hC⟩
    exact hA.move fun x hx ↦ Subgroup.mem_centralizer_iff.mpr fun v hv ↦
      ((mem_ZZ.mp (R.axis_le hv)).2 x (hAP.le_thompson hx)).symm
  obtain ⟨d, hd, hdn, hdP⟩ := norm_witness ((N.cen.isPGroup_cent R.ha).to_le
    (show T ≤ St a from inf_le_left)) hPT hDT (hPT.trans spread_normal) hdp
  apply hdP
  refine R.key N hμ ⟨(hDT hd).1, hdn⟩ ?_
  rintro c hc y hy
  have hcZ := R.pts_Zc hc
  by_cases hdc : d ∈ St c
  · exact N.inKa_conj_mem hcZ hdc
  set r := d * y * d⁻¹ * y⁻¹
  have hrP : r ∈ P := P.mul_mem (nz_conj hdn hy) (P.inv_mem hy)
  have hrD : r ∈ D := by
    rw [show r = d * (y * d⁻¹ * y⁻¹) by unfold r; group]
    exact D.mul_mem hd (nz_conj (spread_normal (hPT hy)) (D.inv_mem hd))
  have hrK : inKa S z e c r := by
    obtain ⟨h, hh, hc'⟩ := hc
    have he : c = h * g * z * (h * g)⁻¹ := by rw [hc', hg]; group
    have hrs : r ∈ St (h * g * z * (h * g)⁻¹) := by
      rw [← he]; exact mem_St.mpr (Red.pts_cen ⟨h, hh, hc'⟩ hrP)
    rw [he, N.inKa_iff_comm hrs]
    rcases N.conj_ea hrs with ht | ht
    · exact mul_inv_eq_iff_eq_mul.mp ht
    · exfalso; apply hdc
      have hf := hQ h hh r hrD
      have hcomm := mem_St.mp (N.ea_mem (h * g))
      unfold ep at hf
      rw [ht, hcomm, mul_assoc, mul_inv_cancel, mul_one] at hf
      rw [he]
      exact mem_St.mpr (Subgroup.mem_centralizer_iff.mp hf d hd)
  obtain ⟨u, hu⟩ := isConj_iff.mp hcZ
  have hu := hu.symm
  rw [N.inKa_iff hu] at hrK
  rw [N.inKa_iff hu, N.inKa_iff hu, show u⁻¹ * (d * y * d⁻¹) * u =
    (u⁻¹ * r * u) * (u⁻¹ * y * u) by unfold r; group]
  exact Subgroup.mul_mem_cancel_left _ hrK

end Clq

/-! ## Replacing an index-two subgroup -/

open Subgroup PNilp

namespace Clq

variable {G : Type} [Group G] [Finite G] {S : Sylow 2 G} {z : G} {E : Subgroup G} {e : G}
variable {μ : Subgroup G → ℕ} {a b : G}

lemma exchange_one {T W : Subgroup G} (hW : IsMaxAbelian T W) {f w : G}
    (hf : f ∈ T) (hor : ∀ y ∈ W, y * f * y⁻¹ = f ∨ y * f * y⁻¹ = f * w) :
    IsMaxAbelian T ((W ⊓ St f) ⊔ zpowers f) := by
  classical
  set B := W ⊓ St f
  have hcomm : ∀ x ∈ B, ∀ y ∈ zpowers f, x * y = y * x := by
    intro x hx y hy
    obtain ⟨i, rfl⟩ := Subgroup.mem_zpowers_iff.mp hy
    exact ((show Commute x f from mem_St.mp hx.2).zpow_right i).eq
  have hc := sup_comm (H := B) (fun x hx y hy ↦ (maxAb_comm hW) x hx.1 y hy.1)
    (K := zpowers f) (by
      intro x hx y hy
      obtain ⟨i, rfl⟩ := Subgroup.mem_zpowers_iff.mp hx
      obtain ⟨j, rfl⟩ := Subgroup.mem_zpowers_iff.mp hy
      exact ((Commute.refl f).zpow_zpow i j).eq) hcomm
  apply isMaxAb_of (sup_le (inf_le_left.trans hW.le) (Subgroup.zpowers_le.mpr hf)) hc
  rw [mval_eq hW]
  by_cases h : f ∈ W
  · have hle : W ≤ B ⊔ zpowers f := fun x hx ↦ Subgroup.mem_sup_left
      ⟨hx, mem_St.mpr ((maxAb_comm hW) x hx f h)⟩
    exact Nat.le_of_dvd Nat.card_pos (Subgroup.card_dvd_of_le hle)
  have hex : ∃ t ∈ W, t * f ≠ f * t := by
    by_contra! h'
    exact h (mem_max hW hf h')
  obtain ⟨t, ht, ht'⟩ := hex
  have htf := (hor t ht).resolve_left (mt mul_inv_eq_iff_eq_mul.mp ht')
  have hm : ∀ x ∈ W, x * f ≠ f * x → x * t⁻¹ ∈ B := by
    intro x hx hx'
    refine ⟨W.mul_mem hx (W.inv_mem ht), mem_St.mpr ?_⟩
    have hxf := (hor x hx).resolve_left (mt mul_inv_eq_iff_eq_mul.mp hx')
    have hxt : x * t⁻¹ = t⁻¹ * x := (maxAb_comm hW) _ hx _ (W.inv_mem ht)
    rw [hxt]; apply mul_inv_eq_iff_eq_mul.mp
    calc t⁻¹ * x * f * (t⁻¹ * x)⁻¹ = t⁻¹ * (x * f * x⁻¹) * t := by group
      _ = f := by rw [hxf, ← htf]; group
  let F : W → ↥(B ⊔ zpowers f : Subgroup G) := fun x ↦
    if hh : (x : G) * f = f * x then ⟨x, Subgroup.mem_sup_left ⟨x.2, mem_St.mpr hh⟩⟩
    else ⟨x * t⁻¹ * f, Subgroup.mul_mem _ (Subgroup.mem_sup_left (hm x x.2 hh))
      (Subgroup.mem_sup_right (Subgroup.mem_zpowers f))⟩
  apply Nat.card_le_card_of_injective F
  intro x y he
  have he' := congrArg Subtype.val he
  dsimp only [F] at he'
  split_ifs at he' with hx hy hy
  · exact Subtype.ext he'
  · change (x : G) = (y : G) * t⁻¹ * f at he'
    exact False.elim (h ((W.mul_mem_cancel_left (W.mul_mem y.2 (W.inv_mem ht))).mp
      (he' ▸ x.2)))
  · change (x : G) * t⁻¹ * f = (y : G) at he'
    exact False.elim (h ((W.mul_mem_cancel_left (W.mul_mem x.2 (W.inv_mem ht))).mp
      (he'.symm ▸ y.2)))
  · exact Subtype.ext (mul_right_cancel (mul_right_cancel he'))

lemma NC.flip (N : NC S z E e) {k w f x : G} (hw : w = k * z * k⁻¹) (hf : f = k * e * k⁻¹)
    (hx : x ∈ St w) : x * f * x⁻¹ = f ∨ x * f * x⁻¹ = f * w := by
  rw [hw] at hx; rw [hf, hw]; exact N.conj_ea hx

lemma NC.f_J (N : NC S z E e) {g : G} (hg : a = g * z * g⁻¹)
    (hVT : g * e * g⁻¹ ∈ St a ⊓ St b) : g * e * g⁻¹ ∈ JJ (St a ⊓ St b) := by
  obtain ⟨W, hW⟩ := exists_isMaxAb (St a ⊓ St b)
  exact (exchange_one hW hVT (fun x hx ↦ N.flip hg rfl (hW.le hx).1)).le_thompson
    (Subgroup.mem_sup_right (Subgroup.mem_zpowers _))

end Clq

/-! ## Comparing the two four-groups -/

/- The comparison of normal four-groups is inspired by B. Baumann,
J. Algebra 38 (1976), 119–135, (3.6). -/

open Subgroup PNilp

namespace Clq

variable {G : Type} [Group G] [Finite G] {S : Sylow 2 G} {z : G} {E : Subgroup G} {e : G}
variable {μ : Subgroup G → ℕ} {a b : G}

omit [Finite G] in
lemma flip_comm {f w f' w' : G} (h : w ≠ w') (h2 : w * w = 1)
    (hc : f * w = w * f) (hc' : f' * w' = w' * f')
    (hf : f' * f * f'⁻¹ = f ∨ f' * f * f'⁻¹ = f * w)
    (hf' : f * f' * f⁻¹ = f' ∨ f * f' * f⁻¹ = f' * w') : f * f' = f' * f := by
  rcases hf with hh | hh
  · exact (mul_inv_eq_iff_eq_mul.mp hh).symm
  rcases hf' with hh' | hh'
  · exact mul_inv_eq_iff_eq_mul.mp hh'
  exfalso; apply h
  have h1 : f' * f * f'⁻¹ * f⁻¹ = w := by rw [hh, hc, mul_assoc, mul_inv_cancel, mul_one]
  have h2' : f * f' * f⁻¹ * f'⁻¹ = w' := by rw [hh', hc', mul_assoc, mul_inv_cancel, mul_one]
  calc w = w⁻¹ := (inv_eq_of_mul_eq_one_left h2).symm
    _ = w' := by rw [← h1, ← h2']; group

omit [Finite G] in
lemma eq_of_same_flip {w v u x f : G} (h : w ≠ v) (hu : x * u = u * x)
    (hf : x * f * x⁻¹ = f ∨ x * f * x⁻¹ = f * w)
    (huf : x * (u * f) * x⁻¹ = u * f ∨ x * (u * f) * x⁻¹ = u * f * v) : x * f = f * x := by
  have hh : x * (u * f) * x⁻¹ = u * (x * f * x⁻¹) := by rw [← mul_assoc, hu]; group
  rw [hh, mul_assoc u f v] at huf
  rcases huf with h1 | h1
  · exact mul_inv_eq_iff_eq_mul.mp (mul_left_cancel h1)
  rcases hf with h2 | h2
  · exact mul_inv_eq_iff_eq_mul.mp h2
  exact False.elim (h (mul_left_cancel (h2.symm.trans (mul_left_cancel h1))))

lemma pair_exchange {T W : Subgroup G} (hW : IsMaxAbelian T W) {w w' f f' : G} (hne : w ≠ w')
    (hf : f ∈ T) (hf' : f' ∈ T) (h2 : f * f = 1) (hc : f * f' = f' * f)
    (hflip : ∀ x ∈ W, x * f * x⁻¹ = f ∨ x * f * x⁻¹ = f * w)
    (hflip' : ∀ x ∈ W, x * f' * x⁻¹ = f' ∨ x * f' * x⁻¹ = f' * w')
    (he : ∀ x ∈ W, x * f = f * x ↔ x * f' = f' * x) : f ∈ W ∧ f' ∈ W := by
  have hR := exchange_one hW hf hflip
  have hfR : f' ∈ (W ⊓ St f) ⊔ zpowers f := by
    refine mem_max hR hf' ?_
    have hs : (W ⊓ St f) ⊔ zpowers f ≤ St f' := sup_le
      (fun x hx ↦ mem_St.mpr ((he x hx.1).mp (mem_St.mp hx.2))) (zpowers_le.mpr (mem_St.mpr hc))
    exact fun x hx ↦ mem_St.mp (hs hx)
  have hc1 : ∀ x ∈ W, x * f = f * x := by
    intro x hx
    obtain ⟨u, hu, v, hv, huv⟩ := decomp (U := W ⊓ St f) (V := zpowers f) (by
      intro u hu v hv
      obtain ⟨n, rfl⟩ := Subgroup.mem_zpowers_iff.mp hv
      exact ((show Commute u f from mem_St.mp hu.2).zpow_right n).eq) hfR
    have hv' : v = 1 ∨ v = f := by
      obtain ⟨n, rfl⟩ := Subgroup.mem_zpowers_iff.mp hv
      rcases Int.even_or_odd n with ⟨m, hm⟩ | ⟨m, hm⟩
      · left; rw [hm, ← two_mul, zpow_mul]; simp [sq, h2]
      · right; rw [hm, zpow_add, zpow_mul]; simp [sq, h2]
    rcases hv' with rfl | rfl
    · rw [mul_one] at huv; exact (he x hx).mpr ((maxAb_comm hW) x hx _ (huv ▸ hu.1))
    · exact eq_of_same_flip hne ((maxAb_comm hW) x hx _ hu.1) (hflip x hx)
        (by rw [huv]; exact hflip' x hx)
  exact ⟨mem_max hW hf hc1, mem_max hW hf' fun x hx ↦ (he x hx).mp (hc1 x hx)⟩

end Clq

/-! ## Trivial action by the kernel -/

open Subgroup PNilp

namespace Clq

variable {G : Type} [Group G] [Finite G] {S : Sylow 2 G} {z : G} {E : Subgroup G} {e : G}
variable {μ : Subgroup G → ℕ} {a b : G}

omit [Finite G] in
lemma conj_cc {u f t : G} (h : u * t = t * u) :
    u * (t * f * t⁻¹) = (t * f * t⁻¹) * u ↔ u * f = f * u := by
  rw [← commute_iff_eq, ← mem_St, mem_St_conj,
      show t⁻¹ * u * t = u by rw [mul_assoc, h]; group, mem_St, commute_iff_eq]

lemma decomp_axis {A V : Subgroup G} {f : G} (hf : f ∈ (A ⊓ Cent V) ⊔ V) :
    ∃ u ∈ A ⊓ Cent V, ∃ v ∈ V, u * v = f :=
  decomp (U := A ⊓ Cent V) (V := V)
    (fun _ hu v hv ↦ (Subgroup.mem_centralizer_iff.mp hu.2 v hv).symm) hf

lemma Red.J_central (R : Red S z e μ a b) :
    JJ (St a ⊓ St b) ≤ Cent (axis (frame (St a ⊓ St b)) a) := fun x hx ↦
  Subgroup.mem_centralizer_iff.mpr fun _ hv ↦ ((mem_ZZ.mp (R.axis_le hv)).2 x hx).symm

lemma Pack.outside (R : Red S z e μ a b) {A : Subgroup G}
    (hA : Pack (St a ⊓ frame (St a ⊓ St b)) (axis (frame (St a ⊓ St b)) a) A) :
    ∃ t ∈ A, t * b * t⁻¹ ≠ b := by
  by_contra! h
  have hle : A ≤ St a ⊓ St b := fun t ht ↦
    ⟨(hA.max.le ht).1, mem_St.mpr (mul_inv_eq_iff_eq_mul.mp (h t ht))⟩
  have hAP : IsMaxAbelian (St a ⊓ St b) A := ⟨hle, hA.max.le_centralizer,
    fun B hB hC ↦ hA.max.card_le B (hB.trans (le_inf inf_le_left frame_le)) hC⟩
  exact hA.move (hAP.le_thompson.trans R.J_central)

lemma Red.central_axis_e (R : Red S z e μ a b) (N : NC S z E e) {g : G} (hg : a = g * z * g⁻¹)
    (hVT : g * e * g⁻¹ ∈ St a ⊓ St b) {A : Subgroup G}
    (hA : Pack (St a ⊓ frame (St a ⊓ St b)) (axis (frame (St a ⊓ St b)) a) A) :
    Cent (axis (frame (St a ⊓ St b)) a) ≤ St (g * e * g⁻¹) := by
  set P := St a ⊓ St b
  set M := frame P
  set V := axis M a
  set T := St a ⊓ M
  set W := (A ⊓ Cent V) ⊔ V
  have hPT : P ≤ T := le_inf inf_le_left frame_le
  have hWV : W ≤ Cent V := sup_le inf_le_right ((R.axis_le.trans (ZZ_le _)).trans R.J_central)
  obtain ⟨k, hk, hb⟩ := R.conj
  have hkM : k ∈ M := nz_le_JJ P hk
  have hbV : b ∈ V := subset_closure (show b ∈ FF.orb M a from ⟨k, hkM, hb⟩)
  obtain ⟨t, ht, htb⟩ := Pack.outside R hA
  have htM : t ∈ M := (hA.max.le ht).2
  set w := t * b * t⁻¹
  have hwV : w ∈ V := nz_conj (acts_axis htM) hbV
  set f := k * (g * e * g⁻¹) * k⁻¹
  set f' := t * f * t⁻¹
  have hfJ : f ∈ JJ P := nz_conj hkM (N.f_J hg hVT)
  have hf'J : f' ∈ JJ P := nz_conj htM hfJ
  have hfV := R.J_central hfJ
  have hf'V := R.J_central hf'J
  have hfb : b = (k * g) * z * (k * g)⁻¹ := by rw [hb, hg]; group
  have hfw : w = (t * k * g) * z * (t * k * g)⁻¹ := by unfold w; rw [hfb]; group
  have hff : f = (k * g) * e * (k * g)⁻¹ := by unfold f; group
  have hff' : f' = (t * k * g) * e * (t * k * g)⁻¹ := by unfold f' f; group
  have hflip : ∀ x ∈ Cent V, x * f * x⁻¹ = f ∨ x * f * x⁻¹ = f * b := fun x hx ↦
    N.flip hfb hff (mem_St.mpr (Subgroup.mem_centralizer_iff.mp hx b hbV).symm)
  have hflip' : ∀ x ∈ Cent V, x * f' * x⁻¹ = f' ∨ x * f' * x⁻¹ = f' * w := fun x hx ↦
    N.flip hfw hff' (mem_St.mpr (Subgroup.mem_centralizer_iff.mp hx w hwV).symm)
  have hc := flip_comm (Ne.symm htb) (N.cen.Zc_sq R.hb)
    (Subgroup.mem_centralizer_iff.mp hfV b hbV).symm
    (Subgroup.mem_centralizer_iff.mp hf'V w hwV).symm (hflip _ hf'V) (hflip' _ hfV)
  have hpair := pair_exchange hA.exchange (Ne.symm htb) (hPT (JJ_le _ hfJ)) (hPT (JJ_le _ hf'J))
    (by rw [hff]; exact N.ea_sq _) hc (fun x hx ↦ hflip x (hWV hx)) (fun x hx ↦ hflip' x (hWV hx))
    (by
      intro x hx
      obtain ⟨u, hu, v, hv, rfl⟩ := decomp_axis hx
      rw [prod_comm (Subgroup.mem_centralizer_iff.mp hfV v hv),
        prod_comm (Subgroup.mem_centralizer_iff.mp hf'V v hv)]
      exact (conj_cc ((maxAb_comm hA.max) u hu.1 t ht)).symm)
  obtain ⟨u, hu, v, hv, huv⟩ := decomp_axis hpair.1
  have hdiff : f' * f⁻¹ ∈ V := by
    have htv : t * v * t⁻¹ ∈ V := nz_conj (acts_axis htM) hv
    have hvc := Subgroup.mem_centralizer_iff.mp hu.2 v hv
    have htvc := Subgroup.mem_centralizer_iff.mp hu.2 _ htv
    rw [show f' * f⁻¹ = t * v * t⁻¹ * v⁻¹ by
      unfold f'; rw [← huv, ← hvc]
      calc t * (v * u) * t⁻¹ * (v * u)⁻¹ = (t * v * t⁻¹) * (t * u * t⁻¹) * (v * u)⁻¹ := by group
        _ = _ := by rw [mul_inv_eq_iff_eq_mul.mpr ((maxAb_comm hA.max) t ht u hu.1)]; group]
    exact V.mul_mem htv (V.inv_mem hv)
  have hcent : Cent V ≤ St f := by
    intro x hx
    apply mem_St.mpr
    exact eq_of_same_flip (Ne.symm htb) (Subgroup.mem_centralizer_iff.mp hx _ hdiff).symm
      (hflip _ hx)
      (by rw [inv_mul_cancel_right]; exact hflip' _ hx)
  intro x hx
  have hxx : k * x * k⁻¹ ∈ Cent V := by
    refine Subgroup.mem_centralizer_iff.mpr fun y hy ↦ ?_
    have hy' : k⁻¹ * y * k ∈ V := by
      have := nz_conj (acts_axis (M.inv_mem hkM)) hy; rwa [inv_inv] at this
    rw [← commute_iff_eq, ← mem_St, mem_St_conj, mem_St, commute_iff_eq]
    exact Subgroup.mem_centralizer_iff.mp hx _ hy'
  have := mem_St_conj.mp (hcent hxx)
  rwa [show k⁻¹ * (k * x * k⁻¹) * k = x by group] at this

end Clq

/-! ## Lifting a quadratic action to the four-groups -/

open Subgroup PNilp

namespace Clq

variable {G : Type} [Group G] [Finite G] {S : Sylow 2 G} {z : G} {E : Subgroup G} {e : G}
variable {μ : Subgroup G → ℕ} {a b : G}

lemma Red.lift_pack (R : Red S z e μ a b) (N : NC S z E e) {g : G} (hg : a = g * z * g⁻¹)
    (hVT : g * e * g⁻¹ ∈ St a ⊓ St b) {A : Subgroup G}
    (hA : Pack (St a ⊓ frame (St a ⊓ St b)) (axis (frame (St a ⊓ St b)) a) A) :
    ∀ h ∈ normalizer ((St a ⊓ St b : Subgroup G) : Set G),
      Together (spread (St a ⊓ frame (St a ⊓ St b)) A) (ep e g h) := by
  set P := St a ⊓ St b
  set M := frame P
  set T := St a ⊓ M
  set V := axis M a
  have hcent := R.central_axis_e N hg hVT hA
  intro h hh
  apply together_gen
  rintro _ ⟨t, ht, d, hd, rfl⟩
  change t * d * t⁻¹ * ep e g h * (t * d * t⁻¹)⁻¹ * (ep e g h)⁻¹ ∈ Cent (spread T A)
  set m := t⁻¹ * h
  have hm : m ∈ M := M.mul_mem (M.inv_mem ht.2) (nz_le_JJ _ hh)
  set f := m * (g * e * g⁻¹) * m⁻¹
  have hfJ : f ∈ JJ P := nz_conj hm (N.f_J hg hVT)
  have hfT : f ∈ T := ⟨(JJ_le _ hfJ).1, frame_le (JJ_le _ hfJ)⟩
  have hfW : f ∈ (A ⊓ Cent V) ⊔ V := by
    refine mem_max hA.exchange hfT fun x hx ↦ ?_
    have hxC : x ∈ Cent V := (sup_le inf_le_right ((R.axis_le.trans (ZZ_le _)).trans
      R.J_central)) hx
    apply mem_St.mp
    rw [show f = m * (g * e * g⁻¹) * m⁻¹ from rfl, mem_St_conj]
    apply hcent
    have := nz_conj (nz_cent (acts_axis (M.inv_mem hm))) hxC
    rwa [inv_inv] at this
  obtain ⟨u, hu, v, hv, huf⟩ := decomp_axis hfW
  have hc := hA.quad v hv d (le_spread T A hd)
  have hdf : d * f * d⁻¹ * f⁻¹ = d * v * d⁻¹ * v⁻¹ := by
    rw [← huf, ← Subgroup.mem_centralizer_iff.mp hu.2 v hv]
    calc d * (v * u) * d⁻¹ * (v * u)⁻¹ = d * v * (u * d⁻¹) * u⁻¹ * v⁻¹ := by group
      _ = _ := by rw [(maxAb_comm hA.max) u hu.1 _ (A.inv_mem hd)]; group
  have he : ep e g h = t * f * t⁻¹ := by unfold ep f m; group
  rw [he, show t * d * t⁻¹ * (t * f * t⁻¹) * (t * d * t⁻¹)⁻¹ * (t * f * t⁻¹)⁻¹ =
    t * (d * f * d⁻¹ * f⁻¹) * t⁻¹ by group, hdf]
  exact nz_conj (nz_cent (spread_normal ht)) hc

end Clq

/-! ## The contradiction for the refined pair -/

open Subgroup PNilp

namespace Clq

variable {G : Type} [Group G] [Finite G] {S : Sylow 2 G} {z : G} {E : Subgroup G} {e : G}
variable {μ : Subgroup G → ℕ} {a b : G}

lemma Red.impossible (R : Red S z e μ a b) (N : NC S z E e)
    (hμ : ∀ P Q : Subgroup G, P < Q → μ P < μ Q) : False := by
  obtain ⟨c, d, R', hT⟩ := R.refine_syl N hμ
  obtain ⟨g, hg⟩ := isConj_iff.mp R'.ha
  have hg := hg.symm
  by_cases hVT : g * e * g⁻¹ ∈ St c ⊓ St d
  · obtain ⟨A, hA⟩ := (R'.actionData N hT).pack
    exact R'.quad_false N hμ hg hA (R'.lift_pack N hg hVT hA)
  · exact R'.vtrans_false N hμ hg hVT

end Clq

/-! ## Exclusion of a normal four-group -/

open Subgroup

namespace Clq

variable {G : Type} [Group G] [Finite G] {S : Sylow 2 G} {z : G}

/- The conjugates of the centralizer of `e` are stable. -/
theorem NC.stable {E : Subgroup G} {e : G} (N : NC S z E e) : Stable S z e := by
  by_contra hns
  let μ : Subgroup G → ℕ := fun P ↦ Nat.card P
  have hμ : ∀ P Q : Subgroup G, P < Q → μ P < μ Q := fun P Q h ↦ Subgroup.card_lt_of_lt h
  obtain ⟨a, b, R⟩ := N.reduce μ hμ hns
  exact R.impossible N hμ

/- The case of a normal four-group of `S` that is not central. -/
theorem Cen.no_noncentral_four (C : Cen S z) {E : Subgroup G} (hES : E ≤ S) (hE4 : Nat.card E = 4)
    (hzE : z ∈ E) (hexp : ∀ e ∈ E, e * e = 1) (hn : ∀ s ∈ S, ∀ e ∈ E, s * e * s⁻¹ ∈ E)
    (hnc : ¬ ∀ e ∈ E, ∀ s ∈ S, e * s = s * e) : False := by
  push Not at hnc
  obtain ⟨e, he, s, hs, hes⟩ := hnc
  have N : NC S z E e := ⟨C, hES, hE4, hzE, hexp, hn, he, ⟨s, hs, fun h ↦ hes h.symm⟩⟩
  exact N.not_stable N.stable

end Clq

/-- In a finite nonabelian simple group, a Sylow 2-subgroup maximal as a proper subgroup has no
normal four-group. -/
public theorem no_normal_four_group {G : Type} [Group G] [Finite G] {S : Sylow 2 G}
    (H : TwoGrp.Max S) : TwoGrp.NoFour S := by
  intro E hEn hE4 hexp
  have hE1 : E ≠ ⊥ := by
    rintro rfl; rw [Subgroup.card_bot] at hE4; omega
  obtain ⟨z, hzE, hzc, hz2⟩ := TwoGrp.exists_central S.isPGroup hE1
  set E' : Subgroup G := E.map (S : Subgroup G).subtype with hE'
  have hE'S : E' ≤ S := by rintro _ ⟨e, -, rfl⟩; exact e.2
  have hE'4 : Nat.card E' = 4 := by
    rw [hE', Subgroup.card_map_of_injective (Subgroup.subtype_injective _), hE4]
  have hzS : (z : G) ∈ S := z.2
  have hz1 : (z : G) ≠ 1 := by
    intro h
    have : z = 1 := Subtype.ext h
    rw [this, orderOf_one] at hz2
    omega
  have C : Clq.Cen S (z : G) := {
    max := H
    mem := hzS
    ne := hz1
    sq := by
      have := pow_orderOf_eq_one z
      rw [hz2, sq] at this
      exact congrArg Subtype.val this
    cen := fun g hg ↦ by
      have := hzc ⟨g, hg⟩
      exact congrArg Subtype.val this }
  have hexp' : ∀ e ∈ E', e * e = 1 := by
    rintro _ ⟨e, he, rfl⟩
    exact congrArg Subtype.val (hexp e he)
  by_cases hcen : ∀ e ∈ E', ∀ s ∈ S, e * s = s * e
  · exact C.no_central_four hE'S hE'4 hcen
  · refine C.no_noncentral_four hE'S hE'4 ⟨z, hzE, rfl⟩ hexp' (fun s hs _ ⟨e, he, hee⟩ ↦ ?_) hcen
    rw [← hee]
    exact ⟨⟨s, hs⟩ * e * ⟨s, hs⟩⁻¹, hEn.conj_mem e he ⟨s, hs⟩, rfl⟩

end NilpotentMaximal.Internal
