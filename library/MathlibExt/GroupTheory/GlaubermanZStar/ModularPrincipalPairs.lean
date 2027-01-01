/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.GroupTheory.GlaubermanZStar.EmbeddedCenter
import MathlibExt.GroupTheory.GlaubermanZStar.DefectLift
import Mathlib.Data.Fintype.Pigeonhole

/-!
# Principal pairs in a finite modular group algebra

Work inside one ambient group algebra. A nonprincipal summand in a projected principal
block would have to vanish under projection at every larger two-subgroup of the
normalizer. Its surviving coefficients therefore belong to classes on which normalizer
fusion is already full fusion. Such an idempotent lifts from the ambient center, contrary
to minimality of the principal block.
-/

namespace MathlibExt.GroupTheory.GlaubermanZStar

open Subgroup MonoidAlgebra

variable {G k : Type*} [Group G] [Field k]

local notation "C(" P ")" => centralizer (P : Set _)
local notation "N(" P ")" => normalizer (P : Set _)
local notation "E(" H ")" => subgroupPrincipal k H

open Classical in
private theorem cut_at (P : Subgroup G) (a : MonoidAlgebra k G) (x : G) :
    (brauerCut P a).coeff x = if x ∈ C(P) then a.coeff x else 0 := rfl

private theorem cut_fixed {P : Subgroup G} {a : MonoidAlgebra k G}
    (ha : ∀ x ∉ C(P), a.coeff x = 0) : brauerCut P a = a := by
  classical
  ext x
  by_cases h : x ∈ C(P) <;> simp [cut_at, h, ha]

private theorem cut_trans {P Q : Subgroup G} (hle : P ≤ Q) (a : MonoidAlgebra k G) :
    brauerCut Q (brauerCut P a) = brauerCut Q a := by
  classical
  ext x
  by_cases h : x ∈ C(Q)
  · simp [cut_at, h, centralizer_le (show (P : Set G) ⊆ Q from hle) h]
  · simp [cut_at, h]

private theorem cut_sub (P : Subgroup G) (a b : MonoidAlgebra k G) :
    brauerCut P (a - b) = brauerCut P a - brauerCut P b := by
  classical
  ext x
  by_cases h : x ∈ C(P) <;> simp [cut_at, h]

variable [Finite G]

private theorem centralizer_normalized {P : Subgroup G} {g : G} (hg : g ∈ N(P)) :
    g ∈ normalizer ((centralizer (P : Set G) : Subgroup G) : Set G) := by
  apply mem_normalizer_iff_map_conj_eq.mpr
  apply eq_of_le_of_card_ge
  · change (centralizer (P : Set G)).map (MulAut.conj g).toMonoidHom ≤ centralizer (P : Set G)
    have h := map_centralizer_le_centralizer_image (P : Set G) (MulAut.conj g).toMonoidHom
    simpa only [MulEquiv.coe_toMonoidHom, mem_normalizer_iff_conj_image_eq.mp hg] using h
  · rw [card_map_of_injective (MulAut.conj g).injective]

private theorem cut_center {H P : Subgroup G} {a : MonoidAlgebra k G} (ha : InSubgroupCenter H a) :
    InSubgroupCenter (H ⊓ C(P)) (brauerCut P a) ∧
      InSubgroupCenter (H ⊓ N(P)) (brauerCut P a) := by
  classical
  have hs (x : G) (hx : x ∉ H ⊓ C(P)) : (brauerCut P a).coeff x = 0 := by
    by_cases h : x ∈ C(P)
    · simp [cut_at, h, ha.1 x (fun hH ↦ hx ⟨hH, h⟩)]
    · simp [cut_at, h]
  have hle : H ⊓ C(P) ≤ H ⊓ N(P) := inf_le_inf_left _ (centralizer_le_normalizer _)
  have hinv (g : G) (hg : g ∈ H ⊓ N(P)) (x : G) :
      (brauerCut P a).coeff (MulAut.conj g x) = (brauerCut P a).coeff x := by
    have h := (mem_normalizer_iff.mp (centralizer_normalized hg.2) x).symm
    change MulAut.conj g x ∈ C(P) ↔ x ∈ C(P) at h
    simp only [cut_at, h, ha.2 _ hg.1]
  exact ⟨⟨hs, fun g hg ↦ hinv g (hle hg)⟩, ⟨fun x hx ↦ hs x (fun h ↦ hx (hle h)), hinv⟩⟩

private theorem center_of_normalized {H C : Subgroup G} (hle : C ≤ H) (hn : H ≤ N(C)) :
    InSubgroupCenter H E(C) := by
  obtain ⟨hc, _⟩ := subgroupPrincipal_spec k C
  refine ⟨fun x hx ↦ hc.1 x (fun h ↦ hx (hle h)), fun h hh x ↦ ?_⟩
  have he := subgroupPrincipal_conj k C (hn hh)
  have he' := congrArg (fun a : MonoidAlgebra k G ↦ a.coeff (MulAut.conj h x)) he.symm
  simpa only [coeff_domCongr, MulEquiv.symm_apply_apply] using he'

variable [Finite k] [CharP k 2]

private theorem cut_principal_product {H P : Subgroup G} (hP : IsPGroup 2 P) (hpH : P ≤ H) :
    E(H ⊓ C(P)) * brauerCut P E(H) = E(H ⊓ C(P)) := by
  obtain ⟨hc, he, ha, _⟩ := subgroupPrincipal_spec k H
  have hi := fun p : P ↦ hc.2 p.val (hpH p.property)
  apply (subgroupPrincipal_spec k (H ⊓ C(P))).2.2.2 _ (cut_center hc).1
  · change brauerCut P E(H) * brauerCut P E(H) = _
    rw [← brauerCut_mul hP hi hi, he.eq]
  · exact (augmentation_brauerCut hP _ hi).trans ha

/-- **Principal projection at a normal two-subgroup.** Let $P$ be a normal $2$-subgroup of
$H\le G$, with $G$ finite, and let $k$ be a finite field of characteristic two. Restricting
the coefficients of the modular principal idempotent of $H$ to elements centralizing $P$
gives precisely the modular principal idempotent of $C_H(P)$.

Source: [E. C. Dade, *Character Theory Pertaining to Finite Simple Groups*
(§13, Theorem 13.27, normal-subgroup case)][dade1971blocknotes]. -/
public theorem brauerCut_principal_of_normalized (H P : Subgroup G) (hP : IsPGroup 2 P)
    (hpH : P ≤ H) (hn : H ≤ N(P)) : brauerCut P E(H) = E(H ⊓ C(P)) := by
  let C := H ⊓ C(P)
  have hNC : H ≤ N(C) := by
    intro g hg
    apply mem_normalizer_iff.mpr
    intro x
    exact (mem_normalizer_iff.mp (le_normalizer hg) x).and
      (mem_normalizer_iff.mp (centralizer_normalized (hn hg)) x)
  have hmem : InSubgroupCenter H E(C) := center_of_normalized inf_le_left hNC
  have hcfix : brauerCut P E(C) = E(C) := cut_fixed (fun x hx ↦
    (subgroupPrincipal_spec k C).1.1 _ (fun h ↦ hx h.2))
  obtain ⟨hc, he, ha, hleast⟩ := subgroupPrincipal_spec k H
  obtain ⟨_, hCe, hCa, _⟩ := subgroupPrincipal_spec k C
  have hmul := hleast _ hmem hCe hCa
  have hreverse := congrArg (brauerCut P) hmul
  rw [brauerCut_mul hP (fun p : P ↦ hc.2 p.val (hpH p.property))
    (fun p : P ↦ hmem.2 p.val (hpH p.property)), hcfix] at hreverse
  have hcomm : Commute (brauerCut P E(H)) E(C) :=
    ((cut_center (P := P) hc).1).commute (subgroupPrincipal_spec k C).1
  exact hreverse.symm.trans (hcomm.eq.trans (cut_principal_product hP hpH))

private theorem exists_positive_idempotent_power {M : Type*} [Monoid M] [Finite M] (x : M) :
    ∃ n : ℕ, 0 < n ∧ IsIdempotentElem (x ^ n) := by
  have hex : ∃ u v : ℕ, u < v ∧ x ^ u = x ^ v := by
    obtain ⟨u, v, huv, h⟩ := Finite.exists_ne_map_eq_of_infinite (fun n : ℕ ↦ x ^ n)
    rcases lt_or_gt_of_ne huv with hl | hl
    · exact ⟨u, v, hl, h⟩
    · exact ⟨v, u, hl, h.symm⟩
  obtain ⟨u, v, huv, h⟩ := hex
  let s := v - u
  have hs : 0 < s := Nat.sub_pos_of_lt huv
  have hstep : x ^ (u + s) = x ^ u := by rw [show u + s = v by dsimp [s]; omega, ← h]
  have hper (j : ℕ) : x ^ (u + j * s) = x ^ u := by
    induction j with
    | zero => simp
    | succ j ih => rw [Nat.succ_mul, ← Nat.add_assoc, pow_add, ih, ← pow_add, hstep]
  let n := (u + 1) * s
  have hn : u ≤ n := le_trans (Nat.le_succ _) (Nat.le_mul_of_pos_right _ hs)
  obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le hn
  refine ⟨n, Nat.mul_pos (Nat.succ_pos u) hs, ?_⟩
  change x ^ n * x ^ n = x ^ n
  calc
    _ = x ^ (u + n) * x ^ r := by rw [← pow_add, ← pow_add, Nat.add_right_comm, ← hr]
    _ = x ^ u * x ^ r := by rw [hper (u + 1)]
    _ = x ^ n := by rw [← pow_add, ← hr]

private theorem cut_pow {H P : Subgroup G} (hp : IsPGroup 2 P) (hle : P ≤ H)
    {a : MonoidAlgebra k G} (ha : InSubgroupCenter H a) (n : ℕ) :
    brauerCut P (a ^ n) = (brauerCut P a) ^ n := by
  classical
  induction n with
  | zero =>
    simp only [pow_zero]
    apply cut_fixed
    intro x hx
    have hx1 : (1 : G) ≠ x := fun h ↦ hx (h ▸ (centralizer (P : Set G)).one_mem)
    simp [one_def, hx1]
  | succ n ih =>
    rw [pow_succ, pow_succ, brauerCut_mul hp (fun p : P ↦ (ha.pow n).2 p.val (hle p.property))
      (fun p : P ↦ ha.2 p.val (hle p.property)), ih]

/-- **Modular principal-block correspondence for two-subgroups.** Let $k$ be a finite field of
characteristic two, $H$ a subgroup of a finite group $G$, and $P$ a $2$-subgroup of $H$.
The coefficients of the modular principal idempotent of $H$ on $C_G(P)$, extended by zero
elsewhere, give exactly the principal idempotent of $C_H(P)$ inside $k[G]$.

Source: [E. C. Dade, *Character Theory Pertaining to Finite Simple Groups*
(§13, (13.7) and Theorem 13.27)][dade1971blocknotes]. -/
public theorem brauerCut_principal (H P : Subgroup G) (hP : IsPGroup 2 P) (hpH : P ≤ H) :
    brauerCut P E(H) = E(H ⊓ C(P)) := by
  classical
  by_cases hn : H ≤ N(P)
  · exact brauerCut_principal_of_normalized H P hP hpH hn
  let M := H ⊓ N(P)
  let C := H ⊓ C(P)
  let L := brauerCut P E(H)
  let d := E(C)
  let w := L - d
  have hMC : C ≤ M := inf_le_inf_left _ (centralizer_le_normalizer _)
  have hMH : M < H := lt_of_le_of_ne inf_le_left (fun h ↦ hn (h ▸ (inf_le_right : M ≤ N(P))))
  have hPM : P ≤ M := le_inf hpH le_normalizer
  have hNC : M ≤ N(C) := by
    intro g hg
    apply mem_normalizer_iff.mpr
    intro x
    exact (mem_normalizer_iff.mp (le_normalizer hg.1) x).and
      (mem_normalizer_iff.mp (centralizer_normalized hg.2) x)
  obtain ⟨hc, he, ha, hmin⟩ := subgroupPrincipal_spec k H
  obtain ⟨hdC, hdd, hda, _⟩ := subgroupPrincipal_spec k C
  have hi := fun p : P ↦ hc.2 p.val (hpH p.property)
  have hLL : L * L = L := by
    rw [show L = brauerCut P E(H) from rfl, ← brauerCut_mul hP hi hi, he.eq]
  have hDL : d * L = d := cut_principal_product hP hpH
  have hLC : InSubgroupCenter C L := (cut_center hc).1
  have hLM : InSubgroupCenter M L := (cut_center hc).2
  have hLD : L * d = d := (hLC.commute hdC).eq.trans hDL
  have hdd' : d * d = d := hdd.eq
  have hw : w * w = w := by simp [w, mul_sub, sub_mul, hLL, hDL, hLD, hdd']
  have hLw : L * w = w := by rw [show w = L - d from rfl, mul_sub, hLL, hLD]
  have hw0 : lift k k G 1 w = 0 := by
    change lift k k G 1 (brauerCut P E(H) - d) = 0
    rw [map_sub, augmentation_brauerCut hP _ hi, ha, hda, sub_self]
  have hwQ (Q : Subgroup G) (hlt : P < Q) (hQM : Q ≤ M) (hQ : IsPGroup 2 Q) :
      brauerCut Q w = 0 := by
    have hQH := hQM.trans hMH.le
    have hiH := brauerCut_principal H Q hQ hQH
    have hiM := brauerCut_principal M Q hQ hQM
    have heqC : M ⊓ C(P) = C := by
      exact le_antisymm (inf_le_inf_right _ hMH.le) (le_inf hMC inf_le_right)
    have heqQ : M ⊓ C(Q) = H ⊓ C(Q) := by
      apply le_antisymm (inf_le_inf_right _ hMH.le)
      intro x hx
      exact ⟨⟨hx.1, centralizer_le_normalizer _ (centralizer_le hlt.le hx.2)⟩, hx.2⟩
    have hent := brauerCut_principal_of_normalized (k := k) M P hP hPM inf_le_right
    rw [heqC] at hent
    change brauerCut Q (brauerCut P E(H) - d) = 0
    rw [cut_sub, cut_trans hlt.le, show d = brauerCut P E(M) from hent.symm, cut_trans hlt.le,
      hiH, hiM, heqQ, sub_self]
  obtain ⟨a, haH, hcut⟩ := exists_defect_lift hP hpH w (hLC.sub hdC)
    (hLM.sub (center_of_normalized hMC hNC)) hwQ
  have haug : lift k k G 1 a = 0 := by
    rw [← augmentation_brauerCut hP a (fun p : P ↦ haH.2 p.val (hpH p.property)), hcut, hw0]
  have instF : Finite (MonoidAlgebra k G) := Finite.of_injective
    (fun v : MonoidAlgebra k G ↦ (v.coeff : G → k)) (fun _ _ h ↦
      MonoidAlgebra.ext (Finsupp.ext (congrFun h)))
  obtain ⟨n, hn, hid⟩ := exists_positive_idempotent_power a
  have hone : InSubgroupCenter H (1 : MonoidAlgebra k G) := by
    refine ⟨fun x hx ↦ ?_, fun h _ x ↦ ?_⟩
    · have hne : (1 : G) ≠ x := fun e ↦ hx (e ▸ H.one_mem)
      simp [one_def, hne]
    · by_cases hx : x = 1
      · simp [hx]
      · have hne : MulAut.conj h x ≠ 1 := fun he ↦ hx ((MulAut.conj h).map_eq_one_iff.mp he)
        simp only [one_def, coeff_single, Finsupp.single_apply, ite_eq_right (Ne.symm hx),
          ite_eq_right (Ne.symm hne)]
  have hkill := hmin (1 - a ^ n) (hone.sub (haH.pow n)) (by
    change (1 - a ^ n) * (1 - a ^ n) = _
    simp [mul_sub, sub_mul, hid.eq]) (by rw [map_sub, map_one, map_pow, haug, zero_pow hn.ne',
      sub_zero])
  have hzero : E(H) * a ^ n = 0 := by simpa only [mul_sub, mul_one, sub_eq_self] using hkill
  have hproj := congrArg (brauerCut P) hzero
  rw [brauerCut_mul hP hi (fun p : P ↦ (haH.pow n).2 p.val (hpH p.property)), cut_pow hP hpH haH,
    hcut, (show IsIdempotentElem w from hw).pow_eq hn.ne'] at hproj
  have hcut0 : brauerCut P (0 : MonoidAlgebra k G) = 0 := cut_fixed (by simp)
  change L * w = _ at hproj
  exact sub_eq_zero.mp (hLw.symm.trans (hproj.trans hcut0))
termination_by (Nat.card H, Nat.card H - Nat.card P)
decreasing_by
  · apply Prod.Lex.right
    have hPQ := card_lt_of_lt hlt
    exact Nat.sub_lt_sub_left (hPQ.trans_le (card_le_of_le hQH)) hPQ
  · exact Prod.Lex.left _ _ (card_lt_of_lt hMH)

end MathlibExt.GroupTheory.GlaubermanZStar
