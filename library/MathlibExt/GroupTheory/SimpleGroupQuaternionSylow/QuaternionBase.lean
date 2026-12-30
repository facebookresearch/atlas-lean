/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.SimpleGroupQuaternionSylow.AxisColumn
public import MathlibExt.GroupTheory.SimpleGroupQuaternionSylow.QuaternionFusion
import MathlibExt.GroupTheory.SimpleGroupQuaternionSylow.Isolation
import MathlibExt.GroupTheory.SimpleGroupQuaternionSylow.AxisRestriction
import MathlibExt.GroupTheory.SimpleGroupQuaternionSylow.AxisSigns
import MathlibExt.GroupTheory.SimpleGroupQuaternionSylow.ColumnTrace
import MathlibExt.GroupTheory.SimpleGroupQuaternionSylow.SectionShift
import MathlibExt.GroupTheory.SimpleGroupQuaternionSylow.SectionTrace
import MathlibExt.GroupTheory.BurnsidePaqb.ScalarCenter

/-!
# The quaternion Sylow subgroup of order eight

Distinct two-sections give the linear moments. The square of an isolated involution class
supplies the quadratic moment. The small principal column and the restriction to the Sylow
subgroup then yield a nontrivial ordinary character that kills the involution.
-/

namespace MathlibExt.GroupTheory.SimpleGroupQuaternionSylow

open BurnsidePaqb Matrix
open scoped commutatorElement

private theorem two_four_columns {G : Type} [Group G] [Fintype G] (I : Ideal (integralClosure ℤ ℂ))
    [I.IsMaximal] [I.LiesOver (Ideal.span ({2} : Set ℤ))] (t p : G) (ht : t ^ 2 = 1)
    (hp : orderOf p = 4) :
    ∑ c ∈ principalCongruenceClass G I, Irr.charFun G c t * Irr.charFun G c p = 0 := by
  classical
  obtain ⟨j, hji, _, E, hE, hentry⟩ := exists_principal_matrix (G := G) I
  obtain ⟨_, _, _, ⟨r⟩⟩ := block_local_maps I
  let O := integralClosure ℤ ℂ
  have h2 : (2 : O) ∈ I := by
    simpa using (Ideal.mem_of_liesOver I (Ideal.span ({2} : Set ℤ)) 2).mp
      (Ideal.mem_span_singleton_self (2 : ℤ))
  have ch : CharP (O ⧸ I) 2 := (CharP.charP_iff_prime_eq_zero Nat.prime_two).mpr (by
    simpa only [Nat.cast_ofNat, map_ofNat] using (Ideal.Quotient.eq_zero_iff_mem.mpr h2))
  have cz : CharZero (Localization.AtPrime I) := ⟨fun m n he ↦ Nat.cast_injective (R := ℂ)
    (by simpa only [map_natCast] using congrArg j he)⟩
  let T : Equiv.Perm G := (Equiv.mulLeft t).trans (Equiv.mulRight p)
  have hcomm := commute_of_projector_entries j hji E _ hentry t p
  have hz := trace_zero_off_even_cycles r E T ∅ hE hcomm
    (fun _ ↦ Iff.rfl) (fun x _ ↦ even_returns_two_four t p ht hp x) (by simp)
  exact (trace_left_right_columns j E _ hentry t p).symm.trans ((congrArg j hz).trans j.map_zero)

private theorem degree_pos {G : Type} [Group G] [Finite G] (c : Irr G) :
    0 < Module.finrank ℂ (Irr.repBundle G c).val := by
  let V := (Irr.repBundle G c).val
  have hV : CategoryTheory.Simple V := (Irr.repBundle G c).property
  let ρ : Representation ℂ G V := V.ρ
  have hr : ρ.IsIrreducible := irreducible_of_simple_fdrep_aux G V ρ rfl
  have hn : Nontrivial V := IsSimpleModule.nontrivial (MonoidAlgebra ℂ G) ρ.asModule
  exact Module.finrank_pos (R := ℂ) (M := V)

private theorem proper_kernel {G : Type} [Group G] [Fintype G] (c : Irr G) (hc : c ≠ Irr.triv G)
    (t : G) (h : Irr.charFun G c t = Irr.charFun G c 1) :
    ∃ N : Subgroup G, N.Normal ∧ N ≠ ⊤ ∧ t ∈ N := by
  let V := (Irr.repBundle G c).val
  let ρ : Representation ℂ G V := V.ρ
  let K := ρ.asGroupHom.ker
  have hmem (g : G) : g ∈ K ↔ ρ g = 1 := by
    simp only [K, MonoidHom.mem_ker, ← Units.val_inj, Representation.asGroupHom_apply,
      Units.val_one]
  refine ⟨K, inferInstance, ?_, (hmem t).mpr (acts_trivially_of_char_eq_degree c t h)⟩
  intro he
  have hv (g : G) : Irr.charFun G c g = Irr.charFun G c 1 := by
    have hr := (hmem g).mp (he ▸ Subgroup.mem_top g)
    simpa only [Irr.charFun_eq_repBundle_char, Representation.character, map_one] using
      congrArg (LinearMap.trace ℂ V) hr
  have hG : (Fintype.card G : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hz := charInner_orth G c (Irr.triv G)
  simp only [ite_eq_right hc, Irr.charFun_triv, mul_one, hv, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, Nat.card_eq_fintype_card, inv_mul_cancel_left₀ hG, Irr.charFun_one] at hz
  exact (Nat.cast_ne_zero.mpr (degree_pos c).ne' :
    (Module.finrank ℂ (Irr.repBundle G c).val : ℂ) ≠ 0) hz

private theorem zero_defect {G : Type} [Group G] [Fintype G] (P : Sylow 2 G)
    (e : (P : Subgroup G) ≃* QuaternionGroup 2) (f : QuaternionGroup 2 →* G)
    (hf : ∀ q : QuaternionGroup 2, q * q ≠ 1 → IsConj (f (QuaternionGroup.xa 0)) (f q))
    (t p : G) (htf : f (QuaternionGroup.a 2) = t) (hpf : f (QuaternionGroup.xa 0) = p)
    (ht : orderOf t = 2) (hp : orderOf p = 4) (hi : ∀ v : G, IsConj t v → Commute v t → v = t) :
    ∃ c : Irr G, c ≠ Irr.triv G ∧ Irr.charFun G c t = Irr.charFun G c 1 := by
  classical
  obtain ⟨I, hmax, hover⟩ := exists_maximal_over_two
  let B := principalCongruenceClass G I
  let d (c : Irr G) := Module.finrank ℂ (Irr.repBundle G c).val
  choose b r m hb hr hm using fused_quaternion_character_data f hf
  simp only [hpf] at hb
  simp only [htf, Irr.charFun_one] at hr
  simp only [Irr.charFun_one] at hm
  let o := Irr.triv G
  have ho : o ∈ B := trivial_mem_principalCongruenceClass G I
  have hdo : d o = 1 := by exact_mod_cast (Irr.charFun_one G o).symm.trans (Irr.charFun_triv G 1)
  have hbo : b o = 1 := by exact_mod_cast (hb o).symm.trans (Irr.charFun_triv G p)
  have hro : r o = 0 := by
    have htr := hr o
    change Irr.charFun G (Irr.triv G) t = (d o : ℂ) - 4 * r o at htr
    rw [Irr.charFun_triv, hdo, Nat.cast_one] at htr
    have hz : (r o : ℂ) = 0 := by linear_combination htr / 4
    exact_mod_cast hz
  have hres (c : Irr G) : (d c : ℤ) = 4 * m c + 2 * r c - 3 * b c := by
    exact_mod_cast hm c
  have hnorm : ∑ c ∈ B, b c ^ 2 ≤ 4 := by
    have he := quaternion_axis_column_bound P e p hp I
    simp only [hb, Complex.normSq_intCast, ← sq] at he
    exact_mod_cast he
  have heven : Even (orderOf p) := by rw [hp]; decide
  have hd : (∑ c ∈ B, (b c : ℂ) * d c) = 0 := by
    simpa only [B, hb, Irr.charFun_one, d, mul_comm] using
      principal_odd_even_columns I (h := 1) (by simp) heven
  have hl : ∑ c ∈ B, (b c : ℂ) * (d c - 4 * (r c : ℂ)) = 0 := by
    simpa only [B, hr, hb, mul_comm, d] using
      two_four_columns I t p (orderOf_eq_prime_iff.mp ht).1 hp
  have hrl : ∑ c ∈ B, (b c : ℂ) * r c = 0 := by
    have ex (c : Irr G) : (b c : ℂ) * (d c - 4 * (r c : ℂ)) =
        b c * (d c : ℂ) - 4 * (b c * (r c : ℂ)) := by ring
    simp only [ex, Finset.sum_sub_distrib, ← Finset.mul_sum, hd] at hl
    linear_combination -hl / 4
  have hs : ∑ c ∈ B, (d c - 4 * (r c : ℂ)) ^ 2 / d c * b c = 0 := by
    simpa only [B, hr, hb, Irr.charFun_one, d] using principal_moment_zero I t p ht hi heven
  have hrs : ∑ c ∈ B, (b c : ℂ) * ((r c : ℂ) ^ 2 / d c) = 0 := by
    have ex (c : Irr G) : (d c - 4 * (r c : ℂ)) ^ 2 / d c * b c =
        b c * (d c : ℂ) - 8 * (b c * (r c : ℂ)) + 16 * (b c * ((r c : ℂ) ^ 2 / d c)) := by
      have hn : (d c : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (degree_pos c).ne'
      field_simp
      ring
    simp only [ex, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hd, hrl] at hs
    linear_combination hs / 16
  obtain ⟨c, _, hc, hz⟩ := sparse_quaternion_moments B o ho d r m b (fun c _ ↦ degree_pos c)
    hdo hbo hro (fun c _ ↦ hres c) hnorm (by exact_mod_cast hd) (by exact_mod_cast hrl) hrs
  exact ⟨c, hc, by simpa only [hz, Nat.cast_zero, mul_zero, sub_zero, Irr.charFun_one] using hr c⟩

/-- **Brauer–Suzuki for a quaternion Sylow subgroup of order eight.** Suppose a finite group $G$
has a Sylow two-subgroup $P\cong Q_8$, and $t\in P$ has order two. Then $t$ lies in a proper normal
subgroup of $G$. No assumption of simplicity, solvability, or a second involution is needed.

Source: [E. C. Dade, *Character Theory Pertaining to Finite Simple Groups*
(§14, Theorem 14.11, pp. 315–323)][dade1971simple]. -/
public theorem quaternion_involution_in_proper_normal {G : Type} [Group G] [Finite G]
    (P : Sylow 2 G) (e : (P : Subgroup G) ≃* QuaternionGroup 2) (t : G) (htP : t ∈ P)
    (ht : orderOf t = 2) : ∃ N : Subgroup G, N.Normal ∧ N ≠ ⊤ ∧ t ∈ N := by
  classical
  let enumeration : Fintype G := Fintype.ofFinite G
  let f := (P : Subgroup G).subtype.comp e.symm.toMonoidHom
  let z : QuaternionGroup 2 := QuaternionGroup.a 2
  let a : QuaternionGroup 2 := QuaternionGroup.xa 0
  have hu (v : G) (hv : v ∈ P) (ho : orderOf v = 2) : v = f z := by
    let y : P := ⟨v, hv⟩
    have hy : orderOf (e y) = 2 := (e.orderOf_eq y).trans ((Subgroup.orderOf_coe y).symm.trans ho)
    have he := (by decide : ∀ q : QuaternionGroup 2, q ^ 2 = 1 → q ≠ 1 → q = QuaternionGroup.a 2)
      (e y) (orderOf_eq_prime_iff.mp hy).1 (orderOf_eq_prime_iff.mp hy).2
    change (P : Subgroup G).subtype y = (P : Subgroup G).subtype (e.symm (QuaternionGroup.a 2))
    exact congrArg (P : Subgroup G).subtype ((e.symm_apply_apply y).symm.trans (congrArg e.symm he))
  have htZ := hu t htP ht
  have hP : (P : Subgroup G) ≤ Subgroup.centralizer ({t} : Set G) := by
    intro g hg
    apply Subgroup.mem_centralizer_singleton_iff.mpr
    rw [htZ]
    let y : P := ⟨g, hg⟩
    have hq : Commute (e y) z := (by decide : ∀ q : QuaternionGroup 2,
      q * QuaternionGroup.a 2 = QuaternionGroup.a 2 * q) (e y)
    change Commute ((P : Subgroup G).subtype y) (f z)
    simpa only [f, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, e.symm_apply_apply] using
      hq.map f
  have hiso (v : G) (h : IsConj t v) (hv : Commute v t) : v = t := by
    let H := Subgroup.centralizer ({t} : Set G)
    let b : H := ⟨v, Subgroup.mem_centralizer_singleton_iff.mpr hv⟩
    obtain ⟨l, hl⟩ := isConj_iff.mp h
    have ho : orderOf v = 2 := by rw [← hl, ← MulAut.conj_apply, MulEquiv.orderOf_eq, ht]
    obtain ⟨n, hn⟩ := conjugate_in_sylow (P.subtype hP) b ((Subgroup.orderOf_coe b).symm.trans ho)
    have he : (MulAut.conj (n : G)) v = t := (hu _ hn (by
      change orderOf ((MulAut.conj (n : G)) v) = 2
      rw [MulEquiv.orderOf_eq, ho])).trans htZ.symm
    apply (MulAut.conj (n : G)).injective
    rw [he, MulAut.conj_apply, (Subgroup.mem_centralizer_singleton_iff.mp n.property).eq,
      mul_inv_cancel_right]
  have hcomm : t ∈ commutator G := by
    have he : ⁅(QuaternionGroup.a 1 : QuaternionGroup 2), a⁆ = z := by decide
    rw [htZ, ← he, map_commutatorElement, commutator_def]
    exact Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)
  by_cases hperf : commutator G = ⊤
  · have hf (q : QuaternionGroup 2) (hq : q * q ≠ 1) : IsConj (f a) (f q) := by
      apply fused_quaternion_axes hperf P e (x := e.symm a) (y := e.symm q)
      · exact fun h ↦ (by decide : a * a ≠ 1) (by simpa using congrArg e h)
      · exact fun h ↦ hq (by simpa using congrArg e h)
    have hp : orderOf (f a) = 4 := (Subgroup.orderOf_coe (e.symm a)).trans
      ((e.symm.orderOf_eq a).trans (QuaternionGroup.orderOf_xa _))
    obtain ⟨c, hc, hv⟩ := zero_defect P e f hf t (f a) htZ.symm rfl ht hp hiso
    exact proper_kernel c hc t hv
  · exact ⟨commutator G, inferInstance, hperf, hcomm⟩

end MathlibExt.GroupTheory.SimpleGroupQuaternionSylow
