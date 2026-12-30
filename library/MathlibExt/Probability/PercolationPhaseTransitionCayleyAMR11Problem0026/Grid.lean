/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.PercolationPhaseTransitionCayleyAMR11Problem0026.Quotient
import Mathlib

/-!
# A commuting grid from slow growth

Pass to the kernel of a virtual cyclic quotient. The disjoint translates of its balls save
one degree. The descent stops when the kernel is infinite virtually cyclic.
-/

open Filter Function Subgroup Multiplicative

namespace MathlibExt.Probability.CayleyPhaseTransition

variable {G ι : Type} [Group G] [Finite ι] (P : Group.Generators G ι)

private def boundedAlong (d : ℕ) := ∃ C : ℕ, ∃ᶠ n in atTop, P.growth n ≤ C * (n + 1) ^ d

private theorem growUnbounded [Infinite G] : ¬ boundedAlong P 0 := by
  rintro ⟨C, hC⟩
  obtain ⟨S, hs⟩ := Infinite.exists_subset_card_eq G (C + 1)
  obtain ⟨n, hn, h⟩ := frequently_atTop.mp hC (S.sup P.wordLength)
  have := P.finite_wordLength_le n
  have hc : Nat.card S ≤ P.growth n := Nat.card_le_card_of_injective
    (fun x => ⟨x.val, (Finset.le_sup (f := P.wordLength) x.property).trans hn⟩)
    (fun x y hxy => Subtype.ext (by simpa using congrArg Subtype.val hxy))
  rw [Nat.card_eq_fintype_card, Fintype.card_coe, hs] at hc
  simp only [pow_zero, mul_one] at h
  omega

private theorem lowerDegree {d : ℕ} (h : boundedAlong P (d + 1)) (H : Subgroup G)
    (f : H →* Multiplicative ℤ) (hf : Surjective f) {κ : Type} [Finite κ]
    (Q : Group.Generators f.ker κ) : boundedAlong Q d := by
  obtain ⟨C, hC⟩ := h
  obtain ⟨t, ht⟩ := hf (ofAdd 1)
  obtain ⟨A, hA⟩ := P.exists_wordLength_le_mul_of_monoidHom Q (H.subtype.comp f.ker.subtype)
  let B := P.wordLength t.val
  let M := A + B + 1
  have hM : 0 < M := Nat.succ_pos _
  have hpow (i : ℕ) : P.wordLength (t.val ^ i) ≤ B * i := by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [pow_succ, Nat.mul_succ]
      exact (P.wordLength_mul_le _ _).trans (Nat.add_le_add_right ih _)
  refine ⟨C * M ^ (d + 1), frequently_atTop.mpr fun m => ?_⟩
  obtain ⟨n, hn, hn'⟩ := frequently_atTop.mp hC (m * M)
  let r := n / M
  refine ⟨r, (Nat.le_div_iff_mul_le hM).mpr hn, ?_⟩
  have hsize (x : {g : f.ker // Q.wordLength g ≤ r}) (i : Fin (r + 1)) :
      P.wordLength (x.val.val.val * t.val ^ i.val) ≤ n := by
    have hx : P.wordLength x.val.val.val ≤ A * r :=
      (hA x.val).trans (Nat.mul_le_mul_left _ x.property)
    have hi := (hpow i.val).trans (Nat.mul_le_mul_left _ (Nat.le_of_lt_succ i.isLt))
    apply (P.wordLength_mul_le _ _).trans
    apply (Nat.add_le_add hx hi).trans
    rw [← Nat.add_mul]
    exact (Nat.mul_le_mul_right r (Nat.le_succ _)).trans (Nat.mul_div_le n M)
  let ψ : {g : f.ker // Q.wordLength g ≤ r} × Fin (r + 1) → {g // P.wordLength g ≤ n} :=
    fun z => ⟨_, hsize z.1 z.2⟩
  have hi : Injective ψ := by
    rintro ⟨x, i⟩ ⟨y, j⟩ hxy
    have hv := congrArg Subtype.val hxy
    have he : x.val.val * t ^ i.val = y.val.val * t ^ j.val := Subtype.ext hv
    have he' := congrArg (fun u => (f u).toAdd) he
    simp only [map_mul, map_pow, MonoidHom.mem_ker.mp x.val.property,
      MonoidHom.mem_ker.mp y.val.property, one_mul, ht, toAdd_pow, toAdd_ofAdd,
      nsmul_eq_mul, mul_one] at he'
    have hij : i = j := Fin.ext (by exact_mod_cast he')
    subst j
    exact Prod.ext (Subtype.ext (Subtype.ext (mul_right_cancel he))) rfl
  have := P.finite_wordLength_le n
  have hw := Nat.card_le_card_of_injective ψ hi
  rw [Nat.card_prod, Nat.card_fin] at hw
  have hlast : n + 1 ≤ M * (r + 1) := Nat.lt_mul_div_succ n hM
  apply Nat.le_of_mul_le_mul_right _ (Nat.succ_pos r)
  calc
    Q.growth r * (r + 1) ≤ P.growth n := hw
    _ ≤ C * (M * (r + 1)) ^ (d + 1) := hn'.trans (by gcongr)
    _ = C * M ^ (d + 1) * (r + 1) ^ d * (r + 1) := by rw [mul_pow, pow_succ (r + 1)]; ring

private theorem infiniteKernel (hn : ¬ Group.IsVirtuallyCyclic G) (H : Subgroup G)
    (hi : H.FiniteIndex) (f : H →* Multiplicative ℤ) (hf : Surjective f) : Infinite f.ker := by
  obtain ⟨t, ht⟩ := hf (ofAdd 1)
  refine ⟨fun hfin => hn ⟨(zpowers t).map H.subtype,
    isCyclic_of_surjective _ (H.subtype.subgroupMap_surjective _), ?_⟩⟩
  have ht' : (zpowers t).FiniteIndex := by
    rw [finiteIndex_iff_finite_quotient]
    apply Finite.of_surjective (fun x : f.ker => (x.val : H ⧸ zpowers t))
    intro q
    obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective q
    let i := -(f y).toAdd
    have hk : y * t ^ i ∈ f.ker := by
      rw [MonoidHom.mem_ker, map_mul, map_zpow, ht, ← ofAdd_zsmul, zsmul_eq_mul, mul_one,
        Int.cast_id, show ofAdd i = (f y)⁻¹ from rfl, mul_inv_cancel]
    exact ⟨⟨_, hk⟩, QuotientGroup.mk_mul_of_mem y ((zpowers t).zpow_mem (mem_zpowers t) i)⟩
  exact ⟨by rw [index_map_subtype]; exact mul_ne_zero ht'.1 hi.1⟩

private theorem fixedPower [Infinite G] [Group.IsVirtuallyCyclic G] (σ : MulAut G) :
    ∃ z : G, ¬ IsOfFinOrder z ∧ σ (σ z) = z := by
  obtain ⟨H, hc, hi⟩ := Group.IsVirtuallyCyclic.exists_isCyclic_and_finiteIndex G
  let m := H.index.factorial
  let A := Set.range fun g : G => g ^ m
  have hsub : closure A ≤ H := by
    apply (closure_le _).mpr
    rintro _ ⟨u, rfl⟩
    exact pow_mem_of_index_ne_zero_of_dvd hi.1 u (fun _ h k => Nat.dvd_factorial h k)
  obtain ⟨z, hz⟩ := (closure A).isCyclic_iff_exists_zpowers_eq.mp (isCyclic_of_le hsub)
  have hord : ¬ IsOfFinOrder z := by
    intro hf
    obtain ⟨y, hy⟩ := H.isCyclic_iff_exists_zpowers_eq.mp hc
    have hmem : y ^ m ∈ zpowers z :=
      hz.symm ▸ (subset_closure (Set.mem_range_self y) : y ^ m ∈ closure A)
    have hfin := (hf.of_mem_zpowers hmem).of_pow (Nat.factorial_pos _).ne'
    have hfinH : Finite H := hy ▸ hfin.finite_zpowers
    have : Finite G := H.finite_iff_finite_and_finiteIndex.mpr ⟨hfinH, hi⟩
    exact not_finite G
  have ha : σ '' A = A := by
    ext x
    constructor
    · rintro ⟨_, ⟨y, rfl⟩, rfl⟩
      exact ⟨σ y, (map_pow σ y m).symm⟩
    · rintro ⟨y, rfl⟩
      obtain ⟨a, rfl⟩ := σ.surjective y
      exact ⟨_, ⟨a, rfl⟩, map_pow σ a m⟩
  have hs : zpowers z = zpowers (σ z) := by
    change zpowers z = zpowers (σ.toMonoidHom z)
    rw [← MonoidHom.map_zpowers, hz, MonoidHom.map_closure]
    exact congrArg Subgroup.closure ha.symm
  refine ⟨z, hord, ?_⟩
  rcases (zpowers_eq_zpowers_iff hord).mp hs with h | h
  · rw [← h, ← h]
  · rw [← h, map_inv, ← h, inv_inv]

private theorem squareFromKernel (f : G →* Multiplicative ℤ) (hf : Surjective f)
    [Infinite f.ker] [Group.IsVirtuallyCyclic f.ker] :
    ∃ φ : Multiplicative (ℤ × ℤ) →* G, Injective φ := by
  obtain ⟨t, ht⟩ := hf (ofAdd 1)
  obtain ⟨z, hz, hσ⟩ := fixedPower (MulAut.conjNormal (H := f.ker) t)
  have hc : Commute (t ^ 2) z.val := by
    have h : MulAut.conjNormal (t ^ 2) z = z := by rw [map_pow, sq]; exact hσ
    have he := congrArg Subtype.val h
    rw [MulAut.conjNormal_apply, mul_inv_eq_iff_eq_mul] at he
    exact he
  let φ : Multiplicative (ℤ × ℤ) →* G :=
    { toFun := fun a => z.val ^ a.toAdd.1 * (t ^ 2) ^ a.toAdd.2
      map_one' := by change z.val ^ (0 : ℤ) * (t ^ 2) ^ (0 : ℤ) = 1; simp
      map_mul' := by
        intro a b
        simp only [toAdd_mul, Prod.fst_add, Prod.snd_add, zpow_add]
        exact ((hc.zpow_left a.toAdd.2).zpow_right b.toAdd.1).symm.mul_mul_mul_comm _ _ }
  refine ⟨φ, fun a b hab => ?_⟩
  change z.val ^ a.toAdd.1 * (t ^ 2) ^ a.toAdd.2 = z.val ^ b.toAdd.1 * (t ^ 2) ^ b.toAdd.2 at hab
  have hj := congrArg (fun g => (f g).toAdd) hab
  simp only [map_mul, map_zpow, MonoidHom.mem_ker.mp z.property, map_pow, ht, one_zpow,
    one_mul, toAdd_zpow, toAdd_pow, toAdd_ofAdd, zsmul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat,
    Int.cast_id, mul_one] at hj
  have h2 : a.toAdd.2 = b.toAdd.2 := by omega
  rw [h2] at hab
  have h1 : z ^ a.toAdd.1 = z ^ b.toAdd.1 := Subtype.ext (mul_right_cancel hab)
  exact toAdd.injective (Prod.ext (injective_zpow_iff_not_isOfFinOrder.mpr hz h1) h2)

private theorem descend [Infinite G] (hn : ¬ Group.IsVirtuallyCyclic G) {d : ℕ} (hd : d ≤ 12)
    (h : boundedAlong P d) : ∃ φ : Multiplicative (ℤ × ℤ) →* G, Injective φ := by
  induction d generalizing G ι with
  | zero => exact (growUnbounded P h).elim
  | succ d ih =>
    obtain ⟨C, hC⟩ := h
    have hv : ∃ᶠ n in atTop, P.growth n ≤ C * (n + 1) ^ 12 :=
      hC.mono fun n h' => h'.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) hd))
    obtain ⟨H, hi, f, hf, hfg⟩ := extensionOnSubsequence P ⟨C, hv⟩
    have := infiniteKernel hn H hi f hf
    by_cases hcy : Group.IsVirtuallyCyclic f.ker
    · obtain ⟨φ, hφ⟩ := squareFromKernel f hf
      exact ⟨H.subtype.comp φ, H.subtype_injective.comp hφ⟩
    obtain ⟨n, ⟨Q⟩⟩ := Group.fg_iff_nonempty_finite_generators.mp hfg
    obtain ⟨φ, hφ⟩ := ih Q hcy (by omega) (lowerDegree P ⟨C, hC⟩ H f hf Q)
    exact ⟨H.subtype.comp (f.ker.subtype.comp φ),
      H.subtype_injective.comp (f.ker.subtype_injective.comp hφ)⟩

public theorem squareOfSlowGrowth [Infinite G] (hn : ¬ Group.IsVirtuallyCyclic G)
    (h : ∃ᶠ n in atTop, P.growth n < (n + 1) ^ 12) :
    ∃ φ : Multiplicative (ℤ × ℤ) →* G, Injective φ := by
  exact descend P hn (d := 12) le_rfl ⟨1, h.mono fun n hn' => by simpa using hn'.le⟩

end MathlibExt.Probability.CayleyPhaseTransition
