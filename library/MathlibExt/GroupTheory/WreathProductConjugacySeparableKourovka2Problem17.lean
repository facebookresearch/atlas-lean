/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.KourovkaNotebookShared

/-!
# Conjugacy separability of wreath products (Kourovka Notebook Problem 2.17)

This module proves `wreathConjugacySeparableIff_refuted`: for conjugacy separable groups `A` and
`B`, conjugacy separability of the restricted wreath product `A ≀ B` is not equivalent to the
condition that `A` is abelian or `B` is finite.

The witness takes `A = ℤ/2` (finite and abelian) and `B = ∏ₖ ℤ/k!` (abelian and residually finite,
hence conjugacy separable). Let `b ∈ B` have all coordinates `1` and let `x ∈ B` have coordinate
`∑_{i<k} i!` in `ℤ/k!`. Then `x` is not a power of `b`, but for every `n ≥ 1` it lies in
`⟨b⟩ · Bⁿ`. Writing `δ_p` for the lamp at `p`, the elements `(δ₁ δₓ, b)` and `(1, b)` of `A ≀ B`
are conjugate modulo every normal subgroup of finite index (there `x` may be replaced by a power
of `b`), but they are not conjugate: along each coset of `⟨b⟩` a finitely supported conjugator
would have to change value exactly once.
-/

@[expose] public section

namespace MathlibExt.GroupTheory.WreathProductConjugacySeparableKourovka2Problem17Wanted

/-!
Source: E. I. Khukhro and V. D. Mazurov (eds.), Unsolved Problems in Group Theory: The Kourovka
Notebook, 21st issue, arXiv:1401.0300v49 (2026), Archive of Solved Problems, Problem 2.17 (M. I.
Kargapolov) (not read; unverified). UnsolvedMath record UM-00700093 (`KOU-2.17`), dataset ulamai/UnsolvedMath v1.8.0,
CC BY 4.0.

Conjugacy separable: elements whose images are conjugate in every finite quotient `G / N` (`N`
normal of finite index, written as `g x g⁻¹ y⁻¹ ∈ N` for some `g`) are conjugate in `G`. The wreath
product is the restricted (standard) one, the finitely supported part of Mathlib's regular wreath
product `A ≀ᵣ B = (B → A) ⋊ B`, written as a generated subgroup; for finite `B` it is all of `A ≀ᵣ
B`. `IsConjugacySeparable` and `restrictedWreath` are the shared definitions in
`MathlibExt/GroupTheory/KourovkaNotebookShared.lean`.
-/

open MathlibExt.GroupTheory.KourovkaNotebookShared

/-- Kourovka 2.17 (M. I. Kargapolov): for conjugacy separable groups `A` and `B`, the wreath product
`A ≀ B` is conjugacy separable if and only if `A` is abelian or `B` is finite. -/
def wreathConjugacySeparableIff : Prop :=
  ∀ (A B : Type) [Group A] [Group B], IsConjugacySeparable A → IsConjugacySeparable B →
    (IsConjugacySeparable (restrictedWreath A B) ↔ ((∀ x y : A, x * y = y * x) ∨ Finite B))

section Helpers

open RegularWreathProduct Multiplicative

/-- Finite groups are conjugacy separable. -/
private theorem isConjugacySeparable_of_finite (G : Type*) [Group G] [Finite G] :
    IsConjugacySeparable G := by
  intro x y h
  obtain ⟨g, hg⟩ := h ⊥ inferInstance inferInstance
  rw [Subgroup.mem_bot, mul_inv_eq_one] at hg
  exact isConj_iff.mpr ⟨g, hg⟩

/-- Every element of the restricted wreath product has finitely supported function part. -/
private theorem finite_support_of_mem {A B : Type*} [Group A] [Group B] {g : A ≀ᵣ B}
    (hg : g ∈ restrictedWreath A B) : {b : B | g.left b ≠ 1}.Finite := by
  let S : Subgroup (A ≀ᵣ B) :=
    { carrier := {x | {b : B | x.left b ≠ 1}.Finite}
      mul_mem' := fun {x y} hx hy => by
        refine (hx.union (hy.image (x.right * ·))).subset fun z hz => ?_
        by_cases h1 : x.left z = 1
        · refine Or.inr ⟨x.right⁻¹ * z, ?_, mul_inv_cancel_left _ _⟩
          simpa [h1] using hz
        · exact Or.inl h1
      one_mem' := by simp
      inv_mem' := fun {x} hx => by
        refine (hx.preimage (mul_right_injective x.right).injOn).subset fun z hz => ?_
        simpa using hz }
  exact (Subgroup.closure_le S).mpr (fun x hx => hx) hg

/-- The partial sums `∑_{i<k} i!` of factorials. -/
private def facSum : ℕ → ℕ
  | 0 => 0
  | k + 1 => facSum k + k.factorial

private theorem facSum_dvd {m k : ℕ} (h : m ≤ k) :
    ∃ c, facSum k = facSum m + m.factorial * c := by
  induction k, h using Nat.le_induction with
  | base => exact ⟨0, by simp⟩
  | succ k hmk ih =>
    obtain ⟨c, hc⟩ := ih
    obtain ⟨d, hd⟩ := Nat.factorial_dvd_factorial hmk
    exact ⟨c + d, by rw [facSum, hc, hd]; ring⟩

private theorem facSum_lt {k : ℕ} (hk : 3 ≤ k) : facSum k < k.factorial := by
  induction k, hk using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
    rw [facSum, Nat.factorial_succ]
    nlinarith

/-- The lamp group `ℤ/2`. -/
private abbrev Lamp := Multiplicative (ZMod 2)

/-- The base group `∏ₖ ℤ/k!`. -/
private abbrev Base := Multiplicative ((k : ℕ) → ZMod k.factorial)

/-- The unrestricted wreath product containing the witness. -/
private abbrev Wr := Lamp ≀ᵣ Base

/-- The restricted wreath product of the witness, as a type. -/
private abbrev W := ↥(restrictedWreath Lamp Base)

private noncomputable instance : DecidableEq Base := Classical.decEq _

/-- The element of `Base` with all coordinates `1`. -/
private def bElt : Base := ofAdd 1

/-- The element of `Base` with coordinate `∑_{i<k} i!` at `k`. -/
private def xElt : Base := ofAdd fun k => (facSum k : ZMod k.factorial)

/-- The generator of the lamp group. -/
private def lampGen : Lamp := ofAdd 1

/-- The lamp at `p`. -/
private noncomputable def delta (p : Base) : Base → Lamp :=
  fun z => if z = p then lampGen else 1

private theorem toAdd_bElt_zpow (i : ℤ) (k : ℕ) :
    toAdd (bElt ^ i) k = (i : ZMod k.factorial) := by
  simp [bElt]

private theorem bElt_not_isOfFinOrder : ¬ IsOfFinOrder bElt := by
  rw [isOfFinOrder_iff_pow_eq_one]
  rintro ⟨n, hn, h⟩
  have h1 : (n + 1).factorial ∣ n := by
    have := congrArg (fun z : Base => toAdd z (n + 1)) h
    rw [← ZMod.natCast_eq_zero_iff]
    simpa [bElt] using this
  have := Nat.le_of_dvd hn h1
  have := Nat.self_le_factorial (n + 1)
  omega

private theorem bElt_zpow_injective : Function.Injective fun i : ℤ => bElt ^ i :=
  injective_zpow_iff_not_isOfFinOrder.mpr bElt_not_isOfFinOrder

private theorem bElt_zpow_ne_xElt (i : ℤ) : bElt ^ i ≠ xElt := by
  intro h
  obtain ⟨M, hM⟩ : ∃ M, M = i.natAbs + 3 := ⟨_, rfl⟩
  have h1 : (((M + 1).factorial : ℕ) : ℤ) ∣ (facSum (M + 1) : ℤ) - i := by
    have := congrArg (fun z : Base => toAdd z (M + 1)) h
    simp only [toAdd_bElt_zpow, xElt, toAdd_ofAdd] at this
    rw [← ZMod.intCast_eq_intCast_iff_dvd_sub]
    exact_mod_cast this
  have hS : ((facSum M : ℕ) : ℤ) < (M.factorial : ℤ) := by
    exact_mod_cast facSum_lt (show 3 ≤ M by omega)
  have hMf : (M : ℤ) ≤ (M.factorial : ℤ) := by exact_mod_cast Nat.self_le_factorial M
  have hsucc : ((facSum (M + 1) : ℕ) : ℤ) = facSum M + M.factorial := by
    exact_mod_cast rfl
  have h4 : 4 * (M.factorial : ℤ) ≤ ((M + 1).factorial : ℤ) := by
    rw [Nat.factorial_succ]
    exact_mod_cast Nat.mul_le_mul_right _ (by omega)
  have hi : (M : ℤ) = |i| + 3 := by rw [hM]; push_cast; ring
  have hi1 := le_abs_self i
  have hi2 := neg_abs_le i
  have hS0 : (0 : ℤ) ≤ facSum M := by positivity
  have := Int.eq_zero_of_dvd_of_nonneg_of_lt (by linarith) (by linarith) h1
  linarith

private theorem exists_decomp {n : ℕ} (hn : 0 < n) :
    ∃ y : Base, xElt = bElt ^ facSum n * y ^ n := by
  have key : ∀ k : ℕ, ∃ c : ZMod k.factorial,
      (facSum k : ZMod k.factorial) = (facSum n : ZMod k.factorial) + n * c := by
    intro k
    rcases le_or_gt n k with h | h
    · obtain ⟨c, hc⟩ := facSum_dvd h
      refine ⟨((n - 1).factorial * c : ℕ), ?_⟩
      rw [hc, ← Nat.mul_factorial_pred hn.ne']
      push_cast
      ring
    · obtain ⟨c, hc⟩ := facSum_dvd h.le
      refine ⟨0, ?_⟩
      rw [hc]
      push_cast
      simp
  choose c hc using key
  refine ⟨ofAdd c, ?_⟩
  apply toAdd.injective
  funext k
  simp [xElt, bElt, hc k]

private theorem delta_mul_self (p z : Base) : delta p z * delta p z = 1 := by
  unfold delta
  split_ifs <;> rfl

private theorem delta_shift (p q z : Base) : delta p (q⁻¹ * z) = delta (q * p) z := by
  simp only [delta, inv_mul_eq_iff_eq_mul]

private theorem mem_of_finite {g : Wr} (h : {z | g.left z ≠ 1}.Finite) :
    g ∈ restrictedWreath Lamp Base :=
  Subgroup.subset_closure h

private theorem inl_mem (q : Base) : (inl q : Wr) ∈ restrictedWreath Lamp Base :=
  mem_of_finite (by simp)

private theorem delta_support (p : Base) : {z | delta p z ≠ 1}.Finite :=
  (Set.finite_singleton p).subset fun z hz => by
    by_contra h
    have h' : z ≠ p := h
    exact hz (by simp [delta, h'])

/-- The lamp configuration `δ₁ δₓ`. -/
private noncomputable def fElt : Base → Lamp := fun z => delta 1 z * delta xElt z

private theorem fElt_support : {z | fElt z ≠ 1}.Finite :=
  ((delta_support 1).union (delta_support xElt)).subset fun z hz => by
    by_contra h
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] at h
    exact hz (by rw [fElt, h.1, h.2, one_mul])

/-- The conjugator along `1, b, …, b^{j-1}`. -/
private noncomputable def cFun : ℕ → Base → Lamp
  | 0 => 1
  | j + 1 => cFun j * delta (bElt ^ j)

private theorem cFun_support (j : ℕ) : {z | cFun j z ≠ 1}.Finite := by
  induction j with
  | zero => simp [cFun]
  | succ j ih =>
    refine (ih.union (delta_support (bElt ^ j))).subset fun z hz => ?_
    by_contra h
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] at h
    exact hz (by simp [cFun, h.1, h.2])

private theorem lamp_identity : ∀ P Q D E F : Lamp,
    P * Q⁻¹ = D * E → P * E * (Q * F)⁻¹ = D * F := by
  decide

private theorem cFun_spec (j : ℕ) (z : Base) :
    cFun j z * (cFun j (bElt⁻¹ * z))⁻¹ = delta 1 z * delta (bElt ^ j) z := by
  induction j with
  | zero => simp [cFun, delta_mul_self]
  | succ j ih =>
    simp only [cFun, Pi.mul_apply]
    rw [delta_shift, ← pow_succ']
    exact lamp_identity _ _ _ _ _ ih

private def betaW : W := ⟨inl bElt, inl_mem _⟩

private def xiW : W := ⟨inl xElt, inl_mem _⟩

private noncomputable def eW : W := ⟨⟨delta 1, 1⟩, mem_of_finite (delta_support 1)⟩

private noncomputable def wW : W := ⟨⟨fElt, bElt⟩, mem_of_finite fElt_support⟩

private theorem wW_eq : wW = eW * (xiW * eW * xiW⁻¹) * betaW := by
  apply Subtype.ext
  ext z
  · simp [wW, eW, xiW, betaW, fElt, delta_shift]
  · simp [wW, eW, xiW, betaW]

private theorem conj_mod (N : Subgroup W) (hN : N.Normal) (hfi : N.FiniteIndex) :
    ∃ g : W, g * wW * g⁻¹ * betaW⁻¹ ∈ N := by
  have hn : 0 < N.index := Nat.pos_of_ne_zero hfi.index_ne_zero
  obtain ⟨y, hy⟩ := exists_decomp hn
  set j := facSum N.index
  let υ : W := ⟨inl y, inl_mem y⟩
  let Cj : W := ⟨⟨cFun j, 1⟩, mem_of_finite (cFun_support j)⟩
  have hυ : υ ^ N.index ∈ N := Subgroup.pow_index_mem N υ
  have hΞ : xiW = betaW ^ j * υ ^ N.index := by
    apply Subtype.ext
    simp only [Subgroup.coe_mul, Subgroup.coe_pow]
    change inl xElt = inl bElt ^ j * inl y ^ N.index
    rw [hy, map_mul, map_pow, map_pow]
  have hJ : betaW ^ j = (⟨inl (bElt ^ j), inl_mem _⟩ : W) := by
    apply Subtype.ext
    simp only [Subgroup.coe_pow]
    exact (map_pow _ _ _).symm
  have hC : Cj * betaW * Cj⁻¹ = eW * (betaW ^ j * eW * (betaW ^ j)⁻¹) * betaW := by
    rw [hJ]
    apply Subtype.ext
    ext z
    · simpa [Cj, eW, betaW, delta_shift, -map_pow] using congrArg toAdd (cFun_spec j z)
    · simp [Cj, eW, betaW]
  refine ⟨Cj⁻¹, ?_⟩
  rw [← QuotientGroup.eq_one_iff]
  have h1 : (υ : W ⧸ N) ^ N.index = 1 := by
    rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff]
    exact hυ
  have h2 : (wW : W ⧸ N) = ((Cj * betaW * Cj⁻¹ : W) : W ⧸ N) := by
    rw [wW_eq, hC, hΞ]
    simp only [QuotientGroup.mk_mul, QuotientGroup.mk_inv, QuotientGroup.mk_pow, h1, mul_one]
  simp only [QuotientGroup.mk_mul, QuotientGroup.mk_inv, inv_inv] at h2 ⊢
  rw [h2]
  group

private theorem not_isConj : ¬ IsConj wW betaW := by
  intro hc
  obtain ⟨g, hg⟩ := isConj_iff.mp hc
  have hfin := finite_support_of_mem g.2
  have hg' : (g : Wr) * ⟨fElt, bElt⟩ = inl bElt * (g : Wr) := by
    have := congrArg Subtype.val hg
    simp only [Subgroup.coe_mul, Subgroup.coe_inv] at this
    exact mul_inv_eq_iff_eq_mul.mp this
  have key : ∀ z, (g : Wr).left z * fElt ((g : Wr).right⁻¹ * z) =
      (g : Wr).left (bElt⁻¹ * z) := fun z => by
    have := congr_fun (congrArg RegularWreathProduct.left hg') z
    simpa using this
  obtain ⟨a, ha⟩ : ∃ a : ℤ → Lamp, ∀ i, a i = (g : Wr).left ((g : Wr).right * bElt ^ i) :=
    ⟨_, fun _ => rfl⟩
  have hrel : ∀ i : ℤ, a i * fElt (bElt ^ i) = a (i - 1) := fun i => by
    have := key ((g : Wr).right * bElt ^ i)
    have e : bElt⁻¹ * ((g : Wr).right * bElt ^ i) = (g : Wr).right * bElt ^ (i - 1) := by
      rw [zpow_sub_one, mul_left_comm bElt⁻¹ (g : Wr).right, mul_comm bElt⁻¹ (bElt ^ i)]
    rw [inv_mul_cancel_left, e] at this
    rw [ha, ha]
    exact this
  have hf0 : fElt 1 = lampGen := by
    have : (1 : Base) ≠ xElt := by simpa using bElt_zpow_ne_xElt 0
    simp [fElt, delta, this]
  have hf : ∀ i : ℤ, i ≠ 0 → fElt (bElt ^ i) = 1 := fun i hi => by
    have h1 : bElt ^ i ≠ 1 := fun h =>
      hi (bElt_zpow_injective (show bElt ^ i = bElt ^ (0 : ℤ) by rw [zpow_zero]; exact h))
    simp [fElt, delta, h1, bElt_zpow_ne_xElt i]
  have hpos : ∀ n : ℕ, a n = a 0 := fun n => by
    induction n with
    | zero => rfl
    | succ n ih =>
      have := hrel ((n : ℤ) + 1)
      rw [hf _ (by omega), mul_one, add_sub_cancel_right] at this
      push_cast
      rw [this, ih]
  have hneg : ∀ n : ℕ, a (-(n : ℤ) - 1) = a (-1) := fun n => by
    induction n with
    | zero => simp
    | succ n ih =>
      have := hrel (-(n : ℤ) - 1)
      rw [hf _ (by omega), mul_one] at this
      have e : -((n + 1 : ℕ) : ℤ) - 1 = -(n : ℤ) - 1 - 1 := by push_cast; ring
      rw [e, ← this, ih]
  have h0 : a 0 * lampGen = a (-1) := by
    have := hrel 0
    rwa [zpow_zero, hf0, zero_sub] at this
  have inj1 : Function.Injective fun n : ℕ => (g : Wr).right * bElt ^ (n : ℤ) :=
    (mul_right_injective _).comp (bElt_zpow_injective.comp Nat.cast_injective)
  have inj2 : Function.Injective fun n : ℕ => (g : Wr).right * bElt ^ (-(n : ℤ) - 1) := by
    refine (mul_right_injective _).comp (bElt_zpow_injective.comp ?_)
    intro m n hmn
    simp only at hmn
    omega
  obtain ⟨n₁, hn₁⟩ := (hfin.preimage inj1.injOn).exists_notMem
  obtain ⟨n₂, hn₂⟩ := (hfin.preimage inj2.injOn).exists_notMem
  simp only [Set.mem_preimage, Set.mem_ofPred_eq, not_not] at hn₁ hn₂
  have e1 : a 0 = 1 := by rw [← hpos n₁, ha]; exact hn₁
  have e2 : a (-1) = 1 := by rw [← hneg n₂, ha]; exact hn₂
  rw [e1, e2, one_mul] at h0
  exact absurd h0 (by decide)

/-- `∏ₖ ℤ/k!` is conjugacy separable (it is abelian and residually finite). -/
private theorem base_isConjugacySeparable : IsConjugacySeparable Base := by
  intro u v h
  rw [isConj_iff_eq]
  by_contra hne
  obtain ⟨k, hk⟩ := Function.ne_iff.mp (toAdd.injective.ne hne)
  have : NeZero k.factorial := ⟨Nat.factorial_ne_zero k⟩
  let φ : Base →* Multiplicative (ZMod k.factorial) :=
    AddMonoidHom.toMultiplicative (Pi.evalAddMonoidHom (fun k => ZMod k.factorial) k)
  obtain ⟨g, hg⟩ := h φ.ker inferInstance inferInstance
  rw [MonoidHom.mem_ker, mul_comm g u, mul_inv_cancel_right, map_mul, map_inv,
    mul_inv_eq_one] at hg
  apply hk
  simpa [φ] using congrArg toAdd hg

private theorem not_isConjugacySeparable_W : ¬ IsConjugacySeparable W :=
  fun h => not_isConj (h wW betaW fun N hN hfi => conj_mod N hN hfi)

end Helpers

/--
Resolved false: the Kourovka Archive answers 2.17 "No", citing Remeslennikov; the Archive does not
say which direction of the equivalence fails, and the refuted statement is the equivalence as posed.
Source: E. I. Khukhro and V. D. Mazurov (eds.), Unsolved Problems in Group Theory: The Kourovka
Notebook, 21st issue, arXiv:1401.0300v49 (2026), Archive of Solved Problems, Problem 2.17 (M. I.
Kargapolov); resolution: V. N. Remeslennikov, Groups that are residually finite with respect to
conjugacy, Siberian Math. J. 12 (1971), 783-792, Kourovka Archive, Problem 2.17: No,
arXiv:1401.0300v49 (not read; unverified).
-/
public theorem wreathConjugacySeparableIff_refuted : ¬ wreathConjugacySeparableIff := by
  intro h
  exact not_isConjugacySeparable_W ((h Lamp Base (isConjugacySeparable_of_finite Lamp)
    base_isConjugacySeparable).mpr (Or.inl fun x y => mul_comm x y))

end MathlibExt.GroupTheory.WreathProductConjugacySeparableKourovka2Problem17Wanted
