/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.PSLExtensionNewElementOrder.Internal.Front

/-!
# Silent weights

Over a field of size `p ^ k` with `p` prime and `k > 0`, if the norm test at the characteristic
fails, expansion on a finite torus isolates a monomial in the leading minors with exponents below
the field size. Its translated sums vanish for every projective period tested by `Silent`. Thus
excluding all such weights proves the norm test (`norm_of_weights`).
-/

@[expose] public section

open scoped MatrixGroups

namespace MathlibExt.GroupTheory.PSLExtensionNewElementOrder.Flags

variable {n p : ℕ} {F : Type} [Field F] [Fintype F] {T : Type} [Fintype T]

private lemma unit_sum (a : Fˣ) (ha : a ≠ 1) :
    (∑ e : Fin (Fintype.card F - 1), (a.val⁻¹) ^ (e.val + 1)) = 0 := by
  have hn : a.val⁻¹ ≠ 1 := fun h => ha (Units.ext (inv_eq_one.mp h))
  have h := geom_sum_mul a.val⁻¹ (Fintype.card F - 1)
  rw [FiniteField.pow_card_sub_one_eq_one _ (inv_ne_zero a.ne_zero), sub_self] at h
  have hz := (mul_eq_zero.mp h).resolve_right (sub_ne_zero.mpr hn)
  simp only [pow_succ, ← Finset.sum_mul, Fin.sum_univ_eq_sum_range
    (fun i => a.val⁻¹ ^ i), hz, zero_mul]

private lemma unit_one : (∑ _ : Fin (Fintype.card F - 1), (1 : F)) ≠ 0 := by
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one,
    Nat.cast_sub (by exact Fintype.card_pos), FiniteField.cast_card_eq_zero, Nat.cast_one]
  simp

private lemma nonzero_moment [DecidableEq T] [DecidableEq F] (ψ : (T → F) → F) (ho : ψ 1 ≠ 0) :
    ∃ e : T → Fin (Fintype.card F - 1),
      (∑ a : T → Fˣ, (∏ i, (a i).val⁻¹ ^ ((e i).val + 1)) * ψ (fun i => (a i).val)) ≠ 0 := by
  classical
  by_contra! h
  let s (a : T → Fˣ) (e : T → Fin (Fintype.card F - 1)) := ∏ i, (a i).val⁻¹ ^ ((e i).val+1)
  have he (a : T → Fˣ) : (∑ e, s a e) = ∏ i, ∑ j : Fin (Fintype.card F - 1),
      (a i).val⁻¹ ^ (j.val+1) :=
    (Fintype.prod_sum (fun i (j : Fin (Fintype.card F - 1)) => (a i).val⁻¹ ^ (j.val+1))).symm
  have hz : (∑ e, ∑ a : T → Fˣ, s a e * ψ (fun i => (a i).val)) = 0 :=
    Finset.sum_eq_zero (fun e _ => h e)
  rw [Finset.sum_comm, Finset.sum_eq_single_of_mem 1 (Finset.mem_univ _)] at hz
  · rw [← Finset.sum_mul, he] at hz
    apply mul_ne_zero _ ho hz
    apply Finset.prod_ne_zero_iff.mpr
    intro i _
    simpa using unit_one (F := F)
  intro a _ ha
  obtain ⟨i,hi⟩ := Function.ne_iff.mp ha
  rw [← Finset.sum_mul, he, Finset.prod_eq_zero (Finset.mem_univ i) (unit_sum _ hi), zero_mul]

private lemma project_moment [DecidableEq T] [DecidableEq F] (ψ : (T → F) → F)
    (hz : ∀ z, (∃ i, z i = 0) → ψ z = 0) (e : T → Fin (Fintype.card F - 1)) (z : T → F) :
    (∑ a : T → Fˣ, (∏ i, (a i).val⁻¹ ^ ((e i).val + 1)) * ψ (fun i => z i * (a i).val)) =
    (∏ i, z i ^ ((e i).val + 1)) *
      ∑ a : T → Fˣ, (∏ i, (a i).val⁻¹ ^ ((e i).val + 1)) * ψ (fun i => (a i).val) := by
  classical
  by_cases hv : ∃ i, z i = 0
  · obtain ⟨i,hi⟩ := hv
    rw [Finset.prod_eq_zero (Finset.mem_univ i) (by rw [hi,
      zero_pow (Nat.succ_ne_zero _)]), zero_mul]
    apply Finset.sum_eq_zero
    intro a _
    rw [hz _ ⟨i,by rw [hi,zero_mul]⟩,mul_zero]
  push Not at hv
  let v (i : T) := Units.mk0 (z i) (hv i)
  rw [Finset.mul_sum]
  apply Fintype.sum_equiv (Equiv.mulLeft v)
  intro a
  change _ = _ * ((∏ i, (z i * (a i).val)⁻¹ ^ ((e i).val+1)) * ψ (fun i => z i * (a i).val))
  rw [← mul_assoc, ← Finset.prod_mul_distrib]
  congr 1
  apply Finset.prod_congr rfl
  intro i _
  rw [← mul_pow, mul_inv, ← mul_assoc, mul_inv_cancel₀ (hv i), one_mul]

/-- A monomial in the leading principal minors. -/
noncomputable def weight (e : Fin n → ℕ) (A : Matrix (Fin n) (Fin n) F) : F :=
  ∏ i, front i A ^ e i

/-- The finite norm equations for the matrix coefficient of a given weight. -/
def Silent (p : ℕ) (F : Type) [Field F] (e : Fin n → ℕ) : Prop :=
  ∀ x : SL(n, F), Missing p (QuotientGroup.mk' (Subgroup.center SL(n, F)) x) → ∀ u v : SL(n, F),
    (∑ j ∈ Finset.range (orderOf (QuotientGroup.mk' (Subgroup.center SL(n, F)) x)),
      weight e (u * x^j * v).val) = 0

omit [Fintype F] in
private lemma extract_weight [Finite F] [Fact p.Prime] [CharP F p] {f :
    SL(n, F) → ZMod p} (hr : Rule f)
    (hb : Bi f) (hd : Detects p f) {a : SL(n, F)} {τ : Equiv.Perm (Fin n)}
    (ha : Mono a τ) (ht : StrictAnti τ) (hne : f a ≠ 0) :
    ∃ e : Fin n → ℕ, (∀ i, e i < Nat.card F) ∧ Silent p F e := by
  classical
  let _ := Fintype.ofFinite F
  obtain ⟨φ,hφ,hzero⟩ := factor_minor hr hb ha ht
  let S := {i // Rigid f i}
  let ι := ZMod.castHom (dvd_refl p) F
  let ψ (z : S → F) := ι (φ z)
  have hψ (g : SL(n, F)) : ψ (fun i => front i.val g.val) = ι (f (a*g)) := by rw [hφ]
  have h1 : ψ 1 ≠ 0 := by
    have h := hψ 1
    simp only [Matrix.SpecialLinearGroup.coe_one, front_one, mul_one] at h
    change ψ 1 = _ at h
    rw [h, ← map_zero ι, ι.injective.ne_iff]; exact hne
  have hz (z : S → F) (h : ∃ i, z i = 0) : ψ z = 0 := by unfold ψ; rw [hzero _ h, map_zero]
  obtain ⟨e,he⟩ := nonzero_moment ψ h1
  let d (i : Fin n) := if h : Rigid f i then (e ⟨i,h⟩).val + 1 else 0
  refine ⟨d,?_,?_⟩
  · intro i
    rw [Nat.card_eq_fintype_card]
    unfold d
    split_ifs with h
    · have := (e ⟨i,h⟩).isLt; omega
    exact Fintype.card_pos
  have hw (g : SL(n, F)) : weight d g.val = ∏ i : S, front i.val g.val ^ ((e i).val + 1) := by
    symm
    apply Fintype.prod_of_injective (fun i : S => i.val) Subtype.val_injective
    · intro i hi
      have h : ¬ Rigid f i := fun h => hi ⟨⟨i,h⟩,rfl⟩
      simp [d,h]
    intro i; simp [d,i.property]
  intro x hx u v
  let I := Finset.range (orderOf (QuotientGroup.mk' (Subgroup.center SL(n, F)) x))
  apply (mul_eq_zero.mp (show (∑ j ∈ I, weight d (u*x^j*v).val) *
    (∑ c : S → Fˣ, (∏ i, (c i).val⁻¹ ^ ((e i).val+1)) * ψ (fun i =>
      (c i).val)) = 0 from ?_)).resolve_right he
  rw [Finset.sum_mul]
  simp only [hw, ← project_moment ψ hz e (fun i : S => front i.val _)]
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro c _
  obtain ⟨b,hb⟩ := scale_front f c
  rw [← Finset.mul_sum]
  apply mul_eq_zero_of_right
  have ht' := congrArg ι (hd x hx (a*u) (v*b))
  rw [map_sum, map_zero] at ht'
  refine Eq.trans (Finset.sum_congr rfl ?_) ht'
  intro j _
  have hs : (fun i : S => front i.val (u*x^j*v).val * (c i).val) =
      fun i : S => front i.val (u*x^j*v*b).val := funext fun i => (hb _ i).symm
  rw [hs,hψ]; simp only [mul_assoc]

omit [Fintype F] in
/-- Over a finite field of size `q = p ^ k` with `p` prime and `k > 0`, excluding silent weights
with every exponent below `q` suffices for the defining-characteristic norm test. -/
theorem norm_of_weights [Finite F] [Fact p.Prime] [CharP F p] {k : ℕ} (hk : 0 < k)
    (hq : Nat.card F = p ^ k) (h : ∀ e : Fin n → ℕ, (∀ i, e i < Nat.card F) → ¬ Silent p F e) :
    NormTest (PSL(n, F)) p := by
  apply norm_of_monomial hq
  intro f hb hd g σ hg
  by_contra hne
  obtain ⟨d,hb',hd',hne',hr⟩ := rule_exists hq hk hb hd (fun he => hne (congrFun he g))
  obtain ⟨b,hn⟩ := Function.ne_iff.mp hne'
  obtain ⟨l,r,δ,hm⟩ := monomial b
  have hv : d (l.val*b*r.val) ≠ 0 := by rw [hb']; exact hn
  obtain ⟨a,τ,ha,ht,he,_⟩ := descend_rule hr hm hv
  obtain ⟨e,he',hs⟩ := extract_weight hr hb' hd' ha ht (he.symm ▸ hv)
  exact h e he' hs

end MathlibExt.GroupTheory.PSLExtensionNewElementOrder.Flags
