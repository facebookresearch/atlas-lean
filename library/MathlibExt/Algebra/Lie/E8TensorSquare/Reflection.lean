/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Lie.E8TensorSquare.Trace

/-!
# Invariance of weight multiplicities under simple reflections

In a finite-dimensional unitary module the dimensions of the weight spaces of a submodule are
invariant under the simple reflections.
-/

@[expose] public section

open Module Set
open scoped InnerProductSpace
open MathlibExt.GroupTheory.ExceptionalLieTensorSquareWanted.RepresentationTheory

attribute [local instance 100] LieRing.ofAssociativeRing

namespace MathlibExt.Algebra.Lie.E8TensorSquare

section Sl2
variable {M : Type*} [NormedAddCommGroup M] [InnerProductSpace ℂ M]

-- The action of `H` and `E` on the vectors `F ^ n v` for an eigenvector `v` of `H`.
private theorem sl2_pow_comm {E F H : Module.End ℂ M} (hEF : E * F = F * E + H)
    (hHF : H * F = F * H - (2 : ℂ) • F) {v : M} {m : ℤ} (hv : H v = (m : ℂ) • v) (n : ℕ) :
    H ((F ^ n) v) = ((m - 2 * n : ℤ) : ℂ) • (F ^ n) v ∧
    E ((F ^ (n + 1)) v) = (F ^ (n + 1)) (E v) + (((n + 1) * (m - n) : ℤ) : ℂ) • (F ^ n) v := by
  have hEF' : ∀ w, E (F w) = F (E w) + H w := fun w => LinearMap.congr_fun hEF w
  have hHF' : ∀ w, H (F w) = F (H w) - (2 : ℂ) • F w := fun w => LinearMap.congr_fun hHF w
  have h1 : ∀ n : ℕ, H ((F ^ n) v) = ((m - 2 * n : ℤ) : ℂ) • (F ^ n) v := by
    intro n
    induction n with
    | zero => simp [hv]
    | succ n ih =>
      rw [pow_succ', mul_apply_eq_comp, hHF', ih, map_smul, ← sub_smul]
      congr 1
      push_cast
      ring
  refine ⟨h1 n, ?_⟩
  induction n with
  | zero => simp [hEF', hv]
  | succ n ih =>
    rw [pow_succ' F (n + 1), mul_apply_eq_comp, hEF', ih, map_add, map_smul, h1,
      mul_apply_eq_comp, add_assoc]
    congr 1
    have : F ((F ^ n) v) = (F ^ (n + 1)) v := by rw [pow_succ', mul_apply_eq_comp]
    rw [this, ← add_smul]
    congr 1
    push_cast
    ring

-- In a unitary representation of `sl₂` the lowering operator is injective as long as it does not
-- cross the reflected weight.
private theorem sl2_injective {E F H : Module.End ℂ M} (hadj : ∀ x y, ⟪E x, y⟫_ℂ = ⟪x, F y⟫_ℂ)
    (hEF : E * F = F * E + H) (hHE : H * E = E * H + (2 : ℂ) • E)
    (hHF : H * F = F * H - (2 : ℂ) • F) {m : ℤ} (n : ℕ) (hn : (n : ℤ) ≤ m) :
    ∀ v : M, H v = (m : ℂ) • v → (F ^ n) v = 0 → v = 0 := by
  induction n with
  | zero => intro v _ h; simpa using h
  | succ n ih =>
    intro v hv h
    have h1 := (sl2_pow_comm hEF hHF hv n).2
    rw [h, map_zero] at h1
    set c : ℤ := (n + 1) * (m - n) with hc
    have hcpos : 0 < c := by
      rw [hc]; push_cast at hn; exact mul_pos (by omega) (by omega)
    have h2 : (F ^ n) (F (E v) + (c : ℂ) • v) = 0 := by
      rw [map_add, map_smul, h1, pow_succ, mul_apply_eq_comp]
    have hHE' : ∀ w, H (E w) = E (H w) + (2 : ℂ) • E w := fun w => LinearMap.congr_fun hHE w
    have hHF' : ∀ w, H (F w) = F (H w) - (2 : ℂ) • F w := fun w => LinearMap.congr_fun hHF w
    have h3 := ih (by push_cast at hn; omega) (F (E v) + (c : ℂ) • v) (by
      rw [map_add, map_smul, hHF', hHE', hv, map_add, map_smul, map_smul, map_smul]
      module) h2
    have h4 : ⟪v, F (E v) + (c : ℂ) • v⟫_ℂ = 0 := by rw [h3, inner_zero_right]
    rw [inner_add_right, ← hadj, inner_smul_right, inner_self_eq_norm_sq_to_K,
      inner_self_eq_norm_sq_to_K] at h4
    have h5 : ‖E v‖ ^ 2 + (c : ℝ) * ‖v‖ ^ 2 = 0 := by
      have h4' : (((‖E v‖ ^ 2 + (c : ℝ) * ‖v‖ ^ 2 : ℝ)) : ℂ) = 0 := by
        push_cast
        simpa using h4
      exact_mod_cast h4'
    have h6 : (0 : ℝ) < c := by exact_mod_cast hcpos
    have h7 : ‖v‖ ^ 2 = 0 := by
      nlinarith [sq_nonneg ‖E v‖, sq_nonneg ‖v‖, mul_nonneg h6.le (sq_nonneg ‖v‖)]
    simpa using h7

end Sl2

section Refl
variable {M : Type*} [NormedAddCommGroup M] [InnerProductSpace ℂ M] [LieRingModule L M]
  [LieModule ℂ L M]

private theorem toEnd_rel (i : Fin 8) :
    (LieModule.toEnd ℂ L M (gE i)) * (LieModule.toEnd ℂ L M (gF i)) =
      (LieModule.toEnd ℂ L M (gF i)) * (LieModule.toEnd ℂ L M (gE i)) +
        LieModule.toEnd ℂ L M (gH i) ∧
    (LieModule.toEnd ℂ L M (gH i)) * (LieModule.toEnd ℂ L M (gE i)) =
      (LieModule.toEnd ℂ L M (gE i)) * (LieModule.toEnd ℂ L M (gH i)) +
        (2 : ℂ) • LieModule.toEnd ℂ L M (gE i) ∧
    (LieModule.toEnd ℂ L M (gH i)) * (LieModule.toEnd ℂ L M (gF i)) =
      (LieModule.toEnd ℂ L M (gF i)) * (LieModule.toEnd ℂ L M (gH i)) -
        (2 : ℂ) • LieModule.toEnd ℂ L M (gF i) := by
  have hC : (C i i : ℂ) = 2 := by
    rw [← ip_al_al, (isRoot_al i).ip_self]; norm_num
  refine ⟨?_, ?_, ?_⟩
  · rw [← sub_eq_iff_eq_add', ← LieRing.of_associative_ring_bracket, ← LieHom.map_lie, lie_gE_gF,
      ite_eq_left rfl]
  · rw [← sub_eq_iff_eq_add', ← LieRing.of_associative_ring_bracket, ← LieHom.map_lie, lie_gH_gE,
      hC, map_smul]
  · rw [sub_eq_add_neg, ← sub_eq_iff_eq_add', ← LieRing.of_associative_ring_bracket,
      ← LieHom.map_lie, lie_gH_gF, hC, map_neg, map_smul]

private theorem gF_W (N : Submodule U M) (i : Fin 8) (n : ℕ) {x : Q} {m : M} (hm : m ∈ W N x) :
    ((LieModule.toEnd ℂ L M (gF i)) ^ n) m ∈ W N (x - (n : ℤ) • al i) := by
  induction n with
  | zero => simpa using hm
  | succ n ih =>
    rw [pow_succ', mul_apply_eq_comp, LieModule.toEnd_apply_apply, ← T_f_smul]
    refine ⟨N.smul_mem _ ih.1, ?_⟩
    have := T.f_mem ih.2 i
    rwa [show x - (n : ℤ) • al i - Pi.single i 1 = x - ((n + 1 : ℕ) : ℤ) • al i by
      push_cast; simp only [al]; module] at this

private theorem gE_W (N : Submodule U M) (i : Fin 8) (n : ℕ) {x : Q} {m : M} (hm : m ∈ W N x) :
    ((LieModule.toEnd ℂ L M (gE i)) ^ n) m ∈ W N (x + (n : ℤ) • al i) := by
  induction n with
  | zero => simpa using hm
  | succ n ih =>
    rw [pow_succ', mul_apply_eq_comp, LieModule.toEnd_apply_apply, ← T_e_smul]
    refine ⟨N.smul_mem _ ih.1, ?_⟩
    have := T.e_mem ih.2 i
    rwa [show x + (n : ℤ) • al i + Pi.single i 1 = x + ((n + 1 : ℕ) : ℤ) • al i by
      push_cast; simp only [al]; module] at this

private theorem H_W {N : Submodule U M} (i : Fin 8) {x : Q} {m : M} (hm : m ∈ W N x) :
    LieModule.toEnd ℂ L M (gH i) m = (ip (al i) x : ℂ) • m := by
  have := hm.2 i
  rwa [T_h_smul, C_mulVec] at this

variable [FiniteDimensional ℂ M]

private theorem dW_le_srefl (h : IsUnitary M) (N : Submodule U M) (i : Fin 8) (x : Q) :
    dW N x ≤ dW N (srefl (al i) x) := by
  obtain ⟨r1, r2, r3⟩ := toEnd_rel (M := M) i
  rcases le_total 0 (ip (al i) x) with h0 | h0
  · obtain ⟨n, hn⟩ : ∃ n : ℕ, ip (al i) x = n := ⟨(ip (al i) x).toNat, by omega⟩
    have hx : srefl (al i) x = x - (n : ℤ) • al i := by rw [srefl, hn]
    rw [hx]
    refine LinearMap.finrank_le_finrank_of_injective
      (f := ((LieModule.toEnd ℂ L M (gF i)) ^ n).restrict (fun m hm => gF_W N i n hm)) ?_
    rw [injective_iff_map_eq_zero]
    rintro ⟨v, hv⟩ hv0
    have h1 : ((LieModule.toEnd ℂ L M (gF i)) ^ n) v = 0 := congrArg Subtype.val hv0
    exact Subtype.ext (sl2_injective (fun x y => h i x y) r1 r2 r3 (m := ip (al i) x) n hn.ge v
      (H_W i hv) h1)
  · obtain ⟨n, hn⟩ : ∃ n : ℕ, - ip (al i) x = n := ⟨(-ip (al i) x).toNat, by omega⟩
    have hx : srefl (al i) x = x + (n : ℤ) • al i := by rw [srefl, ← hn]; module
    rw [hx]
    refine LinearMap.finrank_le_finrank_of_injective
      (f := ((LieModule.toEnd ℂ L M (gE i)) ^ n).restrict (fun m hm => gE_W N i n hm)) ?_
    rw [injective_iff_map_eq_zero]
    rintro ⟨v, hv⟩ hv0
    have h1 : ((LieModule.toEnd ℂ L M (gE i)) ^ n) v = 0 := congrArg Subtype.val hv0
    refine Subtype.ext (sl2_injective (E := LieModule.toEnd ℂ L M (gF i))
      (F := LieModule.toEnd ℂ L M (gE i)) (H := -LieModule.toEnd ℂ L M (gH i))
      (fun x y => h.symm i x y) ?_ ?_ ?_ (m := - ip (al i) x) n hn.ge v ?_ h1)
    · rw [r1]; abel
    · rw [neg_mul, r3, mul_neg]; abel
    · rw [neg_mul, r2, mul_neg]; abel
    · rw [LinearMap.neg_apply, H_W i hv]; push_cast; rw [neg_smul]

/-- In a finite-dimensional unitary module simple reflections preserve weight multiplicities. -/
theorem dW_srefl (h : IsUnitary M) (N : Submodule U M) (i : Fin 8) (x : Q) :
    dW N (srefl (al i) x) = dW N x := by
  refine le_antisymm ?_ (dW_le_srefl h N i x)
  have := dW_le_srefl h N i (srefl (al i) x)
  rwa [srefl_srefl (isRoot_al i)] at this

end Refl

end MathlibExt.Algebra.Lie.E8TensorSquare
