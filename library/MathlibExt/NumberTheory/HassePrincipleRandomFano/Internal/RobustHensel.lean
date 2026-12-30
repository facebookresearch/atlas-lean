/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.NumberTheory.HassePrincipleRandomFano.Internal.RobustFp

/-!
# Hensel lifting of zeros of a form modulo prime powers
-/

@[expose] public section

namespace MathlibExt.NumberTheory.HassePrincipleRandomFanoWanted

namespace HassePrincipleRandomFano

namespace Medium

open MvPolynomial Jets Finset Residues

variable {d n : ℕ} (p : ℕ) [hp : Fact p.Prime]

private lemma hom_unique (φ ψ : ℤ_[p] →+* ZMod p) : φ = ψ := by
  ext x
  have h := PadicInt.sub_zmodRepr_mem x
  rw [PadicInt.maximalIdeal_eq_span_p, Ideal.mem_span_singleton'] at h
  obtain ⟨y, hy⟩ := h
  rw [← sub_add_cancel x (x.zmodRepr : ℤ_[p]), ← hy]
  simp [map_add, map_mul, map_natCast]

private lemma cast_toZModPow' {k : ℕ} (hk : k ≠ 0) (x : ℤ_[p]) :
    ZMod.castHom (dvd_pow_self p hk) (ZMod p) (PadicInt.toZModPow k x) = PadicInt.toZMod x := by
  have := hom_unique p ((ZMod.castHom (dvd_pow_self p hk) (ZMod p)).comp
    (PadicInt.toZModPow k)) PadicInt.toZMod
  exact RingHom.congr_fun this x

/-- For prime `p`, reducing `intVec p a` modulo `p` gives the residue vector of `a`. -/
lemma toZMod_intVec (a : Vec d n) : PadicInt.toZMod ∘ intVec p a = residue d n p a := by
  funext i; simp [intVec, residue]

/-- For prime `p`, a `p`-adic integer of norm less than one reduces to zero modulo `p`. -/
lemma toZMod_eq_zero_of_norm {z : ℤ_[p]} (hz : ‖z‖ < 1) : PadicInt.toZMod z = 0 := by
  obtain ⟨w, rfl⟩ := (PadicInt.norm_lt_one_iff_dvd z).mp hz
  simp [map_mul, map_natCast]

/-- For prime `p` and `1 ≤ r ≤ k`, if the strict Hensel inequality in coordinate `i` holds
throughout the class of `y₀` modulo `p^r`, at least `p^((k-r)n)` solutions modulo `p^k` reduce to
`y₀` modulo `p`. -/
lemma lift_count (a : Vec d n) (y₀ : Pt n ℤ_[p]) (i : Fin (n + 1)) {r k : ℕ} (hr : 1 ≤ r)
    (hrk : r ≤ k)
    (H : ∀ c : Pt n ℤ_[p], ‖valAt (intVec p a) (y₀ + (p : ℤ_[p]) ^ r • c)‖ <
      ‖jet (intVec p a) (y₀ + (p : ℤ_[p]) ^ r • c) i‖ ^ 2) :
    ((p : ℝ) ^ (k - r)) ^ n ≤
      ((univ.filter fun s : Pt n (ZMod (p ^ k)) =>
        (∀ l, ZMod.castHom (dvd_pow_self p (by omega : k ≠ 0)) (ZMod p) (s l) =
          PadicInt.toZMod (y₀ l)) ∧ valAt (residue d n (p ^ k) a) s = 0).card : ℝ) := by
  classical
  have hk : k ≠ 0 := by omega
  let cv : (Fin n → Fin (p ^ (k - r))) → Pt n ℤ_[p] :=
    fun u => Fin.insertNth i 0 (fun m => ((u m : ℕ) : ℤ_[p]))
  let y : (Fin n → Fin (p ^ (k - r))) → Pt n ℤ_[p] := fun u => y₀ + (p : ℤ_[p]) ^ r • cv u
  have hz : ∀ u, ∃ z : ℤ_[p],
      valAt (intVec p a) (fun l => y u l + if l = i then z else 0) = 0 ∧ ‖z‖ < 1 := by
    intro u
    let F := line (intVec p a) (y u) i
    have hev : ∀ t : ℤ_[p], ∀ G : Polynomial ℤ_[p], Polynomial.aeval t G = G.eval t := by
      intro t G
      simp [Polynomial.aeval_def]
    have hc : F.eval 0 = valAt (intVec p a) (y u) := by simp [F, line_eval]
    have hd : F.derivative.eval 0 = jet (intVec p a) (y u) i := by
      rw [← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_derivative]
      simp [jet, F]
    have hlt : ‖Polynomial.aeval (0 : ℤ_[p]) F‖ <
        ‖Polynomial.aeval (0 : ℤ_[p]) F.derivative‖ ^ 2 := by
      rw [hev, hev, hc, hd]; exact H (cv u)
    obtain ⟨z, hz, hz2, -⟩ := hensels_lemma hlt
    refine ⟨z, ?_, ?_⟩
    · rw [hev, show F = line (intVec p a) (y u) i from rfl, line_eval] at hz
      exact hz
    · rw [sub_zero, hev, hd] at hz2
      exact hz2.trans_le (PadicInt.norm_le_one _)
  choose z hzv hzn using hz
  let Y : (Fin n → Fin (p ^ (k - r))) → Pt n ℤ_[p] :=
    fun u l => y u l + if l = i then z u else 0
  let s : (Fin n → Fin (p ^ (k - r))) → Pt n (ZMod (p ^ k)) :=
    fun u => PadicInt.toZModPow k ∘ Y u
  have hmem : ∀ u, s u ∈ univ.filter fun s : Pt n (ZMod (p ^ k)) =>
      (∀ l, ZMod.castHom (dvd_pow_self p hk) (ZMod p) (s l) = PadicInt.toZMod (y₀ l)) ∧
        valAt (residue d n (p ^ k) a) s = 0 := by
    intro u
    refine mem_filter.mpr ⟨mem_univ _, fun l => ?_, ?_⟩
    · change ZMod.castHom _ _ (PadicInt.toZModPow k (Y u l)) = _
      rw [cast_toZModPow' p hk]
      have hp0 : PadicInt.toZMod (p : ℤ_[p]) = 0 := by simp [map_natCast]
      simp only [Y, y, Pi.add_apply, Pi.smul_apply, smul_eq_mul, map_add, map_mul, map_pow,
        hp0, zero_pow (show r ≠ 0 by omega), zero_mul, add_zero]
      split_ifs
      · rw [toZMod_eq_zero_of_norm p (hzn u), add_zero]
      · rw [map_zero, add_zero]
    · rw [← red_vec]
      change valAt (PadicInt.toZModPow k ∘ intVec p a) (PadicInt.toZModPow k ∘ Y u) = 0
      rw [← Jets.map_val]
      rw [show Y u = fun l => y u l + if l = i then z u else 0 from rfl, hzv u, map_zero]
  have hinj : Function.Injective s := by
    intro u u' h
    funext m
    have h1 := congrFun h (i.succAbove m)
    simp only [s, Y, y, cv, Function.comp, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      ite_eq_right (Fin.succAbove_ne i m), add_zero, Fin.insertNth_apply_succAbove, map_add,
      map_mul, map_pow, map_natCast, add_right_inj] at h1
    have h2 : (((p ^ r * (u m : ℕ) : ℕ)) : ZMod (p ^ k)) = ((p ^ r * (u' m : ℕ) : ℕ)) := by
      push_cast; exact h1
    rw [ZMod.natCast_eq_natCast_iff'] at h2
    have hlt : ∀ t : Fin (p ^ (k - r)), p ^ r * (t : ℕ) < p ^ k := by
      intro t
      calc p ^ r * (t : ℕ) < p ^ r * p ^ (k - r) :=
            Nat.mul_lt_mul_of_pos_left t.2 (pow_pos hp.out.pos r)
        _ = p ^ k := by rw [← pow_add, Nat.add_sub_cancel' hrk]
    rw [Nat.mod_eq_of_lt (hlt _), Nat.mod_eq_of_lt (hlt _)] at h2
    exact Fin.ext (Nat.eq_of_mul_eq_mul_left (pow_pos hp.out.pos r) h2)
  calc ((p : ℝ) ^ (k - r)) ^ n = (Fintype.card (Fin n → Fin (p ^ (k - r))) : ℝ) := by
        simp
    _ = ((univ : Finset (Fin n → Fin (p ^ (k - r)))).image s).card := by
        rw [card_image_of_injective _ hinj, card_univ]
    _ ≤ _ := by
        exact_mod_cast card_le_card fun t ht => by
          obtain ⟨u, -, rfl⟩ := mem_image.mp ht
          exact hmem u

end Medium

end HassePrincipleRandomFano

end MathlibExt.NumberTheory.HassePrincipleRandomFanoWanted
