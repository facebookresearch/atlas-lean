/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.NumberTheory.HassePrincipleRandomFano.Internal.RobustHensel

/-!
# Lower bounds for the numbers of zeros of a form modulo prime powers
-/

@[expose] public section

namespace MathlibExt.NumberTheory.HassePrincipleRandomFanoWanted

namespace HassePrincipleRandomFano

namespace Medium

open MvPolynomial Jets Finset Residues

variable {d n : ℕ} (p : ℕ) [hp : Fact p.Prime]

/-- Points modulo `p ^ k` with a coordinate whose canonical representative is not divisible by
`p`. -/
def NzP (k : ℕ) (s : Pt n (ZMod (p ^ k))) : Prop := ∃ l, (s l).val % p ≠ 0

open Classical in
/-- For prime `p`, the number of zeros modulo `p ^ k` not divisible by `p`. -/
noncomputable def lcount (k : ℕ) (a : Vec d n) : ℝ :=
  ((univ.filter fun s : Pt n (ZMod (p ^ k)) => NzP p k s ∧
    valAt (residue d n (p ^ k) a) s = 0).card : ℝ)

/-- For prime `p`, the number of nonzero zeros modulo `p` whose normalised point is nonsingular in
its pivot chart. -/
noncomputable def sm (b : Co d n (ZMod p)) : ℝ := by
  classical
  exact (((nz n (ZMod p)).filter fun x => valAt b x = 0 ∧
    ¬ singular b (nrm x) (piv x)).card : ℝ)

private lemma nzP_of_cast {k : ℕ} (hk : k ≠ 0) (s : Pt n (ZMod (p ^ k))) (l : Fin (n + 1))
    (h : ZMod.castHom (dvd_pow_self p hk) (ZMod p) (s l) ≠ 0) : NzP p k s := by
  have : NeZero (p ^ k) := ⟨pow_ne_zero _ hp.out.ne_zero⟩
  refine ⟨l, fun h0 => h ?_⟩
  rw [ZMod.castHom_apply, ZMod.cast_eq_val, ZMod.natCast_eq_zero_iff]
  exact Nat.dvd_of_mod_eq_zero h0

private lemma toZModPow_p_pow (r : ℕ) (c : ℤ_[p]) :
    PadicInt.toZModPow r ((p : ℤ_[p]) ^ r * c) = 0 := by
  rw [map_mul, map_pow, map_natCast, ← Nat.cast_pow, ZMod.natCast_self, zero_mul]

private lemma toZModPow_add_pow {r e : ℕ} (her : e ≤ r) (y₀ c : Pt n ℤ_[p]) :
    PadicInt.toZModPow e ∘ (y₀ + (p : ℤ_[p]) ^ r • c) = PadicInt.toZModPow e ∘ y₀ := by
  funext l
  simp only [Function.comp, Pi.add_apply, Pi.smul_apply, smul_eq_mul, map_add]
  rw [show (p : ℤ_[p]) ^ r = (p : ℤ_[p]) ^ e * (p : ℤ_[p]) ^ (r - e) by
    rw [← pow_add, Nat.add_sub_cancel' her], mul_assoc, toZModPow_p_pow, add_zero]

private lemma norm_ge_of_mod {e : ℕ} {v : ℤ_[p]} (h : PadicInt.toZModPow e v ≠ 0) :
    (p : ℝ) ^ (-(e : ℤ) + 1) ≤ ‖v‖ := by
  rw [Ne, norm_mod, PadicInt.norm_le_pow_iff_norm_lt_pow_add_one] at h
  exact le_of_not_gt h

/-- For prime `p`, `e ≥ 1` and `k ≥ 2e - 1`, if the form is soluble over `ℚ_[p]` and has no singular
projective zero modulo `p^e`, then `lcount p k a ≥ p^((k-(2e-1))n)`. -/
lemma lcount_small {e k : ℕ} (he : 1 ≤ e) (hk : 2 * e - 1 ≤ k) (a : Vec d n)
    (hsol : HasSolutionsIn (form d n a) ℚ_[p]) (hnb : ¬ bad (residue d n (p ^ e) a)) :
    ((p : ℝ) ^ (k - (2 * e - 1))) ^ n ≤ lcount p k a := by
  classical
  obtain ⟨x, j, hxj, hval⟩ := (integral_iff p a).mp hsol
  set r := 2 * e - 1 with hr
  have hns : ¬ singular (residue d n (p ^ e) a) (PadicInt.toZModPow e ∘ x) j :=
    fun h => hnb ⟨_, j, h⟩
  have hi : ∃ i, i ≠ j ∧ jet (residue d n (p ^ e) a) (PadicInt.toZModPow e ∘ x) i ≠ 0 := by
    by_contra hcon
    push Not at hcon
    refine hns ⟨by simp [hxj], ?_, hcon⟩
    rw [← red_vec, ← Jets.map_val, hval, map_zero]
  obtain ⟨i, hij, hjet⟩ := hi
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.out.one_lt
  have H : ∀ c : Pt n ℤ_[p], ‖valAt (intVec p a) (x + (p : ℤ_[p]) ^ r • c)‖ <
      ‖jet (intVec p a) (x + (p : ℤ_[p]) ^ r • c) i‖ ^ 2 := by
    intro c
    set y := x + (p : ℤ_[p]) ^ r • c
    have hv : ‖valAt (intVec p a) y‖ ≤ (p : ℝ) ^ (-(r : ℤ)) := by
      rw [← norm_mod, Jets.map_val, red_vec, toZModPow_add_pow p le_rfl, ← red_vec,
        ← Jets.map_val, hval, map_zero]
    have hj : (p : ℝ) ^ (-(e : ℤ) + 1) ≤ ‖jet (intVec p a) y i‖ := by
      apply norm_ge_of_mod p
      rw [Jets.map_jet, red_vec, toZModPow_add_pow p (by omega)]
      exact hjet
    calc ‖valAt (intVec p a) y‖ ≤ (p : ℝ) ^ (-(r : ℤ)) := hv
      _ < ((p : ℝ) ^ (-(e : ℤ) + 1)) ^ 2 := by
          rw [← zpow_natCast, ← zpow_mul]
          apply zpow_lt_zpow_right₀ hp1
          have : (r : ℤ) = 2 * e - 1 := by rw [hr]; omega
          rw [this]; push_cast; linarith
      _ ≤ ‖jet (intVec p a) y i‖ ^ 2 := pow_le_pow_left₀ (by positivity) hj 2
  have hl := lift_count p a x i (by omega) hk H
  refine hl.trans ?_
  unfold lcount
  exact_mod_cast card_le_card fun s hs => by
    obtain ⟨-, h1, h2⟩ := mem_filter.mp hs
    refine mem_filter.mpr ⟨mem_univ _, nzP_of_cast p (by omega) s j ?_, h2⟩
    rw [h1 j, hxj, map_one]
    exact one_ne_zero

private lemma toZMod_val_cast (c : ZMod p) : PadicInt.toZMod ((c.val : ℕ) : ℤ_[p]) = c := by
  rw [map_natCast, ZMod.natCast_zmod_val]

/-- For prime `p` and `k ≥ 1`, each nonzero zero modulo `p` whose normalised point is nonsingular
has at least `p^((k-1)n)` lifts to zeros modulo `p^k`. -/
private lemma fibre_ge {k : ℕ} (hk : 1 ≤ k) (a : Vec d n) {x : Pt n (ZMod p)} (hx : x ≠ 0)
    (hval : valAt (residue d n p a) x = 0)
    (hsm : ¬ singular (residue d n p a) (nrm x) (piv x)) :
    ((p : ℝ) ^ (k - 1)) ^ n ≤ ((univ.filter fun s : Pt n (ZMod (p ^ k)) =>
      (∀ l, ZMod.castHom (dvd_pow_self p (by omega : k ≠ 0)) (ZMod p) (s l) = x l) ∧
        valAt (residue d n (p ^ k) a) s = 0).card : ℝ) := by
  classical
  have hk0 : k ≠ 0 := by omega
  set x' := nrm x with hx'
  set j := piv x
  have hx'j : x' j = 1 := nrm_piv hx
  have hval' : valAt (residue d n p a) x' = 0 := (val_nrm_eq_zero hx).mpr hval
  have hi : ∃ i, i ≠ j ∧ jet (residue d n p a) x' i ≠ 0 := by
    by_contra hcon
    push Not at hcon
    exact hsm ⟨hx'j, hval', hcon⟩
  obtain ⟨i, -, hjet⟩ := hi
  set y₀ : Pt n ℤ_[p] := fun l => (((x' l).val : ℕ) : ℤ_[p])
  have hy₀ : PadicInt.toZMod ∘ y₀ = x' := funext fun l => toZMod_val_cast p (x' l)
  have hred : ∀ c : Pt n ℤ_[p], PadicInt.toZMod ∘ (y₀ + (p : ℤ_[p]) ^ 1 • c) = x' := by
    intro c
    funext l
    simp only [Function.comp, Pi.add_apply, Pi.smul_apply, smul_eq_mul, map_add, map_mul,
      map_pow, map_natCast, ZMod.natCast_self, zero_pow one_ne_zero, zero_mul, add_zero]
    exact congrFun hy₀ l
  have H : ∀ c : Pt n ℤ_[p], ‖valAt (intVec p a) (y₀ + (p : ℤ_[p]) ^ 1 • c)‖ <
      ‖jet (intVec p a) (y₀ + (p : ℤ_[p]) ^ 1 • c) i‖ ^ 2 := by
    intro c
    have h1 : PadicInt.toZMod (valAt (intVec p a) (y₀ + (p : ℤ_[p]) ^ 1 • c)) = 0 := by
      rw [Jets.map_val, toZMod_intVec, hred, hval']
    have h2 : PadicInt.toZMod (jet (intVec p a) (y₀ + (p : ℤ_[p]) ^ 1 • c) i) ≠ 0 := by
      rw [Jets.map_jet, toZMod_intVec, hred]; exact hjet
    have hn1 : ‖valAt (intVec p a) (y₀ + (p : ℤ_[p]) ^ 1 • c)‖ < 1 := by
      rw [PadicInt.norm_lt_one_iff_dvd]
      have : valAt (intVec p a) (y₀ + (p : ℤ_[p]) ^ 1 • c) ∈ RingHom.ker PadicInt.toZMod := h1
      rw [PadicInt.ker_toZMod, PadicInt.maximalIdeal_eq_span_p,
        Ideal.mem_span_singleton] at this
      exact this
    have hn2 : ‖jet (intVec p a) (y₀ + (p : ℤ_[p]) ^ 1 • c) i‖ = 1 := by
      refine le_antisymm (PadicInt.norm_le_one _) (le_of_not_gt fun hlt => h2 ?_)
      exact toZMod_eq_zero_of_norm p hlt
    rw [hn2, one_pow]; exact hn1
  have hl := lift_count p a y₀ i le_rfl hk H
  -- scale the lifts of the normalised point back to lifts of `x`
  set c := x j with hc
  have hc0 : c ≠ 0 := piv_ne hx
  set ct : ZMod (p ^ k) := ((c.val : ℕ) : ZMod (p ^ k)) with hct
  have hcu : IsUnit ct := by
    rw [hct, ZMod.isUnit_iff_coprime]
    refine Nat.Coprime.pow_right k (Nat.Coprime.symm ?_)
    refine (Nat.Prime.coprime_iff_not_dvd hp.out).mpr fun h => ?_
    have hv0 : c.val ≠ 0 := by rwa [Ne, ZMod.val_eq_zero]
    have := Nat.le_of_dvd (Nat.pos_of_ne_zero hv0) h
    exact absurd (ZMod.val_lt c) (not_lt.mpr this)
  have hcast : ZMod.castHom (dvd_pow_self p hk0) (ZMod p) ct = c := by
    rw [hct, map_natCast, ZMod.natCast_zmod_val]
  have hxc : ∀ l, c * x' l = x l := by
    intro l
    simp only [hx', nrm, Pi.smul_apply, smul_eq_mul, hc]
    rw [← mul_assoc, mul_inv_cancel₀ hc0, one_mul]
  refine hl.trans ?_
  have hinj : Function.Injective fun s : Pt n (ZMod (p ^ k)) => ct • s := by
    intro s s' h
    funext l
    exact hcu.mul_left_cancel (congrFun h l)
  rw [← card_image_of_injective _ hinj]
  exact_mod_cast card_le_card fun t ht => by
    obtain ⟨s, hs, rfl⟩ := mem_image.mp ht
    obtain ⟨-, h1, h2⟩ := mem_filter.mp hs
    refine mem_filter.mpr ⟨mem_univ _, fun l => ?_, ?_⟩
    · simp only [Pi.smul_apply, smul_eq_mul, map_mul, hcast, h1 l]
      rw [← hxc l]; congr 1; exact congrFun hy₀ l
    · rw [valAt_smul, h2, mul_zero]

/-- For prime `p` and `k ≥ 1`, the number of zeros modulo `p^k` not divisible by `p` is at least
`p^((k-1)n)` times the number of smooth nonzero zeros modulo `p`. -/
lemma lcount_large {k : ℕ} (hk : 1 ≤ k) (a : Vec d n) :
    ((p : ℝ) ^ (k - 1)) ^ n * sm p (residue d n p a) ≤ lcount p k a := by
  classical
  have hk0 : k ≠ 0 := by omega
  set S := (nz n (ZMod p)).filter fun x => valAt (residue d n p a) x = 0 ∧
    ¬ singular (residue d n p a) (nrm x) (piv x)
  set fib : Pt n (ZMod p) → Finset (Pt n (ZMod (p ^ k))) := fun x =>
    univ.filter fun s => (∀ l, ZMod.castHom (dvd_pow_self p hk0) (ZMod p) (s l) = x l) ∧
      valAt (residue d n (p ^ k) a) s = 0
  have hdisj : (S : Set (Pt n (ZMod p))).PairwiseDisjoint fib := by
    intro x _ x' _ hne
    refine disjoint_left.mpr fun s h1 h2 => hne ?_
    funext l
    exact ((mem_filter.mp h1).2.1 l).symm.trans ((mem_filter.mp h2).2.1 l)
  have hsub : S.biUnion fib ⊆ univ.filter fun s : Pt n (ZMod (p ^ k)) => NzP p k s ∧
      valAt (residue d n (p ^ k) a) s = 0 := by
    intro s hs
    obtain ⟨x, hxS, hsx⟩ := mem_biUnion.mp hs
    obtain ⟨-, h1, h2⟩ := mem_filter.mp hsx
    have hx0 : x ≠ 0 := by simpa [nz] using (mem_filter.mp hxS).1
    obtain ⟨l, hl⟩ := Function.ne_iff.mp hx0
    exact mem_filter.mpr ⟨mem_univ _, nzP_of_cast p hk0 s l (by rw [h1 l]; exact hl), h2⟩
  have hcard := card_le_card hsub
  rw [card_biUnion hdisj] at hcard
  unfold lcount sm
  calc ((p : ℝ) ^ (k - 1)) ^ n * (S.card : ℝ) = ∑ _x ∈ S, ((p : ℝ) ^ (k - 1)) ^ n := by
        rw [sum_const, nsmul_eq_mul, mul_comm]
    _ ≤ ∑ x ∈ S, ((fib x).card : ℝ) := by
        refine sum_le_sum fun x hx => ?_
        obtain ⟨hxnz, hv, hs⟩ := mem_filter.mp hx
        exact fibre_ge p hk a (by simpa [nz] using hxnz) hv hs
    _ ≤ _ := by exact_mod_cast hcard

end Medium

end HassePrincipleRandomFano

end MathlibExt.NumberTheory.HassePrincipleRandomFanoWanted
