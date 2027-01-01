/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.QuadraticTower.Rational

/-!
# Quadratic genus characters from rational primes
-/

@[expose] public noncomputable section

namespace NumberField.QuadraticTower.Internal

open Module IsDedekindDomain Finset groupCohomology
open scoped Pointwise

variable {K L : Type} [Field K] [Field L] [Algebra K L] [NumberField K] [NumberField L]

section Characters

omit [NumberField K] [NumberField L]

private theorem ratio_sq {z : Lˣ} {a : Kˣ} (hz : z ^ 2 = incl K L a) (g : Gal(L/K)) :
    (act g z / z) ^ 2 = 1 := by rw [div_pow, ← map_pow, hz, act_incl, div_self']

private theorem exists_character [CharZero L] {z : Lˣ} {a : Kˣ} (hz : z ^ 2 = incl K L a) :
    ∃ χ : Additive Gal(L/K) →+ Bit, ∀ g, sign L (χ (Additive.ofMul g)) = act g z / z := by
  choose f hf using fun g => sign_of_sq (ratio_sq hz g)
  have h0 : f 1 = 0 := sign_inj (L := L) (by rw [hf, act_one, div_self', sign_zero])
  have hmul (g h : Gal(L/K)) : f (g * h) = f g + f h := by
    apply sign_inj (L := L)
    have he : act g (sign L (f h)) = sign L (f h) := sign_action _ _
    rw [sign_add, ← he, hf, hf, hf, map_div, act_mul, mul_comm, div_mul_div_cancel]
  let χ : Additive Gal(L/K) →+ Bit :=
    { toFun := fun g => f g.toMul
      map_zero' := h0
      map_add' := fun g h => hmul g.toMul h.toMul }
  exact ⟨χ, hf⟩

end Characters

variable {S : Finset ℕ}

private theorem rad_even (hs : ∀ p ∈ S, p.Prime) {z : Kˣ} (hz : z ^ 2 = incl ℚ K (radProd S))
    {p : ℕ} (hp : p ∈ S) (v : PrimeAt K) : 2 ∣ ord v (incl ℚ K (rad p)) := by
  classical
  rw [ord_incl, ord_rad _ (hs p hp)]
  split_ifs with h
  · have he := congrArg (ord v) hz
    rw [ord_pow, ord_incl, h, ord_rat_radProd _ hs, ite_eq_left hp] at he
    exact ⟨ord v z, by rw [← he]; norm_num⟩
  · simp

private theorem rad_lifts (hs : ∀ p ∈ S, p.Prime) {z : Kˣ} (hz : z ^ 2 = incl ℚ K (radProd S))
    {T : Finset (PrimeAt K)} (ht : ∀ v ∈ T, ∀ p ∈ S, rad p ∈ locSq (below ℚ v))
    (hcl : ClosedAt L T) {p : ℕ} (hp : p ∈ S) : incl K L (incl ℚ K (rad p)) ∈ squares ⊤ := by
  apply hcl _ (invariant_incl _)
  · intro w
    rw [ord_incl]
    exact dvd_mul_of_dvd_right (rad_even hs hz hp _) _
  · intro φ
    exact rad_pos (hs p hp) ((φ.comp (algebraMap K L)).comp (algebraMap ℚ K))
  · intro w hw
    exact incl_loc w (incl_loc _ (ht (below K w) (mem_above.mp hw) p hp))

private theorem distinguish_subsets {A B : Finset ℕ} (hs : ∀ p ∈ S, p.Prime) (hA : A ⊆ S)
    (hB : B ⊆ S)
    (h : radProd A / radProd B ∈ squares ⊤) : A = B := by
  obtain ⟨x, _, hx⟩ := mem_squares.mp h
  ext p
  by_cases hp : p ∈ S
  · have he := congrArg (ord (rationalPrime p (hs p hp))) hx
    rw [ord_pow, ord_div, ord_rat_radProd _ (fun i hi => hs i (hA hi)),
      ord_rat_radProd _ (fun i hi => hs i (hB hi))] at he
    split_ifs at he <;> first | tauto | omega
  · exact iff_of_false (mt (@hA p) hp) (mt (@hB p) hp)

private theorem distinguish_complement {A B : Finset ℕ} {q : ℕ} (hs : ∀ p ∈ S, p.Prime)
    (hq : q ∈ S) (hA : A ⊆ S.erase q) (hB : B ⊆ S.erase q) :
    radProd A / radProd B * radProd S ∉ squares ⊤ := by
  intro h
  obtain ⟨x, _, hx⟩ := mem_squares.mp h
  have he := congrArg (ord (rationalPrime q (hs q hq))) hx
  rw [ord_pow, ord_mul, ord_div, ord_rat_radProd _ (fun i hi => hs i (mem_of_mem_erase (hA hi))),
    ord_rat_radProd _ (fun i hi => hs i (mem_of_mem_erase (hB hi))), ord_rat_radProd _ hs,
    ite_eq_right (mt (@hA q) (notMem_erase _ _)), ite_eq_right (mt (@hB q) (notMem_erase _ _)),
    ite_eq_left hq] at he
  omega

variable [IsGalois ℚ K] {σ : Gal(K/ℚ)}

private theorem distinguish_base {A B : Finset ℕ} {q : ℕ} (hs : ∀ p ∈ S, p.Prime)
    (hq : q ∈ S) (hA : A ⊆ S.erase q) (hB : B ⊆ S.erase q)
    (hσ : Quad σ) {z : Kˣ} (hz : z ^ 2 = incl ℚ K (radProd S))
    (h : incl ℚ K (radProd A / radProd B) ∈ squares ⊤) : A = B := by
  by_contra hne
  have hn : radProd A / radProd B ∉ squares ⊤ := fun he =>
    hne (distinguish_subsets hs (hA.trans (erase_subset _ _)) (hB.trans (erase_subset _ _)) he)
  exact hσ.res_nonsq (radProd_nsq hs ⟨_, hq⟩) hz hn (distinguish_complement hs hq hA hB) h

variable [IsGalois K L]

omit [IsGalois ℚ K] in
private theorem fixed_quotient {x y : Lˣ} {a b : Kˣ} (hx : x ^ 2 = incl K L a) (hy :
    y ^ 2 = incl K L b)
    (he : ∀ g : Gal(L/K), act g x / x = act g y / y) : a / b ∈ squares ⊤ := by
  have hfix (g : Gal(L/K)) : act g (x / y) = x / y := by
    rw [map_div, ← div_eq_one, div_div_div_comm, he, div_self']
  obtain ⟨t, ht⟩ := exists_fixed hfix
  refine ⟨t, trivial, incl_inj K L ?_⟩
  change incl K L (t ^ 2) = incl K L (a / b)
  rw [map_pow, ht, div_pow, hx, hy, map_div]

private theorem character_injection {q : ℕ} (hs : ∀ p ∈ S, p.Prime) (hq : q ∈ S)
    (hσ : Quad σ) {z : Kˣ} (hz : z ^ 2 = incl ℚ K (radProd S))
    (hl : ∀ p ∈ S, incl K L (incl ℚ K (rad p)) ∈ squares ⊤) :
    Nonempty (↥(S.erase q).powerset ↪ (Additive Gal(L/K) →+ Bit)) := by
  have hr (A : ↥(S.erase q).powerset) : incl K L (incl ℚ K (radProd A)) ∈ squares ⊤ := by
    rw [radProd, map_prod, map_prod]
    exact Subgroup.prod_mem _ (fun p hp => hl p (mem_of_mem_erase ((mem_powerset.mp A.prop) hp)))
  choose x _ hx using fun A => mem_squares.mp (hr A)
  choose χ hχ using fun A => exists_character (K := K) (L := L) (hx A)
  refine ⟨χ, ?_⟩
  intro A B he
  apply Subtype.ext
  apply distinguish_base hs hq (mem_powerset.mp A.prop) (mem_powerset.mp B.prop) hσ hz
  rw [map_div]
  exact fixed_quotient (hx A) (hx B) (fun g => by rw [← hχ A g, ← hχ B g, he])

theorem generator_bound (hs : ∀ p ∈ S, p.Prime) (hne : S.Nonempty)
    (hσ : Quad σ) {z : Kˣ} (hz : z ^ 2 = incl ℚ K (radProd S))
    {T : Finset (PrimeAt K)} (ht : ∀ v ∈ T, ∀ p ∈ S, rad p ∈ locSq (below ℚ v))
    (hcl : ClosedAt L T) : #S - 1 ≤ finrank Bit (H1 (binary Gal(L/K))) := by
  classical
  obtain ⟨q, hq⟩ := hne
  obtain ⟨e⟩ := character_injection hs hq hσ hz (L := L) (fun p hp => rad_lifts hs hz ht hcl hp)
  have hfin : Finite (Additive Gal(L/K) →+ Bit) :=
    Finite.of_injective (fun φ : Additive Gal(L/K) →+ Bit => fun g => φ g)
      (fun _ _ h => AddMonoidHom.ext (congrFun h))
  have : Module.Finite Bit (Additive Gal(L/K) →+ Bit) := Module.Finite.of_finite
  have hh := Nat.card_le_card_of_injective e e.injective
  rw [Nat.card_eq_fintype_card (α := ↥(S.erase q).powerset), Fintype.card_coe, card_powerset,
    card_erase_of_mem hq, Module.natCard_eq_pow_finrank (K := Bit), Nat.card_zmod] at hh
  rw [(H1IsoOfIsTrivial (binary Gal(L/K))).toLinearEquiv.finrank_eq]
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hh

end NumberField.QuadraticTower.Internal
