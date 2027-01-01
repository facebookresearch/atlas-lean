/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.FullSylowBasis.FiniteStage

/-!
# Separating a mark from old elements by a wreath product

For distinct primes `p` and `q`, adjoin a cyclic `p`-factor and a base of exponent `q`.
Require the envelope excluding `q` to fix a chosen function under the affine action.
The resulting twisted translation lies in the `p`-mark, but its commutator with any
old element outside the envelope is a nontrivial base element.
-/

namespace FullSylowBasis

open Nat (Primes)
open RegularWreathProduct
open scoped commutatorElement

noncomputable section

private abbrev Cyc (p : Primes) := Multiplicative (ZMod p)
private abbrev W (A : Stage) (p q : Primes) := Cyc q ≀ᵣ (Cyc p × A.G)

variable (A : Stage) (p q : Primes) (u : Cyc q)

open scoped Classical in
private def flag (i : Cyc p × A.G) : Cyc q :=
  if i.1 = 1 ∧ i.2 ∈ A.avoid q then u else 1

private def envelope (r : Primes) : Subgroup (W A p q) where
  carrier := {x | x.right.2 ∈ A.avoid r ∧ (r = p → x.right.1 = 1) ∧
    (r = q → ∀ i, x.left i * flag A p q u (x.right⁻¹ * i) = flag A p q u i)}
  one_mem' := by simp
  mul_mem' := by
    rintro x y ⟨hx, hx', fx⟩ ⟨hy, hy', fy⟩
    refine ⟨(A.avoid r).mul_mem hx hy, fun h => by simp [hx' h, hy' h], fun h i => ?_⟩
    simp only [mul_left, Pi.mul_apply, mul_right, mul_inv_rev, mul_assoc, fy h, fx h]
  inv_mem' := by
    rintro x ⟨hx, hx', fx⟩
    refine ⟨(A.avoid r).inv_mem hx, fun h => by simp [hx' h], fun h i => ?_⟩
    simpa [inv_mul_eq_iff_eq_mul] using (fx h (x.right * i)).symm

private def enlarge : Stage where
  G := W A p q
  finite := by
    let : NeZero (p : ℕ) := ⟨p.property.ne_zero⟩
    let : NeZero (q : ℕ) := ⟨q.property.ne_zero⟩
    infer_instance
  avoid := envelope A p q u
  free r x hx h := by
    have hr : x.right ^ (r : ℕ) = 1 :=
      (map_pow rightHom x (r : ℕ)).symm.trans (by rw [h, map_one])
    have h1 : x.right = 1 := by
      refine Prod.ext ?_ (A.free r _ hx.1 (by simpa using congrArg Prod.snd hr))
      by_cases he : r = p
      · exact hx.2.1 he
      · exact cyclic_eq_one (Ne.symm he) (by simpa using congrArg Prod.fst hr)
    refine RegularWreathProduct.ext (funext fun i => ?_) h1
    by_cases he : r = q
    · simpa [h1] using hx.2.2 he i
    · exact cyclic_eq_one (Ne.symm he) ((base_pow h1 (r : ℕ) i).symm.trans (by rw [h]; rfl))

private def old : A.G →* W A p q := inl.comp (MonoidHom.inr _ _)

private lemma reflect (r : Primes) (g : A.G) :
    old A p q g ∈ (enlarge A p q u).avoid r ↔ g ∈ A.avoid r := by
  refine ⟨fun h => h.1, fun hg => ⟨hg, fun _ => rfl, ?_⟩⟩
  rintro rfl i
  change 1 * flag A p r u ((1, g)⁻¹ * i) = flag A p r u i
  classical
  rw [one_mul, flag, flag]
  apply if_congr _ rfl rfl
  exact and_congr (by change ((1 : Cyc p)⁻¹ * i.1 = 1) ↔ _; rw [inv_one, one_mul])
    ((A.avoid r).mul_mem_cancel_left ((A.avoid r).inv_mem hg))

private def twist (t : Cyc p) : W A p q :=
  ⟨fun i => flag A p q u i * (flag A p q u ((t, 1)⁻¹ * i))⁻¹, (t, 1)⟩

private lemma twist_mem (t : Cyc p) : twist A p q u t ∈ (enlarge A p q u).mark p := by
  refine Stage.mem_mark.mpr fun r hr => ⟨(A.avoid r).one_mem, fun h => (hr h).elim, ?_⟩
  intro _ i
  simp [twist]

private lemma base_eq_one (hne : p ≠ q) (K : Subgroup (W A p q)) (hK : IsPGroup p K)
    {x : W A p q} (hx : x ∈ K) (hr : x.right = 1) : x = 1 := by
  have hq : x ^ (q : ℕ) = 1 := by
    refine RegularWreathProduct.ext (funext fun i => ?_) ?_
    · rw [base_pow hr]
      exact orderOf_dvd_iff_pow_eq_one.mp
        ((orderOf_dvd_natCard (x.left i)).trans (dvd_of_eq (Nat.card_zmod q)))
    · change rightHom (x ^ (q : ℕ)) = 1
      rw [map_pow, rightHom_eq_right, hr, one_pow]
  by_contra h
  let : Fact (Nat.Prime p) := ⟨p.property⟩
  have hd := hK.dvd_orderOf (g := ⟨x, hx⟩) (fun he => h (congrArg Subtype.val he))
  rw [← Subgroup.orderOf_coe] at hd
  exact hne (Subtype.ext ((Nat.prime_dvd_prime_iff_eq p.property q.property).mp
    (hd.trans (orderOf_dvd_of_pow_eq_one hq))))

private lemma separate (hne : p ≠ q) (hu : u ≠ 1) (t : Cyc p) (ht : t ≠ 1)
    (K : Subgroup (W A p q)) (hK : IsPGroup p K) (hle : (enlarge A p q u).mark p ≤ K)
    (g : A.G) (hg : old A p q g ∈ K) : g ∈ A.avoid q := by
  have hm := hle (twist_mem A p q u t)
  have hc : ⁅old A p q g, twist A p q u t⁆ ∈ K :=
    K.mul_mem (K.mul_mem (K.mul_mem hg hm) (K.inv_mem hg)) (K.inv_mem hm)
  have hr : ⁅old A p q g, twist A p q u t⁆.right = 1 := by
    simp [commutatorElement_def, old, twist]
  have he := commutatorElement_eq_one_iff_mul_comm.mp (base_eq_one A p q hne K hK hc hr)
  by_contra hn
  have hi := congrArg (fun x : W A p q => x.left 1) he
  exact hu (by simpa [old, twist, flag, ht, hn, inv_eq_one] using hi.symm)

/-- For each ordered pair of distinct primes a finite separating extension exists. -/
public theorem exists_step (hne : p ≠ q) : ∃ B : Stage, Nonempty (Step A B p q) := by
  let : Fact (Nat.Prime p) := ⟨p.property⟩
  let : Fact (Nat.Prime q) := ⟨q.property⟩
  obtain ⟨t, ht⟩ := exists_ne (1 : Cyc p)
  obtain ⟨u, hu⟩ := exists_ne (1 : Cyc q)
  refine ⟨enlarge A p q u, ⟨old A p q, ?_, reflect A p q u, separate A p q u hne hu t ht⟩⟩
  exact fun _ _ h => congrArg (fun x : W A p q => x.right.2) h

end

end FullSylowBasis
