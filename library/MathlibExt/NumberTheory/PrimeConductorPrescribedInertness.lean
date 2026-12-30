/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.Cyclotomic.QuadraticSubfield
public import MathlibExt.NumberTheory.NumberField.QuadraticFieldPrimeDecomposition
public import Mathlib.NumberTheory.NumberField.Discriminant.Different
import Mathlib.NumberTheory.LSeries.PrimesInAP
import Mathlib.Data.Nat.ChineseRemainder
import Mathlib.Tactic

/-!
# Prime-conductor imaginary quadratic layers with simultaneous inertness

## References

* J. S. Milne, *Class Field Theory*, VII, Proposition 7.2 and Lemma 7.3.
-/

namespace CyclotomicField
open NumberField Module MetaMathlibExt
open scoped NumberField IntermediateField
private lemma choosePrime (S : Finset Nat.Primes) (B : ℕ) : ∃ l : ℕ,
    l.Prime ∧ l > B ∧ l % 8 = 3 ∧ (∀ p ∈ S, p.val < l) ∧
    ∀ p ∈ S, kroneckerSym (-(l:ℤ)) p.val = -1 := by
  classical
  let modl (p : Nat.Primes) := if p.val = 2 then 8 else p.val
  have pos (p : Nat.Primes) : 0 < modl p := by
    dsimp [modl]; split <;> first | decide | exact p.prop.pos
  let two : Nat.Primes := ⟨2,Nat.prime_two⟩
  let T := insert two S
  have cp2 (p : Nat.Primes) (h : p.val ≠ 2) : (8:ℕ).Coprime p.val := by
    have cp := Nat.coprime_two_left.mpr (p.prop.odd_of_ne_two h)
    exact cp.pow_left 3
  have pair : Set.Pairwise (T : Set Nat.Primes) (Function.onFun Nat.Coprime modl) := by
    intro p _ q _ pq; change (modl p).Coprime (modl q)
    have ne : p.val ≠ q.val := fun e => pq (Subtype.ext e)
    by_cases hp : p.val = 2 <;> by_cases hq : q.val = 2 <;>
      simp only [modl,hp,hq,ite_true,ite_false]
    · exact (ne (hp.trans hq.symm)).elim
    · exact cp2 q hq
    · exact (cp2 p hp).symm
    · exact (Nat.coprime_primes p.prop q.prop).mpr ne
  have residues (p : Nat.Primes) : ∃ x : ℕ, x.Coprime (modl p) ∧
      (p.val = 2 → x = 3) ∧ (p.val ≠ 2 → ¬IsSquare (-(x:ZMod p.val))) := by
    by_cases hp : p.val = 2
    · exact ⟨3,by simp only [modl,hp,ite_true]; decide,fun _ => rfl,fun h => (h hp).elim⟩
    let pr : Fact p.val.Prime := ⟨p.prop⟩
    obtain ⟨u,hu⟩ := FiniteField.exists_nonsquare (F := ZMod p.val) (by rwa [ZMod.ringChar_zmod_n])
    have nz : u ≠ 0 := fun h => hu (by rw [h]; exact ⟨0,by simp⟩)
    refine ⟨(-u).val,?_,fun h => (hp h).elim,fun _ => ?_⟩
    · change (-u).val.Coprime (if p.val = 2 then 8 else p.val)
      simp only [ite_eq_right hp]
      exact (ZMod.isUnit_iff_coprime _ _).mp (by
        rw [ZMod.natCast_zmod_val]; exact isUnit_iff_ne_zero.mpr (neg_ne_zero.mpr nz))
    · simpa using hu
  choose r cop atTwo atOdd using residues
  let a := Nat.chineseRemainderOfFinset r modl T (fun p _ => (pos p).ne') pair
  let m := ∏ p ∈ T, modl p
  have ac : a.val.Coprime m := Nat.coprime_prod_right_iff.mpr (fun p hp => by
    change Nat.gcd a.val (modl p) = 1
    rw [Nat.gcd_comm,Nat.gcd_rec]; rw [show a.val % (modl p) = r p % (modl p) from a.prop p hp]
    rw [←Nat.gcd_rec,Nat.gcd_comm]; exact cop p)
  have hm : m ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun p _ => (pos p).ne')
  obtain ⟨l,lb,lp,eq⟩ := Nat.forall_exists_prime_gt_and_modEq (max B (S.sup Subtype.val)) hm ac
  have red (p : Nat.Primes) (h : p ∈ T) :=
    (eq.of_dvd (Finset.dvd_prod_of_mem modl h)).trans (a.prop p h)
  have eight : l % 8 = 3 := by
    simpa [two,modl,atTwo two rfl,Nat.ModEq] using red two (Finset.mem_insert_self ..)
  refine ⟨l,lp,lt_of_le_of_lt (le_max_left ..) lb,eight,
    fun p hp => lt_of_le_of_lt ((Finset.le_sup hp).trans (le_max_right ..)) lb,?_⟩
  intro p hp; rw [kroneckerSym_prime _ _ p.prop]; by_cases ep : p.val = 2
  · rw [ep,kroneckerAtPrime_two,kroneckerAtTwo]; omega
  · let pr : Fact p.val.Prime := ⟨p.prop⟩
    rw [kroneckerAtPrime,ite_eq_right ep,dite_eq_left p.prop,legendreSym.eq_neg_one_iff]
    have cast : (l:ZMod p.val) = r p := (ZMod.natCast_eq_natCast_iff ..).mpr (by
      simpa only [modl,ite_eq_right ep] using red p (Finset.mem_insert_of_mem hp))
    push_cast; rw [cast]; exact atOdd p ep

/-- **A prime-conductor imaginary quadratic cyclotomic field can be inert at prescribed primes.**
For every finite set `S` of rational primes and every natural number `B`, there is a prime
`ℓ ≡ 3 (mod 8)` with `ℓ > B` and `ℓ > p` for every `p` in `S`, together with an element `x` of the
cyclotomic field `ℚ(ζ_ℓ)` with `x² = -ℓ`, such that `K = ℚ(x)`:
* has degree 2 over `ℚ` and is the unique intermediate field of `ℚ(ζ_ℓ)` of degree 2;
* has discriminant `-ℓ` and no real embedding;
* is unramified at every rational prime `q ≠ ℓ`;
* for every `p` in `S`, the ideal `p 𝓞_K` is prime and has absolute norm `p²`, so its residue
  field has `p²` elements.

Source: J. S. Milne, [*Class Field Theory*](https://www.jmilne.org/math/CourseNotes/CFT.pdf),
v4.03, VII, Proposition 7.2 and Lemma 7.3, pp. 220–221. The prime-conductor construction for
local degree two is derived here, not a proof of general cyclic cyclotomic Brauer splitting. -/
public theorem prime_conductor_quadratic_layer_inert_at_prescribed_primes
    (S : Finset Nat.Primes) (B : ℕ) : ∃ (l : ℕ) (_hl : l.Prime), B < l ∧ l % 8 = 3 ∧
      (∀ p ∈ S, p.val < l) ∧ ∃ (x : CyclotomicField l ℚ), x^2= -(l : CyclotomicField l ℚ) ∧
      let K := ℚ⟮x⟯
      finrank ℚ K = 2 ∧ (∀ E : IntermediateField ℚ (CyclotomicField l ℚ), finrank ℚ E = 2 → E = K) ∧
      NumberField.discr K= -(l:ℤ) ∧ IsEmpty (K →+* ℝ) ∧
      (∀ q : ℕ, q.Prime → q ≠ l → Algebra.IsUnramifiedIn (𝓞 K) (Ideal.span {(q:ℤ)})) ∧
      ∀ p ∈ S, (Ideal.span {(p.val:𝓞 K)}).IsPrime ∧
        Ideal.absNorm (Ideal.span {(p.val:𝓞 K)}) = p.val^2 := by
  obtain ⟨l,hl,hB,h8,hS,hs⟩ := choosePrime S B
  have h2 : l ≠ 2 := by omega
  obtain ⟨x,hx⟩ := exists_sq_eq_signed_prime l hl h2
  have sign : Odd ((l-1)/2) := Nat.odd_iff.mpr (by omega)
  have xs : x^2= -(l:CyclotomicField l ℚ) := by rw [hx,sign.neg_one_pow,neg_one_mul]
  refine ⟨l,hl,hB,h8,hS,x,xs,?_⟩
  let K := ℚ⟮x⟯; let hdiv := (hl.even_sub_one h2).two_dvd
  have field := adjoin_eq_quadratic_subfield l hl h2 x hx
  have rank : finrank ℚ K = 2 := (eq_intermediateFieldOfFinrank_iff l 2 hl hdiv K).mp field
  let y : K := ⟨x,IntermediateField.mem_adjoin_simple_self ℚ x⟩
  have y2 : y^2= -(l:K) := by apply Subtype.ext; exact xs
  have disc : NumberField.discr K= -(l:ℤ) := by
    rw [NumberField.discr_eq_of_sq_eq rank (m := -(l:ℤ)) (θ := y) (by simpa using y2)
      (by exact (Int.prime_iff_natAbs_prime.mpr (by simpa using hl)).squarefree) (by omega),
      ite_eq_left (by omega)]
  refine ⟨rank,fun E r =>
    ((eq_intermediateFieldOfFinrank_iff l 2 hl hdiv E).mpr r).trans field.symm,
    disc,⟨fun m => ?_⟩,?_,?_⟩
  · have e := congrArg m y2; simp only [map_pow,map_neg,map_natCast] at e
    nlinarith [sq_nonneg (m y),Nat.cast_pos (α := ℝ).mpr hl.pos]
  · intro q hq hne
    apply (NumberField.not_dvd_discr_iff_isUnramifiedIn K (𝓞 K) (Nat.prime_iff_prime_int.mp hq)).mp
    rw [disc,dvd_neg]; exact_mod_cast fun h => hne ((Nat.prime_dvd_prime_iff_eq hq hl).mp h)
  · intro p hp; apply (NumberField.primeDecomposition_kroneckerSym_discr rank p.prop).2.2
    rw [disc]; exact hs p hp
end CyclotomicField
