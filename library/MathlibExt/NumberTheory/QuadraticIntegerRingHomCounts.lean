/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.NumberField.QuadraticFieldPrimeDecomposition
public import Mathlib.Data.ZMod.Basic
import Mathlib.NumberTheory.ArithmeticFunction.Defs
import Mathlib.Data.ZMod.Units
import Mathlib.Tactic

/-!
# Counting maps from quadratic integers to residue rings

## References

* J. S. Milne, *Algebraic Number Theory*, Example 3.44.
-/

namespace NumberField
open Module Polynomial Finset
open scoped NumberField
private abbrev valQ {A : Type*} [CommRing A] (b c : ℤ) (x : A) : A :=
  x ^ 2 + b * x + c

private abbrev Sol (b c : ℤ) (N : ℕ) :=
  { x : ZMod N // valQ b c x = 0 }

private def project {N M : ℕ} (h : M ∣ N) (b c : ℤ) : Sol b c N → Sol b c M := fun x =>
  ⟨ZMod.castHom h _ x.val, by
    simpa only [valQ, map_add, map_pow, map_mul, map_intCast, map_zero] using
      congrArg (ZMod.castHom h (ZMod M)) x.property⟩

private lemma castTest (b c : ℤ) (M : ℕ) (a : ℤ) :
    valQ b c (a : ZMod M) = 0 ↔ (M : ℤ) ∣ valQ b c a := by
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]; simp [valQ]

private lemma unitCriterion (p k : ℕ) (hp : p.Prime) (s : ZMod (p ^ (k + 1))) :
    ZMod.castHom (dvd_pow_self p (Nat.succ_ne_zero k)) (ZMod p) s ≠ 0 → IsUnit s := by
  have _quadraticResiduePowerPositive : NeZero (p ^ (k + 1)) := ⟨pow_ne_zero _ hp.ne_zero⟩
  intro h; have eq := ZMod.natCast_zmod_val s; rw [← eq] at h ⊢; rw [map_natCast] at h
  exact
    (ZMod.isUnit_natCast_iff_not_dvd_pow hp (Nat.succ_pos k)).mpr
      (fun dv => h ((ZMod.natCast_eq_zero_iff ..).mpr dv))

private lemma simpleLift (b c : ℤ) (p : ℕ) (hp : p.Prime)
    (simple : ∀ x : Sol b c p, 2 * x.val + b ≠ 0) (k : ℕ) :
    Function.Bijective (project (dvd_pow_self p (Nat.succ_ne_zero k)) b c) := by
  let π (j : ℕ) := ZMod.castHom (dvd_pow_self p (Nat.succ_ne_zero j)) (ZMod p)
  have inj (j : ℕ) :
    Function.Injective (project (dvd_pow_self p (Nat.succ_ne_zero j)) b c) := by
    intro x y e; have eq : π j x.val = π j y.val := congrArg Subtype.val e
    have unit :=
      unitCriterion p j hp (x.val + y.val + b)
        (by
          change π j _ ≠ 0; rw [map_add, map_add, map_intCast, ← eq, ← two_mul]
          exact simple ⟨_, (project _ b c x).property⟩)
    have prod : (x.val - y.val) * (x.val + y.val + b) = 0 := by
      linear_combination x.property - y.property
    exact
      Subtype.ext
        (sub_eq_zero.mp
          (unit.mul_left_inj.mp
            (by simpa using prod :
              (x.val - y.val) * (x.val + y.val + b) = 0 * (x.val + y.val + b))))
  refine ⟨inj k, ?_⟩
  induction k with
  | zero =>
    intro x; obtain ⟨a, ha⟩ := ZMod.intCast_surjective x.val
    refine ⟨⟨(a : ZMod (p ^ 1)), ?_⟩, Subtype.ext ?_⟩
    · rw [pow_one, ha]; exact x.property
    · exact (map_intCast (π 0) a).trans ha
  | succ k ih =>
    intro x; obtain ⟨y, hy⟩ := ih x; obtain ⟨a, ha⟩ := ZMod.intCast_surjective y.val
    have div := (castTest b c _ a).mp (ha ▸ y.property); obtain ⟨q, hq⟩ := div
    have eq : (a : ZMod p) = x.val :=
      (map_intCast (π k) a).symm.trans
        ((congrArg (π k) ha).trans (congrArg Subtype.val hy))
    let _quadraticResiduePrime : Fact p.Prime := ⟨hp⟩
    have non : (2 * (a : ZMod p) + b) ≠ 0 := eq ▸ simple x
    obtain ⟨t, ht⟩ :=
      ZMod.intCast_surjective (-(q : ZMod p) / (2 * (a : ZMod p) + (b : ZMod p)))
    have corr : (q + (2 * a + b) * t : ℤ) ≡ 0 [ZMOD (p : ℤ)] := by
      apply (ZMod.intCast_eq_intCast_iff _ _ _).mp; push_cast; rw [ht]; field_simp [non]
      ring
    obtain ⟨v, hv⟩ := (Int.modEq_zero_iff_dvd.mp corr)
    let d : ℤ := (p : ℤ) ^ (k + 1); let z : ℤ := a + d * t
    have root : valQ b c (z : ZMod (p ^ (k + 2))) = 0 := by
      rw [castTest]
      refine ⟨v + (p : ℤ) ^ k * t ^ 2, ?_⟩; push_cast at hq ⊢
      change valQ b c a = d * q at hq; change valQ b c (a + d * t) = _
      dsimp [valQ] at hq ⊢
      rw [show (p : ℤ) ^ (k + 2) = d * p by
      dsimp [d]; rw [pow_succ]]
      have ed : d = p * (p : ℤ) ^ k := pow_succ' ..
      linear_combination hq + d * hv + d * t ^ 2 * ed
    refine ⟨⟨(z : ZMod (p ^ (k + 2))), root⟩, Subtype.ext ?_⟩
    change π (k + 1) (z : ZMod (p ^ (k + 2))) = x.val; rw [map_intCast, ← eq]; simp [z, d]

private noncomputable def crtSol (b c : ℤ) {m n : ℕ} (h : m.Coprime n) :
    Sol b c (m * n) ≃ Sol b c m × Sol b c n := by
  let e := ZMod.chineseRemainder h
  have test (x : ZMod (m * n)) :
    valQ b c x = 0 ↔ valQ b c (e x).1 = 0 ∧ valQ b c (e x).2 = 0 := by
    rw [← map_eq_zero_iff e e.injective]; change e (x ^ 2 + b * x + c) = 0 ↔ _
    simp only [map_add, map_mul, map_pow, map_intCast]; exact Prod.ext_iff
  exact
    {
      toFun := fun x =>
        (⟨_, ((test x.val).mp x.property).1⟩, ⟨_, ((test x.val).mp x.property).2⟩),
      invFun := fun ⟨x, y⟩ =>
        ⟨e.symm (x.val, y.val),
          (test _).mpr (by rw [e.apply_symm_apply]; exact ⟨x.property, y.property⟩)⟩,
      left_inv := fun x => Subtype.ext (e.symm_apply_apply x.val),
      right_inv := fun ⟨x, y⟩ =>
        Prod.ext (Subtype.ext (congrArg Prod.fst (e.apply_symm_apply (x.val, y.val))))
          (Subtype.ext (congrArg Prod.snd (e.apply_symm_apply (x.val, y.val)))) }

private lemma primeProduct (b c : ℤ) (N : ℕ) (hN : N ≠ 0) :
    Nat.card (Sol b c N) =
      ∏ p ∈ N.primeFactors, Nat.card (Sol b c (p ^ N.factorization p)) := by
  let f : ArithmeticFunction ℕ :=
    ⟨fun n => if n = 0 then 0 else Nat.card (Sol b c n), by simp⟩
  have mult : f.IsMultiplicative := by
    constructor
    · have one : Nat.card (Sol b c 1) = 1 :=
        Nat.card_eq_one_iff_unique.mpr ⟨inferInstance, ⟨⟨0, Subsingleton.elim ..⟩⟩⟩
      simpa [f] using one
    · intro m n h
      by_cases hm : m = 0
      · subst m; simp [f]
      by_cases hn : n = 0
      · subst n; simp [f]
      simpa [f, hm, hn] using (Nat.card_congr (crtSol b c h)).trans (Nat.card_prod _ _)
  have eq :=
    mult.map_prod (fun p => p ^ N.factorization p) N.primeFactors
      (by
        intro p hp q hq ne
        exact
          ((Nat.coprime_primes (Nat.prime_of_mem_primeFactors hp)
                      (Nat.prime_of_mem_primeFactors hq)).mpr
                  ne).pow_left
              _ |>.pow_right
            _)
  rw [← Nat.prod_primeFactors_pow_factorization hN] at eq
  change (if N = 0 then 0 else _) = _ at eq
  rw [ite_eq_right_iff.mpr (fun h => (hN h).elim)] at eq
  refine eq.trans (Finset.prod_congr rfl ?_); intro p hp
  simp [f, (Nat.prime_of_mem_primeFactors hp).ne_zero]

private abbrev lin (d : ℤ) : ℤ :=
  if d % 4 = 1 then -1 else 0

private abbrev con (d : ℤ) : ℤ :=
  if d % 4 = 1 then (1 - d) / 4 else -d

private abbrev delta (d : ℤ) : ℤ :=
  if d % 4 = 1 then d else 4 * d

private lemma discrQ (d : ℤ) : (lin d) ^ 2 - 4 * con d = delta d := by
  by_cases h : d % 4 = 1 <;> simp [lin, con, delta, h]; omega

private lemma emptyCard {T : Type*} (h : T → False) : Nat.card T = 0 := by
  let _quadraticFiberEmpty : IsEmpty T := ⟨h⟩; exact Nat.card_of_isEmpty

private lemma oddPrimeBound (d : ℤ) (sf : Squarefree d) (p : ℕ) (hp : p.Prime)
    (odd : p ≠ 2) : ¬(p : ℤ) ^ 2 ∣ delta d := by
  have nd : ¬p ^ 2 ∣ d.natAbs := by
    intro h
    exact hp.not_isUnit ((Int.squarefree_natAbs.mpr sf) p (by simpa [pow_two] using h))
  intro h; have dv := Int.natAbs_dvd_natAbs.mpr h; by_cases he : d % 4 = 1
  · exact nd (by simpa [delta, he, Int.natAbs_pow] using dv)
  · have cp : p.Coprime 2 := (Nat.coprime_primes hp Nat.prime_two).mpr odd
    have cp4 : (p ^ 2).Coprime 4 := (cp.pow_left 2).pow_right 2; apply nd
    apply cp4.dvd_of_dvd_mul_left
    simpa [delta, he, Int.natAbs_pow, Int.natAbs_mul] using dv

private lemma oddLocal (d : ℤ) (sf : Squarefree d) (p : ℕ) (hp : p.Prime) (odd : p ≠ 2) :
    let b := lin d
    let c := con d
    let D := delta d
    let s := MetaMathlibExt.kroneckerSym D p
    (∀ k,
        Nat.card (Sol b c (p ^ (k + 1))) =
          if s = 1 then 2 else if s = 0 ∧ k = 0 then 1 else 0) ∧
      (s = 1 →
        ∀ k, Function.Bijective (project (dvd_pow_self p (Nat.succ_ne_zero k)) b c)) := by
  classical
  intro b c D s; let _quadraticOddPrime : Fact p.Prime := ⟨hp⟩
  have hs : s = legendreSym p D := by
    simp [s, MetaMathlibExt.kroneckerSym_prime _ _ hp, MetaMathlibExt.kroneckerAtPrime,
      odd, hp]
  have two : (2 : ZMod p) ≠ 0 := by
    intro h
    have dvd := (ZMod.natCast_eq_zero_iff 2 p).mp h
    exact odd (le_antisymm (Nat.le_of_dvd (by decide) dvd) hp.two_le)
  have disc : ((D : ℤ) : ZMod p) = (b : ZMod p) ^ 2 - 4 * (c : ZMod p) := by
    have e : D = b ^ 2 - 4 * c := (discrQ d).symm; rw [e]; push_cast; rfl
  have ident (x : ZMod p) : (2 * x + b) ^ 2 - (D : ZMod p) = 4 * valQ b c x := by
    rw [disc]; dsimp [valQ]; ring
  let E : Sol b c p ≃ { r : ZMod p // r ^ 2 = (D : ZMod p) } :=
    { toFun := fun x =>
        ⟨2 * x.val + b, by apply sub_eq_zero.mp; rw [ident, x.property, mul_zero]⟩
      invFun := fun r =>
        ⟨(r.val - b) / 2, by
          have h := ident ((r.val - b) / 2)
          rw [show 2 * ((r.val - b) / 2) + b = r.val by field_simp; ring, r.property,
            sub_self] at h
          exact
            (mul_eq_zero.mp h.symm).resolve_left
              (by rw [show (4 : ZMod p) = 2 * 2 by norm_num]; exact mul_ne_zero two two)⟩
      left_inv := fun x =>
        Subtype.ext (by change (2 * x.val + b - b) / 2 = x.val; field_simp; ring)
      right_inv := fun r =>
        Subtype.ext (by change 2 * ((r.val - b) / 2) + b = r.val; field_simp; ring) }
  by_cases dz : (D : ZMod p) = 0
  · have zero := (legendreSym.eq_zero_iff p D).mpr dz; have sz : s = 0 := hs.trans zero
    have one : Nat.card (Sol b c p) = 1 := by
      rw [Nat.card_congr E]
      apply Nat.card_eq_one_iff_exists.mpr; refine ⟨⟨0, by simp [dz]⟩, ?_⟩; intro y
      exact Subtype.ext (eq_zero_of_pow_eq_zero (y.property.trans dz))
    have bad (x : Sol b c (p ^ 2)) : False := by
      obtain ⟨u, hu⟩ := ZMod.intCast_surjective x.val
      obtain ⟨v, hv⟩ := (castTest b c _ u).mp (hu ▸ x.property); push_cast at hv
      have rad : (2 * u + b) ^ 2 - D = 4 * valQ b c u := by
        rw [show D = b ^ 2 - 4 * c from (discrQ d).symm]; dsimp [valQ]; ring
      have pd := (ZMod.intCast_zmod_eq_zero_iff_dvd D p).mp dz
      have pr : Prime (p : ℤ) := Int.prime_iff_natAbs_prime.mpr (by simpa using hp)
      have dd : (p : ℤ) ∣ (2 * u + b) ^ 2 := by
        obtain ⟨q, hq⟩ := pd
        refine ⟨q + 4 * (p : ℤ) * v, ?_⟩; linear_combination rad + hq + 4 * hv
      obtain ⟨t, ht⟩ := pr.dvd_of_dvd_pow dd; apply oddPrimeBound d sf p hp odd
      refine ⟨t ^ 2 - 4 * v, ?_⟩; change D = _
      linear_combination -rad - 4 * hv + (2 * u + b + (p : ℤ) * t) * ht
    refine ⟨?_, by simp [sz]⟩; intro k
    cases k with
    | zero => simpa [sz] using one
    | succ j =>
      simp only [sz, Int.zero_ne_one, ite_false, Nat.succ_ne_zero, and_false]
      exact
        emptyCard
          (fun x => bad (project (pow_dvd_pow p (by omega : 2 ≤ j + 1 + 1)) b c x))
  · have sn : s ≠ 0 := fun h => dz ((legendreSym.eq_zero_iff p D).mp (hs ▸ h))
    have simple : ∀ x : Sol b c p, 2 * x.val + b ≠ 0 := by
      intro x h
      have e := (E x).property; change (2 * x.val + b) ^ 2 = (D : ZMod p) at e
      rw [h] at e; exact dz (by simpa using e.symm)
    have lift (k) := simpleLift b c p hp simple k
    have counts (k : ℕ) := Nat.card_congr (Equiv.ofBijective _ (lift k))
    refine ⟨?_, fun _ => lift⟩; intro k; rw [counts, Nat.card_congr E]
    by_cases sq : IsSquare (D : ZMod p)
    · have ss : s = 1 := hs.trans ((legendreSym.eq_one_iff p dz).mpr sq)
      rw [ite_eq_left ss]; obtain ⟨r, hr⟩ := sq
      have rr : r ^ 2 = (D : ZMod p) := by simpa [pow_two] using hr.symm
      have nz : r ≠ 0 := by intro h; apply dz; rw [← rr, h]; norm_num
      apply Nat.card_eq_two_iff.mpr
      let a : { x : ZMod p // x ^ 2 = (D : ZMod p) } := ⟨r, rr⟩
      let b' : { x : ZMod p // x ^ 2 = (D : ZMod p) } := ⟨-r, by simpa using rr⟩
      refine ⟨a, b', ?_, ?_⟩
      · intro e; have ex : r = -r := congrArg Subtype.val e; apply mul_ne_zero two nz
        linear_combination ex
      · apply Set.eq_univ_of_forall; intro z
        rcases sq_eq_sq_iff_eq_or_eq_neg.mp (z.property.trans rr.symm) with h | h
        · exact Or.inl (Subtype.ext h)
        · exact Or.inr (Set.mem_singleton_iff.mpr (Subtype.ext h))
    · have ns : s ≠ 1 := fun h => sq ((legendreSym.eq_one_iff p dz).mp (hs ▸ h))
      rw [ite_eq_right ns, ite_eq_right (fun h => sn h.1)]
      exact emptyCard (fun x => sq ⟨x.val, by simpa [pow_two] using x.property.symm⟩)

private lemma dyadicLocal (d : ℤ) (sf : Squarefree d) :
    let b := lin d
    let c := con d
    let s := MetaMathlibExt.kroneckerSym (delta d) 2
    (∀ k,
        Nat.card (Sol b c (2 ^ (k + 1))) =
          if s = 1 then 2 else if s = 0 ∧ k = 0 then 1 else 0) ∧
      (s = 1 →
        ∀ k, Function.Bijective (project (dvd_pow_self 2 (Nat.succ_ne_zero k)) b c)) := by
  classical
  intro b c s
  have sq2 (x : ZMod 2) : x ^ 2 = x := by revert x; decide +kernel
  by_cases h : d % 4 = 1
  · have be : b = -1 := by simp [b, lin, h]
    have ce : c = (1 - d) / 4 := by simp [c, con, h]
    have sg : s = if d % 8 = 1 then 1 else -1 := by
      dsimp [s]; rw [MetaMathlibExt.kroneckerSym_two]; dsimp [delta]; rw [ite_eq_left h]
      unfold MetaMathlibExt.kroneckerAtTwo; have h2 : d % 2 ≠ 0 := by omega
      have h7 : d % 8 ≠ 7 := by omega
      simp [h2, h7]
    have eq (x : ZMod 2) : valQ b c x = (c : ZMod 2) := by
      rw [show b = -1 from be]
      exact
        (by decide +kernel : ∀ x z : ZMod 2, x ^ 2 + ((-1 : ℤ) : ZMod 2) * x + z = z) x _
    have simple (x : Sol b c 2) : 2 * x.val + b ≠ 0 := by
      have e : (b : ZMod 2) = ((-1 : ℤ) : ZMod 2) := congrArg _ be
      rw [e]
      exact (by decide +kernel : ∀ t : ZMod 2, 2 * t + ((-1 : ℤ) : ZMod 2) ≠ 0) x.val
    have lift (k) := simpleLift b c 2 Nat.prime_two simple k
    refine ⟨?_, fun _ => lift⟩; intro k
    rw [Nat.card_congr (Equiv.ofBijective _ (lift k))]
    by_cases h8 : d % 8 = 1
    · have e : s = 1 := by simpa [h8] using sg
      rw [ite_eq_left e]
      have c0 : (c : ZMod 2) = 0 := by
        rw [ZMod.intCast_zmod_eq_zero_iff_dvd, ce]
        exact ⟨(1 - d) / 8, by omega⟩
      let E : Sol b c 2 ≃ ZMod 2 :=
        { toFun := Subtype.val, invFun := fun x => ⟨x, (eq x).trans c0⟩,
          left_inv := fun _ => rfl, right_inv := fun _ => rfl }
      exact (Nat.card_congr E).trans (Nat.card_zmod 2)
    · have e : s = -1 := by simpa [h8] using sg
      have c0 : (c : ZMod 2) ≠ 0 := by
        rw [Ne, ZMod.intCast_zmod_eq_zero_iff_dvd, ce]
        omega
      have n1 : s ≠ 1 := by omega
      have n0 : s ≠ 0 := by omega
      rw [ite_eq_right n1, ite_eq_right (fun hc => n0 hc.1)]
      exact emptyCard (fun x : Sol b c 2 => c0 ((eq x.val).symm.trans x.property))
  · have be : b = 0 := by simp [b, lin, h]
    have ce : c = -d := by simp [c, con, h]
    have sz : s = 0 := by
      simp [s, delta, h, MetaMathlibExt.kroneckerSym_two, MetaMathlibExt.kroneckerAtTwo,
        show 4 * d % 2 = 0 by omega]
    have one : Nat.card (Sol b c 2) = 1 := by
      apply Nat.card_eq_one_iff_exists.mpr
      have root (x : ZMod 2) : valQ b c x = 0 ↔ x = (d : ZMod 2) := by
        dsimp [valQ]
        rw [be, ce, Int.cast_zero, zero_mul, add_zero, Int.cast_neg, ← sub_eq_add_neg,
          sq2, sub_eq_zero]
      exact ⟨⟨_, (root _).mpr rfl⟩, fun x => Subtype.ext ((root _).mp x.property)⟩
    have nz : d % 4 ≠ 0 := by
      intro hz
      exact
        (by decide : ¬IsUnit (2 : ℤ))
          (sf 2 ((show (4 : ℤ) ∣ d from Int.dvd_of_emod_eq_zero hz)))
    have bad (x : Sol b c (2 ^ 2)) : False := by
      obtain ⟨a, ha⟩ := ZMod.intCast_surjective x.val
      obtain ⟨v, hdiv⟩ := (castTest b c _ a).mp (ha ▸ x.property)
      have hv : a ^ 2 + -d = 4 * v := by simpa [valQ, be, ce] using hdiv
      have ee : a = 2 * (a / 2) ∨ a = 2 * (a / 2) + 1 := by omega
      rcases ee with e | e
      · have ex : d = 4 * ((a / 2) ^ 2 - v) := by
          linear_combination (a + 2 * (a / 2)) * e - hv
        omega
      · have ex : d = 4 * ((a / 2) ^ 2 + a / 2 - v) + 1 := by
          linear_combination (a + (2 * (a / 2) + 1)) * e - hv
        omega
    refine ⟨?_, by simp [sz]⟩; intro k
    cases k with
    | zero => simpa [sz] using one
    | succ j =>
      simp only [sz, Int.zero_ne_one, ite_false, Nat.succ_ne_zero, and_false]
      exact
        emptyCard
          (fun x => bad (project (pow_dvd_pow 2 (by omega : 2 ≤ j + 1 + 1)) b c x))

private lemma allPrimes (d : ℤ) (sf : Squarefree d) (p : ℕ) (hp : p.Prime) :
    let b := lin d
    let c := con d
    let s := MetaMathlibExt.kroneckerSym (delta d) p
    (∀ k,
        Nat.card (Sol b c (p ^ (k + 1))) =
          if s = 1 then 2 else if s = 0 ∧ k = 0 then 1 else 0) ∧
      (s = 1 →
        ∀ k, Function.Bijective (project (dvd_pow_self p (Nat.succ_ne_zero k)) b c)) := by
  by_cases he : p = 2
  · subst p; exact dyadicLocal d sf
  · exact oddLocal d sf p hp he

private lemma overall (d : ℤ) (sf : Squarefree d) {n : ℕ} (hn : n ≠ 0) :
    let χ := MetaMathlibExt.kroneckerSym (delta d)
    Nat.card (Sol (lin d) (con d) n) =
      if ∀ p ∈ n.primeFactors, χ p = 1 ∨ χ p = 0 ∧ n.factorization p = 1 then
        2 ^ (n.primeFactors.filter fun p => χ p = 1).card
      else 0 := by
  classical
  intro χ
  rw [primeProduct _ _ _ hn]
  have localCount (p) (hp : p ∈ n.primeFactors) :
    Nat.card (Sol (lin d) (con d) (p ^ n.factorization p)) =
      if χ p = 1 then 2 else if χ p = 0 ∧ n.factorization p = 1 then 1 else 0 := by
    have pos : n.factorization p ≠ 0 :=
      Finsupp.mem_support_iff.mp ((Nat.support_factorization n).symm ▸ hp)
    obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero pos
    rw [hk]
    simpa only [Nat.succ_inj] using
      (allPrimes d sf p (Nat.prime_of_mem_primeFactors hp)).1 k
  split_ifs with h
  · calc
      _ = ∏ p ∈ n.primeFactors, if χ p = 1 then (2 : ℕ) else 1 := by
        apply Finset.prod_congr rfl; intro p hp; rw [localCount p hp]
        rcases h p hp with h | h <;> simp [h]
      _ = _ := by rw [Finset.prod_ite]; simp
  · push Not at h; obtain ⟨p, hp, hbad⟩ := h; apply Finset.prod_eq_zero hp
    rw [localCount p hp]; simp_all

private lemma presentation {K : Type*} [Field K] [NumberField K] (rank : finrank ℚ K = 2)
    (d : ℤ) (sf : Squarefree d) (ne : d ≠ 1) (θ : K) (ht : θ ^ 2 = d) :
    ∃ ω : 𝓞 K,
      (ω : K) = (if d % 4 = 1 then (1 + θ) / 2 else θ) ∧
        Algebra.adjoin ℤ { ω } = ⊤ ∧
          ∀ N : ℕ, ∃ E : (𝓞 K →+* ZMod N) ≃ Sol (lin d) (con d) N, ∀ f, (E f).val = f ω := by
  classical
  let w : K := if d % 4 = 1 then (1 + θ) / 2 else θ
  have desc := mem_integralClosure_iff_of_sq_eq rank ht sf ne
  have wi : w ∈ integralClosure ℤ K := (desc w).mpr ⟨0, 1, by simp [w]⟩
  let ω : 𝓞 K := ⟨w, wi⟩
  have gen : Algebra.adjoin ℤ { ω } = ⊤ := by
    apply Algebra.eq_top_iff.mpr; intro x; obtain ⟨i, j, he⟩ := (desc x.val).mp x.property
    have eq : x = i + j * ω :=
      RingOfIntegers.ext
        (by
          change (algebraMap (𝓞 K) K) x = (algebraMap (𝓞 K) K) _
          rw [map_add, map_mul, map_intCast, map_intCast]; exact he)
    rw [eq]
    exact
      Subalgebra.add_mem _ (Subalgebra.intCast_mem _ i)
        (Subalgebra.mul_mem _ (Subalgebra.intCast_mem _ j)
          (Algebra.self_mem_adjoin_singleton ℤ ω))
  let q := (X ^ 2 + C (lin d) * X + C (con d) : ℤ[X])
  have root : aeval ω q = 0 := by
    apply RingOfIntegers.ext
    change ((aeval ω q : 𝓞 K) : K) = 0
    simp only [q, map_add, map_pow, map_mul, aeval_X, aeval_C]
    change w ^ 2 + (lin d : ℤ) * w + (con d : ℤ) = 0
    by_cases e : d % 4 = 1
    · have hh : 4 * ((1 - d) / 4) = 1 - d := by omega
      have cast : (4 : K) * (((1 - d) / 4 : ℤ) : K) = 1 - (d : K) := by exact_mod_cast hh
      simp [lin, con, w, e]; linear_combination (1 / 4 : K) * ht + (1 / 4 : K) * cast
    · simp [lin, con, w, e, ht]
  have mon : q.Monic := by dsimp [q]; monicity!
  have int : IsIntegral ℤ ω := ⟨q, mon, root⟩
  let pb := PowerBasis.ofAdjoinEqTop' int gen
  have g : pb.gen = ω := PowerBasis.ofAdjoinEqTop'_gen ..
  have dg : (minpoly ℤ pb.gen).natDegree = 2 :=
    pb.natDegree_minpoly.trans
      (pb.finrank.symm.trans ((RingOfIntegers.rank K).trans rank))
  have min : minpoly ℤ pb.gen = q := by
    rw [g] at dg ⊢; apply Eq.symm
    apply
      eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic int) mon
        (minpoly.isIntegrallyClosed_dvd int root)
    rw [dg]; dsimp [q]; compute_degree!
  refine ⟨ω, rfl, gen, ?_⟩; intro N
  let e : { x : ZMod N // aeval x (minpoly ℤ pb.gen) = 0 } ≃ Sol (lin d) (con d) N :=
    Equiv.subtypeEquivRight fun x => by
      rw [min]
      simp only [q, map_add, map_pow, map_mul, aeval_X, aeval_C]; rfl
  exact
    ⟨((RingHom.equivIntAlgHom _ _).trans pb.liftEquiv).trans e, fun f => by
      change f pb.gen = f ω; rw [g]⟩

open Classical in
/-- **Counting maps from quadratic integers to residue rings.**
A homomorphism is determined by the image of the integral generator, which can be any root
of its quadratic equation. A split prime gives two choices and each lifts uniquely to every
positive power of that same prime. An inert prime gives none. A ramified prime gives one choice
modulo the prime and none modulo its square. These rules include two: odd discriminants congruent to
one or five modulo eight give the split or inert case, respectively, and even discriminants ramify.
For a positive modulus the count is zero if an inert prime or a ramified prime square divides it.
Otherwise it is two to the number of distinct split prime divisors, including one map for modulus
one.

Source: J. S. Milne, [*Algebraic Number Theory*](https://www.jmilne.org/math/CourseNotes/ANT.pdf),
v3.08, Example 3.44, pp. 63–64, with the integral basis in Example 2.41, p. 39. The counts
and lifting statements for arbitrary moduli are derived here. -/
public theorem quadratic_integer_ring_homomorphism_counts_modulo_every_integer {K : Type*}
    [Field K] [NumberField K] (rank : finrank ℚ K = 2) (d : ℤ) (sf : Squarefree d)
    (ne : d ≠ 1) (θ : K) (ht : θ ^ 2 = d) :
    let b : ℤ := if d % 4 = 1 then -1 else 0
    let c : ℤ := if d % 4 = 1 then (1 - d) / 4 else -d
    let χ := MetaMathlibExt.kroneckerSym (discr K)
    ∃ ω : 𝓞 K,
      (ω : K) = (if d % 4 = 1 then (1 + θ) / 2 else θ) ∧
        Algebra.adjoin ℤ { ω } = ⊤ ∧
          (∀ N : ℕ,
              ∃ E : (𝓞 K →+* ZMod N) ≃ { x : ZMod N // x ^ 2 + b * x + c = 0 },
                ∀ f, (E f).val = f ω) ∧
            (∀ p : ℕ,
                p.Prime →
                  χ p = 1 →
                    ∀ k : ℕ,
                      Function.Bijective
                        (fun f : 𝓞 K →+* ZMod (p ^ (k + 1)) =>
                          (ZMod.castHom (dvd_pow_self p (Nat.succ_ne_zero k))
                                (ZMod p)).comp
                            f)) ∧
              ∀ n : ℕ,
                0 < n →
                  Nat.card (𝓞 K →+* ZMod n) =
                    if
                        ∀ p ∈ n.primeFactors,
                          χ p = 1 ∨ χ p = 0 ∧ n.factorization p = 1 then
                      2 ^ (n.primeFactors.filter fun p => χ p = 1).card
                    else 0 := by
  classical
  intro b c χ
  have disc : discr K = delta d := discr_eq_of_sq_eq rank ht sf ne
  obtain ⟨ω, hw, gen, pres⟩ := presentation rank d sf ne θ ht
  choose E he using pres
  refine ⟨ω, hw, gen, fun N => ⟨E N, he N⟩, ?_, ?_⟩
  · intro p hp split k
    have sp : MetaMathlibExt.kroneckerSym (delta d) p = 1 := by rw [← disc]; exact split
    let map := project (dvd_pow_self p (Nat.succ_ne_zero k)) b c
    have bij : Function.Bijective map := (allPrimes d sf p hp).2 sp k
    have eq (f : 𝓞 K →+* ZMod (p ^ (k + 1))) :
      (E p).symm (map (E _ f)) =
        (ZMod.castHom (dvd_pow_self p (Nat.succ_ne_zero k)) (ZMod p)).comp f := by
      apply (E p).injective; rw [Equiv.apply_symm_apply]; apply Subtype.ext; rw [he]
      change ZMod.castHom _ (ZMod p) (E _ f).val = _; rw [he]; rfl
    exact (funext eq) ▸ ((E p).symm.bijective.comp (bij.comp (E _).bijective))
  · intro n hn; rw [Nat.card_congr (E n)]; simpa only [χ, disc] using overall d sf hn.ne'


end NumberField
