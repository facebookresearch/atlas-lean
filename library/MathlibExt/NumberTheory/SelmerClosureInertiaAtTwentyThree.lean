/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.RamificationInertia.Galois
public import Mathlib.NumberTheory.NumberField.Ideal.KummerDedekind
public import Mathlib.FieldTheory.PolynomialGaloisGroup
import Mathlib.Algebra.Polynomial.SpecificDegree
import Mathlib.Algebra.Polynomial.Eval.Irreducible
import Mathlib.Tactic

/-!
# Inertia in the splitting field of the Selmer cubic

The differences of the three roots give an integral square root of minus twenty-three.
At a prime above twenty-three the root with residue three is unique. Its stabilizer bounds
the decomposition group from above, whereas the square root bounds inertia from below.
-/

namespace MetaMathlibExt
open NumberField Polynomial Ideal Module
open scoped Pointwise
noncomputable section
private def rootPerm {F : Type*} [Field F] [Algebra ℚ F] (r : Fin 3 → F)
    (inj : Function.Injective r) (stable : ∀ (σ : Gal(F/ℚ)) i, ∃ j, r j = σ (r i)) :
    Gal(F/ℚ) →* Equiv.Perm (Fin 3) := by
  let idx (σ : Gal(F/ℚ)) i := (stable σ i).choose
  have E (σ i) : r (idx σ i) = σ (r i) := (stable σ i).choose_spec
  exact { toFun := fun σ ↦ {
            toFun := idx σ, invFun := idx σ⁻¹
            left_inv := fun i ↦ inj (by rw [E, E]; exact σ.symm_apply_apply _)
            right_inv := fun i ↦ inj (by rw [E, E]; exact σ.apply_symm_apply _) }
          map_one' := Equiv.ext fun i ↦ inj (E 1 i)
          map_mul' := fun a b ↦ Equiv.ext fun i ↦ inj (by
            change r (idx (a * b) i) = r (idx a (idx b i)); rw [E, E, E]; rfl) }

private lemma rootPerm_apply {F : Type*} [Field F] [Algebra ℚ F] (r : Fin 3 → F) (inj) (stable)
    (σ : Gal(F/ℚ)) (i) : r (rootPerm r inj stable σ i) = σ (r i) := (stable σ i).choose_spec

private lemma fullAction {F : Type*} [Field F] [NumberField F] [IsGalois ℚ F] (r : Fin 3 → F)
    (inj : Function.Injective r) (stable : ∀ (σ : Gal(F/ℚ)) i, ∃ j, r j = σ (r i))
    (gen : Algebra.adjoin ℚ (Set.range r) = ⊤) (tw : 2 ∣ finrank ℚ F) (th : 3 ∣ finrank ℚ F) :
    ∃ ρ : Gal(F/ℚ) ≃* Equiv.Perm (Fin 3), ∀ σ i, r (ρ σ i) = σ (r i) := by
  classical
  let f := rootPerm r inj stable
  have faithful : Function.Injective f := by
    intro a b h; apply AlgEquiv.coe_toAlgHom_injective
    apply AlgHom.ext_of_adjoin_eq_top gen; rintro _ ⟨i, rfl⟩
    exact (rootPerm_apply r inj stable a i).symm.trans ((congrArg (fun u : Equiv.Perm
      (Fin 3) ↦ r (u i)) h).trans (rootPerm_apply r inj stable b i))
  have bound := Nat.card_le_card_of_injective f faithful
  have size : Nat.card (Equiv.Perm (Fin 3)) = 6 := by rw [Nat.card_eq_fintype_card]; decide
  rw [size, IsGalois.card_aut_eq_finrank] at bound
  have six := (show Nat.Coprime 2 3 by decide).mul_dvd_of_dvd_of_dvd tw th
  have pos := Module.finrank_pos (R:=ℚ) (M:=F)
  have card : Nat.card Gal(F/ℚ) = Nat.card (Equiv.Perm (Fin 3)) := by
    rw [size, IsGalois.card_aut_eq_finrank]; omega
  have card' : Fintype.card Gal(F/ℚ) = Fintype.card (Equiv.Perm (Fin 3)) := by
    simpa only [Nat.card_eq_fintype_card] using card
  let ρ := MulEquiv.ofBijective f ((Fintype.bijective_iff_injective_and_card _).2 ⟨faithful, card'⟩)
  exact ⟨ρ, rootPerm_apply r inj stable⟩

private lemma two_dvd {F : Type*} [Field F] [NumberField F] (x : F) (n : ℕ) (hn : 0 < n)
    (hx : x ^ 2 = -(n : F)) : 2 ∣ finrank ℚ F := by
  let g : ℚ[X] := X ^ 2 + C (n : ℚ)
  have d : g.natDegree = 2 := by dsimp [g]; compute_degree!
  have irr : Irreducible g := irreducible_of_degree_le_three_of_not_isRoot (by simp [d])
    (fun y ↦ by simp only [IsRoot, g, eval_add, eval_pow, eval_X, eval_C]; positivity)
  have v : aeval x g = 0 := by simp [g, hx]
  have min := minpoly.eq_of_irreducible_of_monic irr v (show g.Monic by dsimp [g]; monicity!)
  rw [←d, min]; exact minpoly.degree_dvd (Algebra.IsIntegral.isIntegral x)

private instance selmerTwentyThreePrime : Fact (Nat.Prime 23) := ⟨by decide⟩

/-- **Galois group of a depressed cubic with odd coefficients.** Let $K$ be a Galois number field
and let $p, q$ be odd integers with $4p^3 + 27q^2 > 0$. Suppose the algebraic integers
$r_0, r_1, r_2$ of $K$ satisfy $r_0 + r_1 + r_2 = 0$, $r_0 r_1 + r_0 r_2 + r_1 r_2 = p$ and
$r_0 r_1 r_2 = -q$, so that they are the roots of $X^3 + pX + q$, and that they generate $K$ over
$\mathbb{Q}$. Then some isomorphism $\rho$ from the Galois group of $K$ over $\mathbb{Q}$ onto the
group of permutations of $\{0, 1, 2\}$ satisfies $r_{\rho(\sigma)(i)} = \sigma(r_i)$ for every
automorphism $\sigma$ and every index $i$. -/
public theorem exists_mulEquiv_perm_of_cubic_roots {K : Type*} [Field K] [NumberField K]
    [IsGalois ℚ K] {p q : ℤ} (hp : Odd p) (hq : Odd q) (hd : 0 < 4 * p ^ 3 + 27 * q ^ 2)
    (r : Fin 3 → 𝓞 K) (su : r 0 + r 1 + r 2 = 0) (pa : r 0 * r 1 + r 0 * r 2 + r 1 * r 2 = p)
    (pr : r 0 * r 1 * r 2 = -q) (gen : Algebra.adjoin ℚ (Set.range (fun i ↦ (r i : K))) = ⊤) :
    ∃ ρ : Gal(K/ℚ) ≃* Equiv.Perm (Fin 3), ∀ σ i, r (ρ σ i) = σ • r i := by
  let v (i : Fin 3) := (r i : K)
  have s : v 0 + v 1 + v 2 = 0 := congrArg Subtype.val su
  have a : v 0 * v 1 + v 0 * v 2 + v 1 * v 2 = p := by exact_mod_cast congrArg Subtype.val pa
  have b : v 0 * v 1 * v 2 = -q := by exact_mod_cast congrArg Subtype.val pr
  obtain ⟨n, hn⟩ : ∃ n : ℕ, (n : ℤ) = 4 * p ^ 3 + 27 * q ^ 2 := ⟨_, Int.toNat_of_nonneg hd.le⟩
  have npos : 0 < n := by omega
  let Δ := (v 0 - v 1) * (v 0 - v 2) * (v 1 - v 2)
  have disc : Δ ^ 2 = -(n : K) := by
    have hnK : (n : K) = 4 * (p : K) ^ 3 + 27 * (q : K) ^ 2 := by exact_mod_cast hn
    calc _ = (v 0 + v 1 + v 2) ^ 2 * (v 0 * v 1 + v 0 * v 2 + v 1 * v 2) ^ 2 -
               4 * (v 0 * v 1 + v 0 * v 2 + v 1 * v 2) ^ 3 - 4 * (v 0 + v 1 + v 2) ^ 3 * (v 0
                 * v 1 * v 2) -
               27 * (v 0 * v 1 * v 2) ^ 2 + 18 * (v 0 + v 1 + v 2) * (v 0 * v 1 + v 0 * v 2
                 + v 1 * v 2) * (v 0 * v 1 * v 2) := by dsimp [Δ]; ring
         _ = _ := by rw [s, a, b, hnK]; ring
  have dif : Δ ≠ 0 := by
    intro e; rw [e] at disc
    exact npos.ne' (by exact_mod_cast (by linear_combination disc : (n : K) = 0))
  have inj : Function.Injective v := by
    intro i j he
    fin_cases i <;> fin_cases j <;> first | rfl | (exfalso; apply dif; dsimp [Δ]; simp_all)
  have eq (x : K) : x ^ 3 + p * x + q = (x - v 0) * (x - v 1) * (x - v 2) := by
    linear_combination x ^ 2 * s - x * a + b
  have root (i) : v i ^ 3 + p * v i + q = 0 := by rw [eq]; fin_cases i <;> simp
  have stable (σ : Gal(K/ℚ)) (i) : ∃ j, v j = σ (v i) := by
    have h := congrArg σ (root i)
    simp only [map_add, map_mul, map_pow, map_intCast, map_zero] at h; rw [eq] at h
    rcases mul_eq_zero.mp h with h|h
    · rcases mul_eq_zero.mp h with h|h; exacts [⟨0, (sub_eq_zero.mp h).symm⟩, ⟨1,
      (sub_eq_zero.mp h).symm⟩]
    · exact ⟨2, (sub_eq_zero.mp h).symm⟩
  let g : ℤ[X] := X ^ 3 + C p * X + C q
  have mon : g.Monic := by dsimp [g]; monicity!
  have odd (m : ℤ) (hm : Odd m) : Int.castRingHom (ZMod 2) m = 1 := by
    rw [eq_intCast]; obtain ⟨k, rfl⟩ := hm; push_cast; simp [show (2 : ZMod 2) = 0 by decide]
  have modIrr : Irreducible (g.map (Int.castRingHom (ZMod 2))) := by
    have e : g.map (Int.castRingHom (ZMod 2)) = X ^ 3 + X + 1 := by
      simp only [g, Polynomial.map_add, Polynomial.map_pow, Polynomial.map_mul, Polynomial.map_X,
        Polynomial.map_C, odd p hp, odd q hq, map_one, one_mul]
    rw [e]
    exact irreducible_of_degree_le_three_of_not_isRoot
      (by have d : (X ^ 3 + X + 1 : (ZMod 2)[X]).natDegree = 3 := by compute_degree!
          simp [d]) (by intro t; simpa [IsRoot] using (by decide : ∀ x : ZMod 2,
            x ^ 3 + x + 1 ≠ 0) t)
  have ratIrr : Irreducible (g.map (Int.castRingHom ℚ)) :=
    (Polynomial.IsPrimitive.Int.irreducible_iff_irreducible_map_cast mon.isPrimitive).mp
      (mon.irreducible_of_irreducible_map (Int.castRingHom (ZMod 2)) _ modIrr)
  have van : aeval (v 0) (g.map (Int.castRingHom ℚ)) = 0 := by
    rw [← algebraMap_int_eq, aeval_map_algebraMap]; simpa [g] using root 0
  have m := minpoly.eq_of_irreducible_of_monic ratIrr van (mon.map _)
  have deg : (g.map (Int.castRingHom ℚ)).natDegree = 3 := by
    rw [mon.natDegree_map]; dsimp [g]; compute_degree!
  have th : 3 ∣ finrank ℚ K := by
    rw [←deg, m]; exact minpoly.degree_dvd (Algebra.IsIntegral.isIntegral _)
  obtain ⟨ρ, H⟩ := fullAction v inj stable gen (two_dvd Δ n npos disc) th
  exact ⟨ρ, fun σ i ↦ RingOfIntegers.ext (H σ i)⟩

private lemma selmer_fiber {K : Type*} [Field K] [NumberField K] (r : Fin 3 → 𝓞 K)
    (su : r 0 + r 1 + r 2 = 0) (pa : r 0 * r 1 + r 0 * r 2 + r 1 * r 2 = -1) (pr : r 0 * r 1
      * r 2 = 1)
    (P : Ideal (𝓞 K)) [P.IsPrime] [P.LiesOver (span {(23 : ℤ)})] :
    (∃! i, r i - 3 ∈ P) ∧ (∀ j, r j - 3 ∈ P ∨ r j - 10 ∈ P) ∧ 2 ≤ P.ramificationIdx ℤ := by
  classical
  let F := 𝓞 K ⧸ P
  have h23 : (23 : 𝓞 K) ∈ P := by
    have h := (Ideal.mem_of_liesOver P (span {(23 : ℤ)}) (23 : ℤ)).mp
      (Ideal.mem_span_singleton_self (23 : ℤ)); simpa using h
  have char : CharP F 23 := (CharP.charP_iff_prime_eq_zero (by decide : Nat.Prime 23)).mpr
    (by
      change (23:F) = 0
      exact (map_ofNat (Ideal.Quotient.mk P) 23).symm.trans
        (Ideal.Quotient.eq_zero_iff_mem.mpr h23))
  let w i := Ideal.Quotient.mk P (r i)
  have eq (x : 𝓞 K) : x ^ 3 - x - 1 = (x - r 0) * (x - r 1) * (x - r 2) := by
    linear_combination x ^ 2 * su - x * pa + pr
  have choices (j) : w j = 3 ∨ w j = 10 := by
    have rr : (r j) ^ 3 - r j - 1 = 0 := by rw [eq]; fin_cases j <;> simp
    have h := congrArg (Ideal.Quotient.mk P) rr
    simp only [map_sub, map_pow, map_one, map_zero] at h
    have q : (w j - 10) ^ 2 * (w j - 3) = 0 := by
      linear_combination h + (-(w j) ^ 2 + 7 * w j - 13) * (CharP.cast_eq_zero F 23)
    rcases mul_eq_zero.mp q with e|e
    · exact Or.inr (sub_eq_zero.mp ((pow_eq_zero_iff (by decide : 2 ≠ 0)).mp e))
    · exact Or.inl (sub_eq_zero.mp e)
  have charNe : (3:F) ≠ 10 := by
    intro e; have z : (7:F) = 0 := by linear_combination - e
    exact (by decide : ¬23 ∣ 7) ((CharP.cast_eq_zero_iff F 23 7).mp z)
  let b (i) := decide (w i = 3)
  let lift (i) : ZMod 23 := if b i then 3 else 10
  let map := ZMod.castHom (show 23 ∣ 23 from dvd_rfl) F
  have image (i) : map (lift i) = w i := by
    rcases choices i with e|e <;> simp only [lift, b, e, decide_true, ite_true, charNe.symm,
      decide_false, ite_false, Bool.false_eq_true] <;> norm_num only [map_ofNat]
  have sum : lift 0 + lift 1 + lift 2 = 0 := by
    apply map.injective; simp only [map_add,image,map_zero]; exact congrArg (Ideal.Quotient.mk P) su
  have pick := (by decide +kernel : ∀ B : Fin 3 → Bool,
    ((if B 0 then 3 else 10) + (if B 1 then 3 else 10) + (if B 2 then 3 else 10):ZMod 23) = 0
      → (B 0 = true ∧ B 1 = false ∧ B 2 = false) ∨ (B 1 = true ∧ B 0 = false ∧ B 2 = false) ∨
        (B 2 = true ∧ B 0 = false ∧ B 1 = false)) b sum
  have single : ∃! i, b i = true := by
    rcases pick with ⟨a, d, e⟩|⟨a, d, e⟩|⟨a, d, e⟩
    · exact ⟨0, a, by intro i h; fin_cases i <;> simp_all⟩
    · exact ⟨1, a, by intro i h; fin_cases i <;> simp_all⟩
    · exact ⟨2, a, by intro i h; fin_cases i <;> simp_all⟩
  have mem3 (i) : r i - 3 ∈ P ↔ w i = 3 := by
    rw [←Ideal.Quotient.eq_zero_iff_mem, map_sub, map_ofNat, sub_eq_zero]
  have mem10 (i) : r i - 10 ∈ P ↔ w i = 10 := by
    rw [←Ideal.Quotient.eq_zero_iff_mem, map_sub, map_ofNat, sub_eq_zero]
  refine ⟨by simpa only [mem3, b, decide_eq_true_eq] using single, fun j ↦ (choices j).imp
    (mem3 j).mpr (mem10 j).mpr, ?_⟩
  let d := (r 0 - r 1) * (r 0 - r 2) * (r 1 - r 2)
  have disc : d ^ 2 = -(23 : 𝓞 K) := by
    calc _ = (r 0 + r 1 + r 2) ^ 2 * (r 0 * r 1 + r 0 * r 2 + r 1 * r 2) ^ 2 -
               4 * (r 0 * r 1 + r 0 * r 2 + r 1 * r 2) ^ 3 - 4 * (r 0 + r 1 + r 2) ^ 3 * (r 0
                 * r 1 * r 2) -
               27 * (r 0 * r 1 * r 2) ^ 2 + 18 * (r 0 + r 1 + r 2) * (r 0 * r 1 + r 0 * r 2
                 + r 1 * r 2) * (r 0 * r 1 * r 2) := by dsimp [d]; ring
         _ = _ := by rw [su, pa, pr]; norm_num
  have dm : d ∈ P := ‹P.IsPrime›.mem_of_pow_mem 2 (disc ▸ P.neg_mem h23)
  let p : Ideal ℤ := span {(23 : ℤ)}
  have eqmap : p.map (algebraMap ℤ (𝓞 K)) = span {(23 : 𝓞 K)} := by
    simp [p, Ideal.map_span, Set.image_singleton]
  have h0 : p.map (algebraMap ℤ (𝓞 K)) ≠ ⊥ := by rw [eqmap]; simp
  have p0 : P ≠ ⊥ := by rintro h; rw [h, Ideal.mem_bot] at h23; norm_num at h23
  have pp := Ideal.prime_of_isPrime p0 ‹P.IsPrime›
  rw [Ideal.IsDedekindDomain.ramificationIdx_eq_multiplicity p P h0]
  apply (pp.finiteMultiplicity_iff_ne_zero.mpr h0).le_multiplicity_of_pow_dvd
  rw [Ideal.dvd_iff_le, eqmap, span_singleton_le_iff_mem]
  simpa only [disc, neg_neg] using (P ^ 2).neg_mem (Ideal.pow_mem_pow dm 2)

private lemma smallStabilizer (i : Fin 3) : Fintype.card {τ : Equiv.Perm (Fin 3) // τ i = i}
  = 2 := by
  fin_cases i <;> decide
private lemma notNormal (i : Fin 3) : ∃ σ τ : Equiv.Perm (Fin 3), τ i = i ∧ (σ * τ
  * σ⁻¹) i ≠ i := by
  fin_cases i <;> decide

/-- **Each inertia group above twenty-three equals its decomposition group and is the stabilizer
of one root.**
For the splitting field of $X^3-X-1$, each prime singles out the root with residue $3$;
the two remaining roots both reduce to $10$. Its decomposition and inertia groups coincide
with the stabilizer of the singled-out root. Each is nonnormal and the residue degree is one.

Source: posed as an exercise in William Stein, *Algebraic Number Theory, a Computational
Approach*, November 14, 2012, Exercise 38(c,d), p. 207, with §§9.3–9.4, pp. 104–107,
<https://wstein.org/books/ant/ant.pdf#page=207>. The field, prime and solution are derived
here. -/
public theorem selmer_closure_inertia_at_twenty_three {K : Type*} [Field K] [NumberField K]
    [IsGalois ℚ K] (r : Fin 3 → 𝓞 K) (su : r 0 + r 1 + r 2 = 0)
    (pa : r 0 * r 1 + r 0 * r 2 + r 1 * r 2 = -1) (pr : r 0 * r 1 * r 2 = 1)
    (gen : Algebra.adjoin ℚ (Set.range (fun i ↦ (r i : K))) = ⊤) :
    ∃ ρ : Gal(K/ℚ) ≃* Equiv.Perm (Fin 3), (∀ σ i, r (ρ σ i) = σ • r i) ∧
      ((span {(23 : ℤ)}).primesOver (𝓞 K)).ncard = 3 ∧
      ∀ P : (span {(23 : ℤ)}).primesOver (𝓞 K), ∃ i : Fin 3,
        (∀ j, r j - 3 ∈ P.val ↔ j = i) ∧ (∀ j, j ≠ i → r j - 10 ∈ P.val) ∧
        P.val.ramificationIdx ℤ = 2 ∧ P.val.inertiaDeg ℤ = 1 ∧
        P.val.inertia Gal(K/ℚ) = MulAction.stabilizer Gal(K/ℚ) P.val ∧
        (∀ σ : Gal(K/ℚ), σ ∈ MulAction.stabilizer Gal(K/ℚ) P.val ↔ ρ σ i = i) ∧
        ¬(P.val.inertia Gal(K/ℚ)).Normal := by
  classical
  obtain ⟨ρ, hρ⟩ := exists_mulEquiv_perm_of_cubic_roots (p := -1) (q := -1) (by decide) (by decide)
    (by norm_num) r su (by simpa using pa) (by simpa using pr) gen
  let p : Ideal ℤ := span {(23 : ℤ)}
  have pmax : p.IsMaximal := Int.ideal_span_isMaximal_of_prime 23
  have Gsize : Nat.card Gal(K/ℚ) = 6 :=
    (Nat.card_congr ρ.toEquiv).trans (by rw [Nat.card_eq_fintype_card]; decide)
  suffices each : ∀ V : p.primesOver (𝓞 K), (p.primesOver (𝓞 K)).ncard = 3 ∧ ∃ i : Fin 3,
        (∀ j, r j - 3 ∈ V.val ↔ j = i) ∧ (∀ j, j ≠ i → r j - 10 ∈ V.val) ∧
        V.val.ramificationIdx ℤ = 2 ∧ V.val.inertiaDeg ℤ = 1 ∧
        V.val.inertia Gal(K/ℚ) = MulAction.stabilizer Gal(K/ℚ) V.val ∧
        (∀ σ : Gal(K/ℚ), σ ∈ MulAction.stabilizer Gal(K/ℚ) V.val ↔ ρ σ i = i) ∧
        ¬(V.val.inertia Gal(K/ℚ)).Normal by
    refine ⟨ρ, hρ, ?_, fun V ↦ (each V).2⟩
    obtain ⟨V, hV⟩ := p.nonempty_primesOver (S:=𝓞 K)
    exact (each ⟨V, hV⟩).1
  intro V
  let P := V.val; have hp : P.IsPrime := V.2.1; have lie : P.LiesOver p := V.2.2
  obtain ⟨⟨i, mem, uniq⟩, all, lo⟩ := selmer_fiber r su pa pr P
  let G := Gal(K/ℚ); let D := MulAction.stabilizer G P; let I := P.inertia G
  let H := (MulAction.stabilizer (Equiv.Perm (Fin 3)) i).comap ρ.toMonoidHom
  have Hsize : Nat.card H = 2 := by
    let e : H ≃ {τ : Equiv.Perm (Fin 3) // τ i = i} :=
      { toFun := fun x ↦ ⟨ρ x.val,x.2⟩
        invFun := fun τ ↦ ⟨ρ.symm τ.val, by change ρ (ρ.symm _) i = i; simpa using τ.2⟩
        left_inv := fun _ ↦ Subtype.ext (ρ.symm_apply_apply _), right_inv := fun _ ↦
          Subtype.ext (ρ.apply_symm_apply _) }
    rw [Nat.card_congr e, Nat.card_eq_fintype_card, smallStabilizer]
  have inc : D ≤ H := by
    intro σ hσ; change ρ σ i = i; apply uniq
    have hm := P.smul_mem_pointwise_smul σ _ mem
    rw [show σ • P = P from hσ, smul_sub, ←hρ] at hm
    have three : σ • (3 : 𝓞 K) = 3 := map_ofNat (MulSemiringAction.toRingHom Gal(K/ℚ) (𝓞 K) σ) 3
    rwa [three] at hm
  have ci := Ideal.card_inertia_eq_ramificationIdxIn (G:=Gal(K/ℚ)) p P
  rw [Ideal.ramificationIdxIn_eq_ramificationIdx p P Gal(K/ℚ)] at ci
  have leID : I ≤ D := Ideal.inertia_le_stabilizer P
  have cID := Nat.card_le_card_of_injective _ (Subgroup.inclusion_injective leID)
  have cDH := Nat.card_le_card_of_injective _ (Subgroup.inclusion_injective inc)
  change 2 ≤ P.ramificationIdx ℤ at lo
  change Nat.card I = P.ramificationIdx ℤ at ci
  change Nat.card H = 2 at Hsize
  change Nat.card I ≤ Nat.card D at cID; change Nat.card D ≤ Nat.card H at cDH
  have ci2 : Nat.card I = 2 := by omega
  have cD : Nat.card D = 2 := by omega
  have ID := Subgroup.eq_of_le_of_card_ge leID (ci2 ▸ cD.le)
  have DH := Subgroup.eq_of_le_of_card_ge inc (Hsize.trans cD.symm).le
  have deg := Ideal.card_stabilizer_eq_card_inertia_mul_finrank (G:=Gal(K/ℚ)) p P
  change Nat.card D = Nat.card I * _ at deg; rw [cD, ci2] at deg
  have f1 : P.inertiaDeg ℤ = 1 := by omega
  have count := Ideal.ncard_primesOver_mul_card_inertia_mul_finrank (G:=Gal(K/ℚ)) p P
  change _ * Nat.card I * _ = _ at count; rw [ci2, f1, Gsize] at count
  refine ⟨by omega, i, fun j ↦ ⟨fun h ↦ uniq j h, fun e ↦ e ▸ mem⟩, fun j h ↦
    (all j).resolve_left (fun e ↦ h (uniq j e)), ci.symm.trans ci2, f1, ID, fun σ ↦ by
      change σ ∈ D ↔ σ ∈ H; rw [DH], ?_⟩
  intro norm; change I.Normal at norm; rw [ID, DH] at norm
  obtain ⟨a, b, fix, ne⟩ := notNormal i
  have hin : ρ.symm b ∈ H := by change ρ (ρ.symm b) i = i; simpa using fix
  have out := norm.conj_mem _ hin (ρ.symm a)
  change (ρ (ρ.symm a * ρ.symm b * (ρ.symm a)⁻¹)) i = i at out
  exact ne (by simpa using out)

end
end MetaMathlibExt
