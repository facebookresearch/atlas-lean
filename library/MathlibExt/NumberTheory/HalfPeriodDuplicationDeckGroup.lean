/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.WeierstrassAdditionTheorem
public import MathlibExt.Analysis.SpecialFunctions.Elliptic.WeierstrassParametrizationHolomorphic
public import MathlibExt.Analysis.SpecialFunctions.Elliptic.HalfPeriodValues
public import Mathlib.FieldTheory.RatFunc.IntermediateField
public import Mathlib.FieldTheory.Galois.Basic
import Mathlib.Tactic

/-!
# The four deck transformations on the Weierstrass line

## References

* J. S. Milne, *Modular Functions and Modular Forms*, Propositions 3.9 and 3.11.
-/
namespace PeriodPair
open Filter Topology IntermediateField
open scoped PeriodPair IntermediateField Polynomial
private noncomputable abbrev P (L : PeriodPair) :=
  L.weierstrassP

private noncomputable abbrev V (L : PeriodPair) :=
  L.derivWeierstrassP

private noncomputable abbrev addP :=
  MathlibExt.Analysis.WeierstrassAdditionTheoremWanted.weierstrass_addition_theorem

private noncomputable def halfs (L : PeriodPair) : Fin 3 → ℂ :=
  ![L.ω₁ / 2, L.ω₂ / 2, (L.ω₁ + L.ω₂) / 2]

private lemma hroots (L : PeriodPair) (i : Fin 3) :
    halfs L i ∉ L.lattice ∧
      V L (halfs L i) = 0 ∧ 4 * P L (halfs L i) ^ 3 - L.g₂ * P L (halfs L i) - L.g₃ = 0 :=
  L.half_period_values _ (by fin_cases i <;> simp [halfs])

private lemma diffHalf (L : PeriodPair) {i j : Fin 3} (h : i ≠ j) :
    P L (halfs L i) ≠ P L (halfs L j) := by
  let a : Fin 3 → ℚ := ![1 / 2, 0, 1 / 2]; let b : Fin 3 → ℚ := ![0, 1 / 2, 1 / 2]
  have val (k : Fin 3) : halfs L k = (a k : ℂ) * L.ω₁ + (b k : ℂ) * L.ω₂ := by
    fin_cases k <;> norm_num [a, b, halfs] <;> ring
  intro eq
  rcases (L.weierstrassP_eq_weierstrassP_iff (hroots L i).1 (hroots L j).1).mp eq with e |
    e
  · have n :=
      (mul_ω₁_add_mul_ω₂_mem_lattice (L := L) (α := a j - a i) (β := b j - b i)).mp
        (by rw [val, val] at e; convert e using 1; push_cast; ring)
    fin_cases i <;> fin_cases j <;>
      first
      | exact h rfl
      | norm_num [a, b] at n
  · have n :=
      (mul_ω₁_add_mul_ω₂_mem_lattice (L := L) (α := a j + a i) (β := b j + b i)).mp
        (by rw [val, val] at e; convert e using 1; push_cast; ring)
    fin_cases i <;> fin_cases j <;>
      first
      | exact h rfl
      | norm_num [a, b] at n

private lemma dup (L : PeriodPair) (z : ℂ) (hz : z ∉ L.lattice) (h2 : 2 * z ∉ L.lattice) :
    P L (2 * z) = 1 / 4 * ((6 * P L z ^ 2 - L.g₂ / 2) / V L z) ^ 2 - 2 * P L z := by
  have hx := L.hasDerivAt_weierstrassP hz
  have hy := (L.analyticOnNhd_derivWeierstrassP z hz).differentiableAt.hasDerivAt
  rw [L.deriv_derivWeierstrassP hz] at hy
  have hn := mt (L.derivWeierstrassP_eq_zero_iff hz).mp h2
  have hdiv := hy.tendsto_slope.div hx.tendsto_slope hn
  have ratio :
    Tendsto (fun w => (V L w - V L z) / (P L w - P L z)) (𝓝[≠] z)
      (𝓝 ((6 * P L z ^ 2 - L.g₂ / 2) / V L z)) := by
    refine hdiv.congr' ?_; filter_upwards [self_mem_nhdsWithin] with w hw
    have e : w - z ≠ 0 := sub_ne_zero.mpr hw
    change slope (V L) z w / slope (P L) z w = _; simp only [slope_def_field]; field_simp
  have hp := hx.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s := { z }ᶜ))
  have rhs :=
    (((tendsto_const_nhds (x := (1 / 4 : ℂ))).mul (ratio.pow 2)).sub hp).sub
      (tendsto_const_nhds (x := P L z))
  have hz2 : z + z ∉ L.lattice := by simpa only [two_mul] using h2
  have lhs : Tendsto (fun w => P L (w + z)) (𝓝[≠] z) (𝓝 (P L (z + z))) :=
    (L.analyticOnNhd_weierstrassP (z + z) hz2).continuousAt.tendsto.comp
      (tendsto_nhdsWithin_of_tendsto_nhds
        (continuousAt_id.add continuousAt_const).tendsto)
  have openL : IsOpen ((L.lattice : Set ℂ)ᶜ) := L.isClosed_lattice.isOpen_compl
  have ew : ∀ᶠ w in 𝓝[≠] z, w ∉ L.lattice :=
    mem_nhdsWithin_of_mem_nhds (openL.mem_nhds hz)
  have ea : ∀ᶠ w in 𝓝[≠] z, w + z ∉ L.lattice :=
    mem_nhdsWithin_of_mem_nhds
      ((continuous_id.add continuous_const).continuousAt (openL.mem_nhds hz2))
  have em : ∀ᶠ w in 𝓝[≠] z, w - z ∉ L.lattice := by
    have t : Tendsto (fun w : ℂ => w - z) (𝓝 z) (𝓝 (z - z)) :=
      (continuousAt_id.sub continuousAt_const).tendsto
    rw [sub_self] at t
    filter_upwards [mem_nhdsWithin_of_mem_nhds
        (t (L.compl_lattice_sdiff_singleton_mem_nhds 0)),
      self_mem_nhdsWithin] with w hw nz
    intro h; exact hw ⟨h, sub_ne_zero.mpr nz⟩
  have e :=
    tendsto_nhds_unique
      (lhs.congr'
        (by filter_upwards [ew, ea, em] with w hw ha hm; exact addP L w z hz hw ha hm))
      rhs
  rw [two_mul]; linear_combination e

private lemma rootsAlg {a b c G H : ℂ} (ab : a ≠ b) (bc : b ≠ c) (ca : c ≠ a)
    (A : 4 * a ^ 3 - G * a - H = 0) (B : 4 * b ^ 3 - G * b - H = 0)
    (C : 4 * c ^ 3 - G * c - H = 0) :
    a + b + c = 0 ∧ G = -4 * (a * b + b * c + c * a) ∧ H = 4 * a * b * c := by
  have u : 4 * (a ^ 2 + a * b + b ^ 2) = G := by
    apply mul_left_cancel₀ (sub_ne_zero.mpr ab); linear_combination A - B
  have v : 4 * (b ^ 2 + b * c + c ^ 2) = G := by
    apply mul_left_cancel₀ (sub_ne_zero.mpr bc); linear_combination B - C
  have w : a + b + c = 0 := by
    apply
      mul_left_cancel₀ (a := 4 * (a - c))
        (mul_ne_zero (by norm_num) (sub_ne_zero.mpr ca.symm))
    linear_combination u - v
  refine ⟨w, ?_, ?_⟩
  · linear_combination -u + 4 * (a + b) * w
  · linear_combination -A + a * u - 4 * a * b * w

private noncomputable abbrev T {K : Type*} [Field K] (a b c x : K) :=
  a + (a - b) * (a - c) / (x - a)

private noncomputable abbrev D {K : Type*} [Field K] (a b c x : K) :=
  a + ((x - a) ^ 2 - (b - a) * (c - a)) ^ 2 / (4 * (x - a) * (x - b) * (x - c))

private lemma shiftAnalytic (L : PeriodPair) (i j k : Fin 3) (ij : i ≠ j) (jk : j ≠ k)
    (ki : k ≠ i) (z : ℂ) (hz : z ∉ L.lattice) (neq : P L z ≠ P L (halfs L i)) :
    P L (z + halfs L i) =
      T (P L (halfs L i)) (P L (halfs L j)) (P L (halfs L k)) (P L z) := by
  let a := P L (halfs L i); let b := P L (halfs L j); let c := P L (halfs L k)
  let x := P L z; let y := V L z
  obtain ⟨s, g, h⟩ :=
    rootsAlg (diffHalf L ij) (diffHalf L jk) (diffHalf L ki) (hroots L i).2.2
      (hroots L j).2.2 (hroots L k).2.2
  change L.g₂ = -4 * (a * b + b * c + c * a) at g; change L.g₃ = 4 * a * b * c at h
  change a + b + c = 0 at s
  have no := not_or.mp (mt (L.weierstrassP_eq_weierstrassP_iff hz (hroots L i).1).mpr neq)
  have e :=
    addP L z (halfs L i) (hroots L i).1 hz (by simpa [add_comm] using no.2)
      (fun H => no.1 (by simpa using L.lattice.neg_mem H))
  change P L (z + halfs L i) = 1 / 4 * ((y - V L (halfs L i)) / (x - a)) ^ 2 - x - a at e
  rw [(hroots L i).2.1, sub_zero] at e
  have yy := L.derivWeierstrassP_sq z hz; change y ^ 2 = 4 * x ^ 3 - L.g₂ * x - L.g₃ at yy
  change P L (z + halfs L i) = a + (a - b) * (a - c) / (x - a); rw [e]
  have nx : x - a ≠ 0 := sub_ne_zero.mpr neq
  have yy' : y ^ 2 = 4 * (x - a) * (x - b) * (x - c) := by
    rw [g, h] at yy
    linear_combination yy + 4 * x ^ 2 * s
  rw [div_pow, yy']; rw [show c = -a - b by linear_combination s]
  field_simp [nx]; ring

private abbrev K :=
  RatFunc ℂ

private noncomputable abbrev X :=
  (RatFunc.X : K)

private noncomputable abbrev C :=
  (RatFunc.C : ℂ →+* K)

private lemma Xne (q : ℂ) : X ≠ C q := by
  have h := RatFunc.algebraMap_ne_zero (Polynomial.X_sub_C_ne_zero q)
  change algebraMap ℂ[X] K (Polynomial.X - Polynomial.C q) ≠ 0 at h
  simpa [sub_ne_zero] using h

private lemma tSub {F : Type*} [Field F] {a b c x : F} (nx : x ≠ a) :
    T a b c x - b = (a - b) * (x - c) / (x - a) := by
  dsimp only [T]
  field_simp [sub_ne_zero.mpr nx]; ring

private lemma t2 {F : Type*} [Field F] {a b c x : F} (ab : a ≠ b) (ac : a ≠ c)
    (_xa : x ≠ a) : T a b c (T a b c x) = x := by
  dsimp only [T]
  rw [add_sub_cancel_left]
  field_simp [sub_ne_zero.mpr ab, sub_ne_zero.mpr ac, sub_ne_zero.mpr _xa]; ring

private lemma t3 {F : Type*} [Field F] {a b c x : F} (ab : a ≠ b) (_ac : a ≠ c)
    (xa : x ≠ a) (xc : x ≠ c) : T b c a (T a b c x) = T c a b x := by
  change b + (b - c) * (b - a) / (T a b c x - b) = _; rw [tSub xa]; dsimp only [T]
  field_simp [sub_ne_zero.mpr ab, sub_ne_zero.mpr xa, sub_ne_zero.mpr xc]; ring

private noncomputable abbrev T' (a b c : ℂ) (x : K) :=
  T (C a) (C b) (C c) x

private lemma nc (a b c : ℂ) (ab : a ≠ b) (ca : c ≠ a) : ¬∃ t, T' a b c X = C t := by
  rintro ⟨t, e⟩
  have h := t2 (RatFunc.C_injective.ne ab) (RatFunc.C_injective.ne ca.symm) (Xne a)
  change T' a b c (T' a b c X) = X at h; rw [e] at h
  exact
    Xne (T a b c t)
      (by simpa only [T', T, map_add, map_div₀, map_sub, map_mul] using h.symm)

private noncomputable def aut (a b c : ℂ) (ab : a ≠ b) (ca : c ≠ a) : K ≃ₐ[ℂ] K := by
  let m := T' a b c X; let S := ℂ⟮m⟯
  have e : S = ⊤ := by
    apply top_unique; rw [← RatFunc.adjoin_X, adjoin_simple_le_iff]; change X ∈ S
    rw [← t2 (RatFunc.C_injective.ne ab) (RatFunc.C_injective.ne ca.symm) (Xne a)]
    change T' a b c m ∈ S
    have cc (u : ℂ) : C u ∈ S := S.algebraMap_mem u
    exact
      S.add_mem (cc a)
        (S.div_mem (S.mul_mem (S.sub_mem (cc a) (cc b)) (S.sub_mem (cc a) (cc c)))
          (S.sub_mem (mem_adjoin_simple_self ℂ m) (cc a)))
  exact
    ((RatFunc.algEquivOfTranscendental m
              (m.transcendental_of_ne_C (nc _ _ _ ab ca))).trans
          (IntermediateField.equivOfEq e)).trans
      IntermediateField.topEquiv

private lemma autX (a b c : ℂ) (ab : a ≠ b) (ca : c ≠ a) :
    aut a b c ab ca X = T' a b c X :=
  RatFunc.algEquivOfTranscendental_X ..

private lemma autC (e : K ≃ₐ[ℂ] K) (q : ℂ) : e (C q) = C q :=
  e.commutes q

private lemma trT (e : K ≃ₐ[ℂ] K) (a b c : ℂ) (x : K) : e (T' a b c x) = T' a b c (e x) :=
  by simp only [T', T, map_add, map_div₀, map_sub, map_mul, autC]

private lemma tNe (a b c : ℂ) (_ab : a ≠ b) (_ca : c ≠ a) : T' a b c X ≠ X := by
  intro h; change C a + (C a - C b) * (C a - C c) / (X - C a) = X at h
  have eq :=
    (div_eq_iff (sub_ne_zero.mpr (Xne a))).mp
      (show (C a - C b) * (C a - C c) / (X - C a) = X - C a by linear_combination h)
  have pe :
    (Polynomial.X - Polynomial.C a) ^ 2 - Polynomial.C ((a - b) * (a - c)) = (0 : ℂ[X]) := by
    apply (IsFractionRing.injective ℂ[X] K)
    simp only [map_sub, map_pow, map_zero, RatFunc.algebraMap_X, RatFunc.algebraMap_C,
      map_mul]
    linear_combination -eq
  have n :
    ((Polynomial.X - Polynomial.C a) ^ 2 - Polynomial.C ((a - b) * (a - c))).natDegree =
      2 :=
    by compute_degree; exact one_ne_zero
  rw [pe, Polynomial.natDegree_zero] at n; omega

private noncomputable abbrev orbitMean {F : Type*} [Field F] (a b c x : F) :=
  (x + T a b c x + T b c a x + T c a b x) / 4

private lemma invariant (a b c : ℂ) (ab : a ≠ b) (_bc : b ≠ c) (ca : c ≠ a) :
    let e := aut a b c ab ca
    let R := orbitMean (C a) (C b) (C c) X
    e R = R := by
  intro e R; change e ((X + T' a b c X + T' b c a X + T' c a b X) / 4) = _
  rw [map_div₀, map_add, map_add, map_add, map_ofNat, trT, trT, trT, autX]
  have id : T' a b c (T' a b c X) = X :=
    t2 (RatFunc.C_injective.ne ab) (RatFunc.C_injective.ne ca.symm) (Xne a)
  have sc : T' b c a (T' a b c X) = T' c a b X :=
    t3 (RatFunc.C_injective.ne ab) (RatFunc.C_injective.ne ca.symm) (Xne a) (Xne c)
  have symm {u v w : ℂ} {x : K} : T' u v w x = T' u w v x := by
    dsimp only [T', T]
    rw [mul_comm (C u - C v)]
  have ba : T' c b a (T' a c b X) = T' b a c X :=
    t3 (RatFunc.C_injective.ne ca.symm) (RatFunc.C_injective.ne ab) (Xne a) (Xne b)
  have third : T' c a b (T' a b c X) = T' b c a X := by
    rw [show T' a b c X = T' a c b X from symm,
      show T' c a b (T' a c b X) = T' c b a (T' a c b X) from symm, ba]
    exact symm
  rw [id, sc, third]; change _ = (X + T' a b c X + T' b c a X + T' c a b X) / 4; ring

private lemma cyclicMean {F : Type*} [Field F] (a b c x : F) :
    orbitMean a b c x = orbitMean b c a x := by dsimp only [orbitMean]; ring

private lemma meanEq {F : Type*} [Field F] [CharZero F] {a b c x : F} (xa : x ≠ a)
    (xb : x ≠ b) (xc : x ≠ c) : orbitMean a b c x = D a b c x := by
  dsimp only [orbitMean, T, D]
  field_simp [sub_ne_zero.mpr xa, sub_ne_zero.mpr xb, sub_ne_zero.mpr xc]; ring

private lemma rankBound (a b c : ℂ) :
    let R := D (C a) (C b) (C c) X
    Module.finrank ℂ⟮R⟯ K ≤ 4 ∧ FiniteDimensional ℂ⟮R⟯ K := by
  classical
  intro R; let S := ℂ⟮R⟯; let A : S := ⟨C a, S.algebraMap_mem a⟩
  let B : S := ⟨C b, S.algebraMap_mem b⟩; let C' : S := ⟨C c, S.algebraMap_mem c⟩
  let r : S := ⟨R, mem_adjoin_simple_self ℂ R⟩
  let f : S[X] :=
    ((Polynomial.X - Polynomial.C A) ^ 2 - Polynomial.C ((B - A) * (C' - A))) ^ 2 -
      Polynomial.C (4 * (r - A)) * (Polynomial.X - Polynomial.C A) *
          (Polynomial.X - Polynomial.C B) *
        (Polynomial.X - Polynomial.C C')
  have deg : f.natDegree = 4 := by dsimp [f]; compute_degree <;> norm_num
  have mon : f.Monic := by dsimp [f]; monicity <;> norm_num
  have root : Polynomial.aeval X f = 0 := by
    simp only [f, map_sub, map_pow, Polynomial.aeval_X, Polynomial.aeval_C, map_mul,
      map_ofNat]
    change
      ((X - C a) ^ 2 - ((C b - C a) * (C c - C a))) ^ 2 -
          4 * (R - C a) * (X - C a) * (X - C b) * (X - C c) =
        0
    dsimp only [R, D]
    field_simp [sub_ne_zero.mpr (Xne a), sub_ne_zero.mpr (Xne b),
      sub_ne_zero.mpr (Xne c)]
    ring
  have ix : IsIntegral S X := ⟨f, mon, root⟩
  have dd := Polynomial.natDegree_le_of_dvd (minpoly.dvd S X root) mon.ne_zero
  have fin : FiniteDimensional S K := by
    have fdim := adjoin.finiteDimensional ix
    exact Module.Finite.equiv (RatFunc.IntermediateField.adjoinXEquiv S).toLinearEquiv
  refine ⟨?_, fin⟩
  rw [← (RatFunc.IntermediateField.adjoinXEquiv S).toLinearEquiv.finrank_eq,
    adjoin.finrank ix]
  exact deg ▸ dd

private lemma agree {e f : K ≃ₐ[ℂ] K} {r : K} (he : e r = f r) {y : K} (hy : y ∈ ℂ⟮r⟯) :
    e y = f y := by
  induction hy using IntermediateField.adjoin_induction with
  | mem x h => obtain rfl := Set.mem_singleton_iff.mp h; exact he
  | algebraMap a => rw [e.commutes, f.commutes]
  | add x y _ _ hx hy => rw [map_add, map_add, hx, hy]
  | inv x _ hx => rw [map_inv₀, map_inv₀, hx]
  | mul x y _ _ hx hy => rw [map_mul, map_mul, hx, hy]

private lemma extX {e f : K ≃ₐ[ℂ] K} (h : e X = f X) : e = f := by
  ext x
  exact agree h (y := x) (by rw [show ℂ⟮X⟯ = ⊤ from RatFunc.adjoin_X]; trivial)

private lemma orderTwo (a b c : ℂ) (ab : a ≠ b) (ca : c ≠ a) :
    let e := aut a b c ab ca
    ∀ x, e (e x) = x := by
  intro e
  have eq : e * e = 1 := by
    apply extX; change e (e X) = X; rw [autX, trT, autX]
    exact t2 (RatFunc.C_injective.ne ab) (RatFunc.C_injective.ne ca.symm) (Xne a)
  exact fun x => DFunLike.congr_fun eq x

private lemma different (a b c : ℂ) (ab : a ≠ b) (bc : b ≠ c) (ca : c ≠ a) :
    T' a b c X ≠ T' b c a X := by
  intro h; let e := aut a b c ab ca; have eq := congrArg e h; rw [trT, trT, autX] at eq
  have i : T' a b c (T' a b c X) = X :=
    t2 (RatFunc.C_injective.ne ab) (RatFunc.C_injective.ne ca.symm) (Xne a)
  have j : T' b c a (T' a b c X) = T' c a b X :=
    t3 (RatFunc.C_injective.ne ab) (RatFunc.C_injective.ne ca.symm) (Xne a) (Xne c)
  exact tNe c a b ca bc ((i.symm.trans eq).trans j).symm

private lemma deck (a b c : ℂ) (ab : a ≠ b) (bc : b ≠ c) (ca : c ≠ a) :
    let r := D (C a) (C b) (C c) X
    let S := ℂ⟮r⟯
    Module.finrank S K = 4 ∧
      ∃ e : Fin 4 ≃ Gal(K/S),
        e 0 = 1 ∧
          e 1 X = T' a b c X ∧
            e 2 X = T' b c a X ∧
              e 3 X = T' c a b X ∧
                (∀ g : Gal(K/S), g * g = 1) ∧ ∀ x : K, x ∈ S ↔ ∀ i, e i x = x := by
  classical
  intro r S; obtain ⟨bd, fd⟩ := rankBound a b c
  have finiteDeck : FiniteDimensional S K := fd
  let ea := aut a b c ab ca; let eb := aut b c a bc ab; let ec := aut c a b ca bc
  have R : r = orbitMean (C a) (C b) (C c) X := (meanEq (Xne a) (Xne b) (Xne c)).symm
  have Rb := R.trans (cyclicMean ..); have Rc := Rb.trans (cyclicMean ..)
  have mk (e : Gal(K/ℂ)) (h : e r = r) : e ∈ S.fixingSubgroup :=
    (IntermediateField.mem_fixingSubgroup_iff ..).mpr fun _ hy => agree (f := 1) h hy
  let A : S.fixingSubgroup := ⟨ea, mk ea (by rw [R]; exact invariant a b c ab bc ca)⟩
  let B : S.fixingSubgroup := ⟨eb, mk eb (by rw [Rb]; exact invariant b c a bc ca ab)⟩
  let E : S.fixingSubgroup := ⟨ec, mk ec (by rw [Rc]; exact invariant c a b ca ab bc)⟩
  let g : Fin 4 → S.fixingSubgroup := ![1, A, B, E]
  have xA : ea X = T' a b c X := autX ..; have xB : eb X = T' b c a X := autX ..
  have xE : ec X = T' c a b X := autX ..
  have inj : Function.Injective g := by
    have iA := tNe a b c ab ca; have iB := tNe b c a bc ab; have iC := tNe c a b ca bc
    have AB := different a b c ab bc ca; have BC := different b c a bc ca ab
    have CA := different c a b ca ab bc
    intro i j eq; have ev := congrArg (fun u : S.fixingSubgroup => u.val X) eq
    fin_cases i <;> fin_cases j
    · rfl
    · change X = ea X at ev; rw [xA] at ev; exact (iA ev.symm).elim
    · change X = eb X at ev; rw [xB] at ev; exact (iB ev.symm).elim
    · change X = ec X at ev; rw [xE] at ev; exact (iC ev.symm).elim
    · change ea X = X at ev; rw [xA] at ev; exact (iA ev).elim
    · rfl
    · change ea X = eb X at ev; rw [xA, xB] at ev; exact (AB ev).elim
    · change ea X = ec X at ev; rw [xA, xE] at ev; exact (CA ev.symm).elim
    · change eb X = X at ev; rw [xB] at ev; exact (iB ev).elim
    · change eb X = ea X at ev; rw [xB, xA] at ev; exact (AB ev.symm).elim
    · rfl
    · change eb X = ec X at ev; rw [xB, xE] at ev; exact (BC ev).elim
    · change ec X = X at ev; rw [xE] at ev; exact (iC ev).elim
    · change ec X = ea X at ev; rw [xE, xA] at ev; exact (CA ev).elim
    · change ec X = eb X at ev; rw [xE, xB] at ev; exact (BC ev.symm).elim
    · rfl
  let f := fun i => S.fixingSubgroupEquiv (g i)
  have fi := S.fixingSubgroupEquiv.injective.comp inj
  have le := Nat.card_le_card_of_injective f fi; rw [Nat.card_fin] at le
  have up : Nat.card Gal(K/S) ≤ Module.finrank S K := by
    rw [Nat.card_eq_fintype_card]
    exact AlgEquiv.card_le
  change 4 ≤ Nat.card Gal(K/S) at le; change Module.finrank S K ≤ 4 at bd
  have ord : Nat.card Gal(K/S) = 4 := by omega
  have d : Module.finrank S K = 4 := by omega
  let e :=
    Equiv.ofBijective f
      ((Nat.bijective_iff_injective_and_card f).mpr ⟨fi, by rw [Nat.card_fin, ord]⟩)
  have gal : IsGalois S K := IsGalois.of_card_aut_eq_finrank S K (ord.trans d.symm)
  refine ⟨d, e, rfl, xA, xB, xE, ?_, ?_⟩
  · intro u; obtain ⟨i, rfl⟩ := e.surjective u; ext x; fin_cases i
    · rfl
    · exact orderTwo a b c ab ca x
    · exact orderTwo b c a bc ab x
    · exact orderTwo c a b ca bc x
  · intro x
    rw [show x ∈ S ↔ x ∈ Set.range (algebraMap S K) from by
        simp [IntermediateField.algebraMap_apply]]
    rw [IsGalois.mem_range_algebraMap_iff_fixed]
    exact ⟨fun h i => h _, fun h u => by obtain ⟨i, rfl⟩ := e.surjective u; exact h i⟩

private lemma dupMean (L : PeriodPair) (z : ℂ) (h2 : 2 * z ∉ L.lattice) :
    P L (2 * z) = D (P L (halfs L 0)) (P L (halfs L 1)) (P L (halfs L 2)) (P L z) := by
  let a := P L (halfs L 0); let b := P L (halfs L 1); let c := P L (halfs L 2)
  let x := P L z; let y := V L z
  have hz : z ∉ L.lattice := fun h =>
    h2 (by simpa only [two_mul] using L.lattice.add_mem h h)
  have yn : y ≠ 0 := mt (L.derivWeierstrassP_eq_zero_iff hz).mp h2
  obtain ⟨s, g, h⟩ :=
    rootsAlg (diffHalf L (by decide : (0 : Fin 3) ≠ 1))
      (diffHalf L (by decide : (1 : Fin 3) ≠ 2))
      (diffHalf L (by decide : (2 : Fin 3) ≠ 0)) (hroots L 0).2.2 (hroots L 1).2.2
      (hroots L 2).2.2
  change L.g₂ = -4 * (a * b + b * c + c * a) at g; change L.g₃ = 4 * a * b * c at h
  change a + b + c = 0 at s
  have yy := L.derivWeierstrassP_sq z hz
  change y ^ 2 = 4 * x ^ 3 - L.g₂ * x - L.g₃ at yy; rw [g, h] at yy
  have prod : y ^ 2 = 4 * (x - a) * (x - b) * (x - c) := by
    linear_combination yy + 4 * x ^ 2 * s
  have nz : 4 * (x - a) * (x - b) * (x - c) ≠ 0 := prod ▸ pow_ne_zero 2 yn
  rw [dup L z hz h2]; change 1 / 4 * ((6 * x ^ 2 - L.g₂ / 2) / y) ^ 2 - 2 * x = D a b c x
  dsimp only [D]; rw [div_pow, ← prod, g]
  have eco : c = -a - b := by linear_combination s
  rw [eco] at yy ⊢; field_simp [yn]; rw [yy]; ring

/-- **The three half-period translations form the deck group of Weierstrass duplication.**
For a complex period lattice the nonzero half-periods induce three fractional-linear involutions of
$\mathbb C(\wp)$, $\wp=\wp(z)$. They and the identity are all the automorphisms over $\mathbb
C(\wp(2z))$, where $\wp(2z)$ is a rational function of degree four in $\wp$. Their common fixed
field is generated by that function.

Source: J. S. Milne, [*Modular Functions and Modular Forms*](https://www.jmilne.org/math/CourseNotes/MF.pdf), v1.31, Propositions 3.9 and 3.11, pp. 45–46, gives the addition law and the cubic differential equation. The duplication function is the
classical duplication formula, DLMF §23.10(ii), equation (23.10.8). The half-period substitutions
and the fixed-field description are derived here; the half-period values and the addition formula
are taken as known.
-/
public theorem half_period_mobius_deck_group_of_weierstrass_duplication (L : PeriodPair) :
    let h : Fin 3 → ℂ := ![L.ω₁ / 2, L.ω₂ / 2, (L.ω₁ + L.ω₂) / 2]
    let e (i : Fin 3) := ℘[L] (h i)
    let T {F : Type} [Field F] (a b c x : F) : F := a + (a - b) * (a - c) / (x - a)
    let D {F : Type} [Field F] (a b c x : F) : F :=
      a + ((x - a) ^ 2 - (b - a) * (c - a)) ^ 2 / (4 * (x - a) * (x - b) * (x - c))
    let A (i : Fin 3) : RatFunc ℂ := RatFunc.C (e i)
    let X := (RatFunc.X : RatFunc ℂ)
    let r : RatFunc ℂ := @D (RatFunc ℂ) _ (A 0) (A 1) (A 2) X
    let S : IntermediateField ℂ (RatFunc ℂ) := ℂ⟮r⟯
    Function.Injective e ∧
      (∀ i j k : Fin 3,
          i ≠ j →
            j ≠ k →
              k ≠ i →
                ∀ z : ℂ,
                  z ∉ L.lattice →
                    ℘[L] z ≠ e i → ℘[L] (z + h i) = T (e i) (e j) (e k) (℘[L] z)) ∧
        (∀ z : ℂ, 2 * z ∉ L.lattice → ℘[L] (2 * z) = D (e 0) (e 1) (e 2) (℘[L] z)) ∧
          Module.finrank S (RatFunc ℂ) = 4 ∧
            ∃ g : Fin 4 ≃ Gal((RatFunc ℂ)/S),
              g 0 = 1 ∧
                g 1 X = T (A 0) (A 1) (A 2) X ∧
                  g 2 X = T (A 1) (A 2) (A 0) X ∧
                    g 3 X = T (A 2) (A 0) (A 1) X ∧
                      (∀ σ : Gal((RatFunc ℂ)/S), σ * σ = 1) ∧
                        ∀ y : RatFunc ℂ, y ∈ S ↔ ∀ i, g i y = y := by
  intro h e T D A X r S
  have inj : Function.Injective e := fun i j eq => by by_contra ne; exact diffHalf L ne eq
  exact
    ⟨inj, shiftAnalytic L, dupMean L,
      deck (e 0) (e 1) (e 2) (inj.ne (by decide)) (inj.ne (by decide))
        (inj.ne (by decide))⟩


end PeriodPair
