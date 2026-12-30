/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Polynomial.Taylor
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Tactic.Continuity
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.NumberTheory.Chebyshev
import Mathlib.NumberTheory.Height.NumberField
import Mathlib.RingTheory.KrullDimension.Field
import Mathlib.RingTheory.KrullDimension.Polynomial
import Mathlib.RingTheory.Nullstellensatz
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar
import MathlibExt.NumberTheory.DiophantineApproximation.MatveevTwoLogsComplex.Internal.Bezout

/-!
# A zero estimate

A fourfold-sum zero estimate under `DualZero`'s degree, jet and projection hypotheses for `m ≤ 2`,
and row independence under the hypotheses of `Rank.independent`.
-/

noncomputable section

namespace MatveevTwoLogsComplex.Internal
open MvPolynomial

/-- The complex vector space `ℂᵐ`. -/
public abbrev AddVars (m : ℕ) := Fin m → ℂ
-- `none` for X; `some none` for y; `some (some i)` for U_i.
private abbrev DualPoly (m : ℕ) := MvPolynomial (Option (Option (Fin m))) ℂ

private def jetD {m : ℕ} (Q : DualPoly m) : DualPoly m :=
  pderiv (some none) Q + X none * pderiv none Q

private def jetEval {m : ℕ} (u : AddVars m) (y x : ℂ) (Q : DualPoly m) : ℂ :=
  eval (fun i => match i with
    | none => x
    | some none => y
    | some (some j) => u j) Q

private def box {m : ℕ} (T S : ℕ) (Q : DualPoly m) : Prop :=
  ∀ d ∈ Q.support, d none < S ∧ d (some none) + ∑ i, d (some (some i)) < T

open scoped Classical in
-- The zero estimate for the dual polynomials, stated as a proposition.
private def DualZero : Prop :=
  ∀ {m J T S : ℕ}, m ≤ 2 → 0 < S → 0 < T → T < J →
  ∀ {ι : Type} (G : Finset ι) (U : ι → AddVars m) (x : ι → ℂ),
    (∀ v ∈ G, x v ≠ 0) →
    (∀ {r : ℕ} (π : AddVars m →ₗ[ℂ] AddVars r), Function.Surjective π → 0 < r →
      T^r < (G.image (π ∘ U)).card) →
    (∀ {r : ℕ} (π : AddVars m →ₗ[ℂ] AddVars r), Function.Surjective π →
      4*S*T^(r+1) < J * (G.image (fun v => (π (U v), x v))).card) →
    ∀ Q : DualPoly m, box T S Q →
      (∀ v : Fin 4 → ι, (∀ i, v i ∈ G) → ∀ a ≤ 4*J,
        jetEval (∑ i, U (v i)) 0 (∏ i, x (v i)) ((jetD^[a]) Q) = 0) → Q = 0

open scoped Pointwise

-- At a plateau all translates lying over the preceding ideal are among its
-- finitely many minimal primes. This works directly with primes, not varieties.
private theorem descent {R Γ : Type*} [CommRing R] [IsDomain R] [IsNoetherianRing R]
    (I : ℕ → Ideal R) (t : Γ → R ≃+* R) (X₀ : R)
    (ht : ∀ p : Ideal R, X₀ ∉ p → ∀ g, X₀ ∉ p.comap (t g)) (hne : I 0 ≠ ⊥)
    (n : ℕ) (P : Ideal R) (hP : P.IsPrime) (hx : X₀ ∉ P) (hi : I n ≤ P)
    (hh : P.height ≤ n) :
    ∃ i < n, ∃ p : Ideal R, p.IsPrime ∧ X₀ ∉ p ∧ I (i+1) ≤ p ∧
      {r | ∃ g, r = p.comap (t g) ∧ I i ≤ r}.Finite := by
  induction n generalizing P with
  | zero =>
    have hlt : (⊥ : Ideal R) < P := lt_of_lt_of_le (bot_lt_iff_ne_bot.mpr hne) hi
    have hc := (Ideal.height_add_one_le_of_lt_of_isPrime hlt).trans hh
    simp at hc
  | succ n ih =>
    by_cases hf : {r | ∃ g, r = P.comap (t g) ∧ I n ≤ r}.Finite
    · exact ⟨n, Nat.lt_succ_self n, P, hP, hx, hi, hf⟩
    obtain ⟨g, hle, hbad⟩ : ∃ g, I n ≤ P.comap (t g) ∧ P.comap (t g) ∉ (I n).minimalPrimes := by
      by_contra! h
      apply hf
      apply ((I n).finite_minimalPrimes_of_isNoetherianRing).subset
      rintro _ ⟨g,rfl,hg⟩
      exact h g hg
    obtain ⟨q,hq,hqle⟩ := Ideal.exists_minimalPrimes_le hle
    have hp : q.IsPrime := hq.1.1
    have hlt : q < P.comap (t g) := lt_of_le_of_ne hqle (fun h => hbad (h ▸ hq))
    have hheight := Ideal.height_add_one_le_of_lt_of_isPrime hlt
    rw [RingEquiv.height_comap] at hheight
    have hqheight : q.height ≤ n := by
      have h' := hheight.trans hh
      rw [Nat.cast_succ] at h'
      exact (ENat.add_le_add_iff_right (by simp : (1 : ℕ∞) ≠ ⊤)).mp h'
    obtain ⟨i,hi',h⟩ := ih q hp (fun h => ht P hx g (hqle h)) hq.1.2 hqheight
    exact ⟨i, Nat.lt_succ_of_lt hi', h⟩

private abbrev Point (m : ℕ) := (Option (Fin m) → ℂ) × Additive ℂˣ
variable {m : ℕ}

private def tr (g : Point m) : DualPoly m →ₐ[ℂ] DualPoly m :=
  aeval (fun i => match i with
    | none => C (g.2.toMul : ℂ) * X none
    | some j => C (g.1 j) + X (some j))

@[simp] private lemma tr_x (g : Point m) : tr g (X none) = C (g.2.toMul : ℂ) * X none := by
  simp [tr]

@[simp] private lemma tr_u (g : Point m) (i) : tr g (X (some i)) = C (g.1 i) + X (some i) := by
  simp [tr]

@[simp] private lemma tr_c (g : Point m) (a : ℂ) : tr g (C a) = C a := by simp [tr]

private lemma tr_add (g h : Point m) (Q : DualPoly m) : tr (g + h) Q = tr h (tr g Q) := by
  have e : tr (g+h) = (tr h).comp (tr g) := by
    ext i
    cases i <;> simp [mul_assoc, add_assoc]
  exact DFunLike.congr_fun e Q

@[simp] private lemma tr_zero (Q : DualPoly m) : tr 0 Q = Q := by
  have e : tr (0 : Point m) = AlgHom.id ℂ _ := by ext i; cases i <;> simp
  exact DFunLike.congr_fun e Q

private def τ (g : Point m) : DualPoly m ≃+* DualPoly m where
  toFun := tr g
  invFun := tr (-g)
  left_inv q := by simp [← tr_add]
  right_inv q := by simp [← tr_add]
  map_mul' := map_mul _
  map_add' := map_add _

private def layer (Γ : Set (Point m)) (J : ℕ) (Q : DualPoly m) (i : ℕ) : Ideal (DualPoly m) :=
  Ideal.span {R | ∃ g ∈ i • Γ, ∃ a ≤ i * J, R = tr g ((jetD^[a]) Q)}

private lemma layer_le {Γ : Set (Point m)} {J : ℕ} {Q : DualPoly m} {i : ℕ}
    {p : Ideal (DualPoly m)} :
    layer Γ J Q i ≤ p ↔ ∀ g ∈ i • Γ, ∀ a ≤ i * J, tr g ((jetD^[a]) Q) ∈ p := by
  rw [layer, Ideal.span_le]
  exact ⟨fun h g hg a ha => h ⟨g,hg,a,ha,rfl⟩, by rintro h _ ⟨g,hg,a,ha,rfl⟩; exact h g hg a ha⟩

private def coord (g : Point m) : Option (Option (Fin m)) → ℂ
  | none => g.2.toMul
  | some i => g.1 i

private lemma eval_tr (g h : Point m) (Q : DualPoly m) :
    eval (coord h) (tr g Q) = eval (coord (g+h)) Q := by
  have e : (eval (coord h)).comp (tr g).toRingHom = eval (coord (g+h)) := by
    ext a
    · simp
    · cases a <;> simp [coord]
  exact DFunLike.congr_fun e Q

-- Ideal translates evaluated on the parameters of the additive/multiplicative group.
private def orbit (p : Ideal (DualPoly m)) (g : Point m) : Ideal (DualPoly m) := p.comap (τ g)

private lemma mem_orbit {p : Ideal (DualPoly m)} {g : Point m} {Q : DualPoly m} :
    Q ∈ orbit p g ↔ tr g Q ∈ p := Iff.rfl

private lemma orbit_add (p : Ideal (DualPoly m)) (g h : Point m) :
    orbit p (g + h) = orbit (orbit p h) g := by
  ext q; simp only [mem_orbit, tr_add]

@[simp] private lemma orbit_zero (p : Ideal (DualPoly m)) : orbit p 0 = p := by
  ext q; simp only [mem_orbit, tr_zero]

private lemma x_avoid (p : Ideal (DualPoly m)) (hp : X none ∉ p) (g : Point m) :
    X none ∉ p.comap (τ g) := by
  intro hh
  change tr g (X none) ∈ p at hh
  rw [tr_x] at hh
  have h := p.mul_mem_left (C (↑g.2.toMul : ℂ)⁻¹) hh
  rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ g.2.toMul.ne_zero, map_one, one_mul] at h
  exact hp h

-- The key reduction from fourfold sums to a finite orbit of components.
private theorem finite_orbit (hm : m ≤ 2) (Γ : Set (Point m)) (J : ℕ) {Q : DualPoly m} (hne : Q ≠ 0)
    (hz : ∀ g ∈ (4 : ℕ) • Γ, ∀ a ≤ 4 * J, eval (coord g) ((jetD^[a]) Q) = 0) :
    ∃ i < 4, ∃ p : Ideal (DualPoly m), p.IsPrime ∧ X none ∉ p ∧ layer Γ J Q (i+1) ≤ p ∧
      (orbit p '' {g | layer Γ J Q i ≤ orbit p g}).Finite := by
  let P := RingHom.ker (eval (coord (0 : Point m)))
  have hP : P.IsPrime := RingHom.ker_isPrime _
  have hx : X none ∉ P := by simp [P, RingHom.mem_ker, coord]
  have h0 : layer Γ J Q 0 ≠ ⊥ := by
    intro h
    have hh := layer_le.mp h.le 0 (by simp) 0 (by simp)
    simp [hne] at hh
  have h4 : layer Γ J Q 4 ≤ P := by
    rw [layer_le]
    intro g hg a ha
    simpa [P, RingHom.mem_ker, eval_tr] using hz g hg a ha
  have hht : P.height ≤ 4 := by
    have h := Ideal.height_le_ringKrullDim_of_isPrime (I := P)
    simp only [ringKrullDim_of_isNoetherianRing_of_finite, ringKrullDim_eq_zero_of_field,
      zero_add, Nat.card_eq_fintype_card, Fintype.card_option, Fintype.card_fin] at h
    have hc : ((m + 1 + 1 : ℕ) : WithBot ℕ∞) ≤ (4 : ℕ) := by
      exact_mod_cast (show m + 1 + 1 ≤ 4 by omega)
    exact WithBot.coe_le_coe.mp (h.trans hc)
  obtain ⟨i,hi,p,hp,hpx,hle,hfin⟩ := descent (layer Γ J Q) τ (X none) x_avoid h0 4 P hP hx h4 hht
  refine ⟨i,hi,p,hp,hpx,hle,hfin.subset ?_⟩
  rintro _ ⟨g,hg,rfl⟩
  exact ⟨g,rfl,hg⟩

private lemma layer_jets {Γ : Set (Point m)} {J i : ℕ} {p : Ideal (DualPoly m)} {Q : DualPoly m}
    (h : layer Γ J Q (i + 1) ≤ p) {g : Point m} (hg : g ∈ Γ) (a : ℕ) (ha : a ≤ J) :
    layer Γ J ((jetD^[a]) Q) i ≤ orbit p g := by
  rw [layer_le] at h ⊢
  intro u hu b hb
  rw [mem_orbit, ← tr_add, ← Function.iterate_add_apply]
  apply h
  · rw [succ_nsmul]; exact Set.add_mem_add hu hg
  · rw [Nat.succ_mul]; exact Nat.add_le_add hb ha

-- Complex points of a prime after deleting X = 0 detect ideal membership.
private def locus (p : Ideal (DualPoly m)) := {g : Point m | ∀ Q ∈ p, eval (coord g) Q = 0}

private lemma vanishes {p : Ideal (DualPoly m)} (hp : p.IsPrime) (hx : X none ∉ p)
    {Q : DualPoly m} : Q ∈ p ↔ ∀ g ∈ locus p, eval (coord g) Q = 0 := by
  refine ⟨fun h g hg => hg _ h, fun h => ?_⟩
  have hq : X none * Q ∈ vanishingIdeal ℂ (zeroLocus ℂ p) := by
    rw [mem_vanishingIdeal_iff]
    intro x hxp
    rw [aeval_eq_eval, map_mul, eval_X]
    by_cases hz : x none = 0
    · simp [hz]
    let g : Point m := (fun i => x (some i), Additive.ofMul (Units.mk0 (x none) hz))
    have hg : coord g = x := by funext i; cases i <;> rfl
    have hg' : g ∈ locus p := by
      intro R hr
      simpa [hg, aeval_eq_eval] using (mem_zeroLocus_iff.mp hxp R hr : aeval x R = 0)
    rw [← hg, h g hg', mul_zero]
  rw [vanishingIdeal_zeroLocus_eq_radical, hp.radical] at hq
  exact (hp.mem_or_mem hq).resolve_left hx

private lemma locus_nonempty {p : Ideal (DualPoly m)} (hp : p.IsPrime) (hx : X none ∉ p) :
    (locus p).Nonempty := by
  by_contra hem
  apply hp.ne_top
  rw [Ideal.eq_top_iff_one, vanishes hp hx]
  exact fun g hg => (hem ⟨g,hg⟩).elim

namespace Sequences
open Polynomial Finset

private def shift : Module.End ℂ (ℕ → ℂ) where
  toFun u k := u (k+1)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private def seq (z : ℂ) (p : Polynomial ℂ) : ℕ → ℂ := fun n => p.eval (n : ℂ) * z^n

private theorem seq_mem (z : ℂ) (p : Polynomial ℂ) : seq z p ∈ shift.maxGenEigenspace z := by
  induction p using WellFounded.induction (InvImage.wf Polynomial.degree wellFounded_lt) with
  | h p ih =>
    by_cases hp : p = 0
    · have he : seq z p = 0 := by ext; simp [hp,seq]
      rw [he]; exact zero_mem _
    let q := p.taylor 1 - p
    have hd : q.degree < p.degree := Polynomial.degree_sub_lt_right (by simp) hp (by simp)
    obtain ⟨k,hk⟩ := (shift.mem_maxGenEigenspace z _).mp (ih q hd)
    rw [Module.End.mem_maxGenEigenspace]
    have he : (shift - z • 1) (seq z p) = z • seq z q := by
      funext n
      change seq z p (n+1) - z * seq z p n = z * seq z q n
      simp [seq, q, Polynomial.taylor_eval, pow_succ]; ring
    refine ⟨k+1, ?_⟩
    rw [pow_succ, mul_apply_eq_comp, he, map_smul, hk, smul_zero]

private theorem independence (s : Finset ℂ) (p : ℂ → Polynomial ℂ) (hs : ∀ z ∈ s, z ≠ 0)
    (h : ∀ n : ℕ, ∑ z ∈ s, (p z).eval (n : ℂ) * z^n = 0) : ∀ z ∈ s, p z = 0 := by
  have hi := shift.independent_maxGenEigenspace
  rw [iSupIndep_iff_finsetSum_eq_zero_imp_eq_zero] at hi
  have he : ∑ z ∈ s, seq z (p z) = 0 := by funext n; simpa [sum_apply,seq] using h n
  intro z hz
  have hh := hi s (fun w => seq w (p w)) (fun w _ => seq_mem _ _) he z hz
  apply Polynomial.eq_of_infinite_eval_eq
  refine (Set.infinite_range_of_injective (Nat.cast_injective (R := ℂ))).mono ?_
  rintro _ ⟨n, rfl⟩
  simp only [Set.mem_ofPred_eq, Polynomial.eval_zero]
  exact (mul_eq_zero.mp (show (p z).eval (n : ℂ) * z^n = 0 from congrFun hh n)).resolve_right
    (pow_ne_zero n (hs z hz))

private lemma collapse {ι : Type} [Fintype ι] (z : ι → ℂ) (p : ι → Polynomial ℂ)
    (hs : ∀ i, z i ≠ 0)
    (h : ∀ n : ℕ, ∑ i, (p i).eval (n : ℂ) * z i ^ n = 0) (t : ℂ) :
    ∑ i, (p i).eval t = 0 := by
  classical
  let s := univ.image z
  let q (c : ℂ) := ∑ i with z i = c, p i
  have hm : ∀ i ∈ univ, z i ∈ s := fun _ hi => mem_image_of_mem z hi
  have hq : ∀ c ∈ s, q c = 0 := by
    apply independence
    · rintro _ hc; obtain ⟨i,_,rfl⟩ := mem_image.mp hc; exact hs _
    intro n
    rw [← h n, ← sum_fiberwise_of_maps_to hm (fun i => (p i).eval (n : ℂ) * z i ^ n)]
    refine sum_congr rfl fun c _ => ?_
    rw [show q c = _ from rfl, Polynomial.eval_finsetSum, sum_mul]
    exact sum_congr rfl fun i hi => by rw [(mem_filter.mp hi).2]
  rw [← sum_fiberwise_of_maps_to hm]
  apply sum_eq_zero
  intro c hc
  rw [← Polynomial.eval_finsetSum]
  change (q c).eval t = 0
  rw [hq c hc, Polynomial.eval_zero]

end Sequences

private def traj (g : Point m) (t : ℂ) (n : ℕ) : Point m := (t • g.1, n • g.2)

private lemma expand_traj (Q : DualPoly m) (g : Point m) :
    ∃ (ι : Type) (_ : Fintype ι) (z : ι → ℂ) (p : ι → Polynomial ℂ), (∀ i, z i ≠ 0) ∧
    ∀ (t : ℂ) (n : ℕ), eval (coord (traj g t n)) Q = ∑ i, (p i).eval t * z i ^ n := by
  induction Q using MvPolynomial.induction_on with
  | C a => exact ⟨Unit, inferInstance, fun _ => 1, fun _ => Polynomial.C a,
      by simp, by simp⟩
  | add Q R hq hr =>
    obtain ⟨ι,fi,z,p,hz,hp⟩ := hq
    obtain ⟨κ,fj,w,q,hw,hq⟩ := hr
    refine ⟨ι ⊕ κ, inferInstance, Sum.elim z w, Sum.elim p q, ?_, ?_⟩
    · rintro (i|i)
      · exact hz i
      · exact hw i
    · intro t n; simp [Fintype.sum_sum_type,hp,hq]
  | mul_X Q j hq =>
    obtain ⟨ι,fi,z,p,hz,hp⟩ := hq
    cases j with
    | none =>
      refine ⟨ι, fi, fun i => z i * (g.2.toMul : ℂ), p,
        fun i => mul_ne_zero (hz i) g.2.toMul.ne_zero, ?_⟩
      intro t n
      rw [map_mul, hp, eval_X]
      simp [coord, traj, mul_pow, Finset.sum_mul, mul_assoc]
    | some j =>
      refine ⟨ι, fi, z, fun i => p i * (Polynomial.X * Polynomial.C (g.1 j)), hz, ?_⟩
      intro t n
      simp only [map_mul, eval_X, hp, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp [coord,traj]; ring

private lemma line_zeros (Q : DualPoly m) (g : Point m)
    (h : ∀ n : ℕ, eval (coord (n • g)) Q = 0) (t : ℂ) :
    eval (coord (t • g.1, 0)) Q = 0 := by
  obtain ⟨ι,fi,z,p,hz,hp⟩ := expand_traj Q g
  have he (n : ℕ) : traj g n n = n • g := by
    apply Prod.ext
    · change (n : ℂ) • g.1 = n • g.1
      exact Nat.cast_smul_eq_nsmul ℂ n g.1
    · rfl
  have hh := Sequences.collapse z p hz (fun n => (hp n n).symm.trans (by rw [he, h])) t
  simpa [traj] using (hp t 0).trans (by simpa using hh : (∑ i, (p i).eval t * z i ^ 0) = 0)

private def stab (p : Ideal (DualPoly m)) : AddSubgroup (Point m) where
  carrier := {g | orbit p g = p}
  zero_mem' := orbit_zero p
  add_mem' {x y} hx hy := by
    change orbit p (x + y) = p
    rw [orbit_add, show orbit p y = p from hy, show orbit p x = p from hx]
  neg_mem' {x} hx := by
    change orbit p (-x) = p
    calc
      _ = orbit (orbit p x) (-x) := by rw [show orbit p x = p from hx]
      _ = p := by rw [← orbit_add, neg_add_cancel, orbit_zero]

private lemma mem_stab {p : Ideal (DualPoly m)} {g : Point m} : g ∈ stab p ↔ orbit p g = p :=
  Iff.rfl

private lemma orbit_eq {p : Ideal (DualPoly m)} {g h : Point m} :
    orbit p g = orbit p h ↔ g - h ∈ stab p := by
  rw [mem_stab]
  constructor
  · intro he
    rw [sub_eq_add_neg, add_comm, orbit_add, he, ← orbit_add, neg_add_cancel, orbit_zero]
  · intro he
    calc
      _ = orbit p (h + (g-h)) := by rw [add_sub_cancel]
      _ = _ := by rw [orbit_add, he]

private lemma line_le {p : Ideal (DualPoly m)} (hp : p.IsPrime) (hx : X none ∉ p)
    {g : Point m} (hg : g ∈ stab p) (t : ℂ) : p ≤ orbit p (t • g.1, 0) := by
  intro q hq
  rw [mem_orbit, vanishes hp hx]
  intro v hv
  rw [eval_tr, add_comm, ← eval_tr]
  apply line_zeros
  intro n
  rw [eval_tr, add_comm, ← eval_tr]
  have he : orbit p (n • g) = p := (stab p).nsmul_mem hg n
  exact hv _ (mem_orbit.mp (he.symm ▸ hq : q ∈ orbit p (n • g)))

private lemma line_mem {p : Ideal (DualPoly m)} (hp : p.IsPrime) (hx : X none ∉ p)
    {g : Point m} (hg : g ∈ stab p) (t : ℂ) : (t • g.1, 0) ∈ stab p := by
  rw [mem_stab]
  refine le_antisymm ?_ (line_le hp hx hg t)
  let u : Point m := (t • g.1, 0)
  have h : p ≤ orbit p (-u) := by simpa [u, neg_smul] using line_le hp hx hg (-t)
  intro q hq
  have hh : q ∈ orbit (orbit p (-u)) u := mem_orbit.mpr (h (mem_orbit.mp hq))
  rwa [← orbit_add, add_neg_cancel, orbit_zero] at hh

private def addPart {p : Ideal (DualPoly m)} (hp : p.IsPrime) (hx : X none ∉ p) :
    Submodule ℂ (Option (Fin m) → ℂ) where
  carrier := {u | (u, 0) ∈ stab p}
  add_mem' {x y} h k := by
    simpa using (stab p).add_mem (show (x,0) ∈ stab p from h) (show (y,0) ∈ stab p from k)
  zero_mem' := (stab p).zero_mem
  smul_mem' t _ h := line_mem hp hx h t

private lemma split_stab {p : Ideal (DualPoly m)} (hp : p.IsPrime) (hx : X none ∉ p) (g : Point m) :
    g ∈ stab p ↔ g.1 ∈ addPart hp hx ∧ (0, g.2) ∈ stab p := by
  constructor
  · intro h
    have ha : (g.1, 0) ∈ stab p := by simpa using line_mem hp hx h 1
    have he : g - (g.1, 0) = ((0, g.2) : Point m) := by ext <;> simp
    exact ⟨ha, he ▸ (stab p).sub_mem h ha⟩
  · rintro ⟨h,k⟩
    simpa using (stab p).add_mem (show (g.1,0) ∈ stab p from h) k
private def multPart (p : Ideal (DualPoly m)) : Set (Additive ℂˣ) := {z | (0,z) ∈ stab p}

private def axis (m : ℕ) (z : ℂ) : Option (Option (Fin m)) → ℂ
  | none => z
  | some _ => 0

private lemma axis_poly (Q : DualPoly m) :
    ∃ p : Polynomial ℂ, ∀ z : ℂ, eval (axis m z) Q = p.eval z := by
  induction Q using MvPolynomial.induction_on with
  | C a => exact ⟨Polynomial.C a, by simp⟩
  | add _ _ h k =>
    obtain ⟨p,h⟩ := h
    obtain ⟨q,k⟩ := k
    exact ⟨p+q, by simp [h,k]⟩
  | mul_X _ i h =>
    obtain ⟨p,h⟩ := h
    cases i
    · exact ⟨p * Polynomial.X, by simp [axis,h]⟩
    · exact ⟨0, by simp [axis]⟩

private lemma multPart_dichotomy {p : Ideal (DualPoly m)} (hp : p.IsPrime) (hx : X none ∉ p) :
    (multPart p).Finite ∨ multPart p = Set.univ := by
  by_cases hf : (multPart p).Finite
  · exact Or.inl hf
  have hle : ∀ z : Additive ℂˣ, p ≤ orbit p (0, z) := by
    intro z Q hQ
    rw [mem_orbit, vanishes hp hx]
    intro v hv
    rw [eval_tr, add_comm, ← eval_tr]
    obtain ⟨r,hr⟩ := axis_poly (tr v Q)
    let f : Additive ℂˣ → ℂ := fun a => a.toMul
    have hi : Function.Injective f := fun a b h => Additive.toMul.injective (Units.ext h)
    have hzero : r = 0 := by
      apply Polynomial.eq_of_infinite_eval_eq
      refine (Set.Infinite.image (hi.injOn) hf).mono ?_
      rintro _ ⟨a,ha,rfl⟩
      simp only [Set.mem_ofPred_eq, Polynomial.eval_zero, ← hr]
      change eval (coord (0,a)) (tr v Q) = 0
      rw [eval_tr, add_comm, ← eval_tr]
      exact hv _ (mem_orbit.mp ((mem_stab.mp ha).symm ▸ hQ : Q ∈ orbit p (0,a)))
    change eval (axis m (f z)) (tr v Q) = 0
    rw [hr, hzero, Polynomial.eval_zero]
  right
  refine Set.eq_univ_of_forall fun z => mem_stab.mpr (le_antisymm ?_ (hle z))
  intro q hq
  have hh : q ∈ orbit (orbit p (0,-z)) (0,z) := mem_orbit.mpr (hle (-z) (mem_orbit.mp hq))
  rw [← orbit_add, show ((0,z) : Point m) + (0,-z) = 0 by ext <;> simp, orbit_zero] at hh
  exact hh

private lemma torus_ext (Q : DualPoly m) (h : ∀ g : Point m, eval (coord g) Q = 0) : Q = 0 := by
  have he : X none * Q = 0 := by
    apply MvPolynomial.funext
    intro x
    rw [map_mul, eval_X, map_zero]
    by_cases hz : x none = 0
    · simp [hz]
    let g : Point m := (fun i => x (some i), Additive.ofMul (Units.mk0 (x none) hz))
    have hg : coord g = x := by funext i; cases i <;> rfl
    rw [← hg, h, mul_zero]
  exact (mul_eq_zero.mp he).resolve_left (X_ne_zero _)

private lemma proper_stab {p : Ideal (DualPoly m)} (hp : p.IsPrime) (hx : X none ∉ p)
    {Q : DualPoly m} (hne : Q ≠ 0) (hq : Q ∈ p) : stab p ≠ ⊤ := by
  intro ht
  obtain ⟨v,hv⟩ := locus_nonempty hp hx
  apply hne
  apply torus_ext
  intro g
  have hm : g - v ∈ stab p := by rw [ht]; trivial
  have hh := hv _ (mem_orbit.mp ((mem_stab.mp hm).symm ▸ hq : Q ∈ orbit p (g - v)))
  rwa [eval_tr, sub_add_cancel] at hh

-- Every transversal to the additive stabilizer intersects each orbit fiber
-- in finitely many points if the multiplicative stabilizer is finite. Otherwise
-- intersect the transversal with the multiplicative identity.
private lemma finite_slice {p : Ideal (DualPoly m)} (hp : p.IsPrime) (hx : X none ∉ p)
    {Y : Set (Point m)} (hf : (orbit p '' Y).Finite) {T : Set (Point m)} (ht : T ⊆ Y)
    (hw : ∀ u ∈ T, ∀ v ∈ T, u.1 - v.1 ∈ addPart hp hx → u.1 = v.1)
    (he : (multPart p).Finite ∨ ∀ u ∈ T, u.2 = 0) : T.Finite := by
  classical
  have hfin (a : Ideal (DualPoly m)) : {g ∈ T | orbit p g = a}.Finite := by
    let F := {g ∈ T | orbit p g = a}
    rcases F.eq_empty_or_nonempty with he'|⟨v,hv,hv'⟩
    · change F.Finite; rw [he']; exact Set.finite_empty
    have hh : ∀ u ∈ F, u.1 = v.1 ∧ u.2 - v.2 ∈ multPart p := by
      rintro u ⟨hu,hu'⟩
      obtain ⟨h,k⟩ := (split_stab hp hx _).mp (orbit_eq.mp (hu'.trans hv'.symm))
      exact ⟨hw u hu v hv h,k⟩
    have hi : Set.InjOn (fun u : Point m => u.2 - v.2) F := by
      intro u hu w hw' huw
      exact Prod.ext ((hh u hu).1.trans (hh w hw').1.symm) (sub_left_injective huw)
    apply Set.Finite.of_finite_image _ hi
    rcases he with he|he
    · exact he.subset (by rintro _ ⟨u,hu,rfl⟩; exact (hh u hu).2)
    · refine (Set.finite_singleton 0).subset ?_
      rintro _ ⟨u,hu,rfl⟩
      simp [he u hu.1, he v hv]
  apply (hf.biUnion (fun a _ => hfin a)).subset
  intro u hu
  exact Set.mem_iUnion₂.mpr ⟨orbit p u, ⟨u,ht hu,rfl⟩,hu,rfl⟩

private abbrev Vec (m : ℕ) := Option (Fin m) → ℂ

private def unitY (m : ℕ) : Vec m := fun j => if j = none then 1 else 0

private def motion (w : Vec m) (b : ℂ) : Derivation ℂ (DualPoly m) (DualPoly m) :=
  mkDerivation ℂ fun i => match i with
  | none => C b * X none
  | some j => C (w j)

@[simp] private lemma motion_x (w : Vec m) (b : ℂ) : motion w b (X none) = C b * X none := by
  rw [motion, mkDerivation_X]
@[simp] private lemma motion_u (w : Vec m) (b : ℂ) (j) : motion w b (X (some j)) = C (w j) := by
  rw [motion, mkDerivation_X]
@[simp] private lemma deriv_c {σ : Type} (D : Derivation ℂ (MvPolynomial σ ℂ) (MvPolynomial σ ℂ))
    (a : ℂ) :
    D (C a) = 0 := D.map_algebraMap a

private lemma motion_diff (w u : Vec m) (b c : ℂ) :
    motion (w-u) (b-c) = motion w b - motion u c := by
  apply MvPolynomial.derivation_ext
  intro i; cases i <;> simp [sub_mul]

private lemma jet_motion : (jetD (m := m)) = ⇑(motion (unitY m) 1) := by
  have hh : motion (unitY m) 1 = pderiv (some none) + (X none : DualPoly m) • pderiv none := by
    apply MvPolynomial.derivation_ext
    rintro (_|(_|i)) <;> simp [pderiv_X,unitY]
  rw [hh]; rfl

private lemma motion_tr (w : Vec m) (b : ℂ) (g : Point m) (Q : DualPoly m) :
    motion w b (tr g Q) = tr g (motion w b Q) := by
  induction Q using MvPolynomial.induction_on with
  | C a => simp
  | add _ _ h k => simp [h,k]
  | mul_X _ i h =>
    cases i <;> simp [Derivation.leibniz,smul_eq_mul,h]
    ring_nf
    simp

private lemma motion_comm (w u : Vec m) (b c : ℂ) :
    Function.Commute (motion w b) (motion u c) := by
  intro Q
  induction Q using MvPolynomial.induction_on with
  | C a => simp
  | add _ _ h k => simp [h,k]
  | mul_X _ i h => cases i <;> simp [Derivation.leibniz,smul_eq_mul,h] <;> ring

private def curve (w : Vec m) (b : ℂ) : DualPoly m →ₐ[ℂ] Polynomial ℂ :=
  aeval (fun i => match i with
    | none => 1 + Polynomial.X * Polynomial.C b
    | some j => Polynomial.X * Polynomial.C (w j))

private lemma curve_eval (w : Vec m) (b t : ℂ) (ht : 1 + t * b ≠ 0) (Q : DualPoly m) :
    (curve w b Q).eval t = eval (coord (t • w, Additive.ofMul (Units.mk0 _ ht))) Q := by
  induction Q using MvPolynomial.induction_on with
  | C a => simp [curve]
  | add _ _ h k => simp [h,k]
  | mul_X _ i h =>
    rw [map_mul,Polynomial.eval_mul,h,map_mul,eval_X]
    cases i
    · simp only [curve, Polynomial.X_mul_C, aeval_X, Polynomial.eval_add, Polynomial.eval_one,
        Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, coord, toMul_ofMul,
        Units.val_mk0, mul_eq_mul_left_iff, add_right_inj]
      left; exact mul_comm _ _
    · simp only [curve, Polynomial.X_mul_C, aeval_X, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_X, coord, Pi.smul_apply, smul_eq_mul, mul_eq_mul_left_iff]
      left; exact mul_comm _ _

private lemma curve_zero (w : Vec m) (b : ℂ) (Q : DualPoly m) :
    (curve w b Q).eval 0 = eval (coord 0) Q := by
  rw [curve_eval w b 0 (by simp)]
  have he : ((0 : ℂ) • w, Additive.ofMul (Units.mk0 (1+0*b) (by simp))) = (0 : Point m) := by
    apply Prod.ext
    · simp
    · apply Additive.toMul.injective
      apply Units.ext
      simp
  rw [he]

private lemma curve_deriv (w : Vec m) (b : ℂ) (Q : DualPoly m) :
    (Polynomial.derivative (curve w b Q)).eval 0 = eval (coord 0) (motion w b Q) := by
  induction Q using MvPolynomial.induction_on with
  | C a => simp [curve]
  | add _ _ h k => simp [h,k]
  | mul_X Q i h =>
    rw [map_mul, Polynomial.derivative_mul, Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.eval_mul, h, curve_zero, curve_zero, Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    cases i <;> simp [curve,coord]
    ring

private lemma tangent {p : Ideal (DualPoly m)} (hp : p.IsPrime) (hx : X none ∉ p)
    {w : Vec m} (hw : w ∈ addPart hp hx) {b : ℂ} (hb : b = 0 ∨ multPart p = Set.univ)
    {Q : DualPoly m} (hQ : Q ∈ p) : motion w b Q ∈ p := by
  rw [vanishes hp hx]
  intro v hv
  have he : curve w b (tr v Q) = 0 := by
    have h : (1 + Polynomial.X * Polynomial.C b) * curve w b (tr v Q) = 0 := by
      apply Polynomial.funext
      intro t
      simp only [Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_one,
        Polynomial.eval_X,Polynomial.eval_C, Polynomial.eval_zero]
      by_cases ht : 1 + t*b = 0
      · rw [ht,zero_mul]
      let g : Point m := (t • w, Additive.ofMul (Units.mk0 _ ht))
      have hg : g ∈ stab p := by
        rw [split_stab hp hx]
        refine ⟨(addPart hp hx).smul_mem t hw, ?_⟩
        rcases hb with rfl|hfull
        · have hg0 : g.2 = 0 := by
            apply Additive.toMul.injective; apply Units.ext; simp [g]
          rw [hg0]; exact (stab p).zero_mem
        · exact show g.2 ∈ multPart p from hfull.symm ▸ Set.mem_univ _
      rw [curve_eval w b t ht,eval_tr,add_comm v g,← eval_tr]
      exact mul_eq_zero_of_right _
        (hv _ (mem_orbit.mp ((mem_stab.mp hg).symm ▸ hQ : Q ∈ orbit p g)))
    refine (mul_eq_zero.mp h).resolve_left ?_
    intro he
    simpa using congrArg (Polynomial.eval 0) he
  have hh := curve_deriv w b (tr v Q)
  simpa [he,motion_tr, eval_tr] using hh.symm

-- Subtract a velocity tangent to the prime. All the lower-order vanishings
-- survive. The prime does not have to be invariant under the retained motion.
private lemma jets_retain {p : Ideal (DualPoly m)} (hp : p.IsPrime) (hx : X none ∉ p)
    {w : Vec m} (hw : unitY m - w ∈ addPart hp hx) {b : ℂ} (hb : 1 - b = 0 ∨ multPart p = Set.univ)
    (g : Point m) (Q : DualPoly m) (n : ℕ) (h : ∀ a ≤ n, tr g ((jetD^[a]) Q) ∈ p) :
    tr g (((motion w b)^[n]) Q) ∈ p := by
  induction n generalizing Q with
  | zero => exact h 0 le_rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply]
    apply ih
    intro a ha
    rw [jet_motion, (motion_comm (unitY m) w 1 b).iterate_left a]
    have hh := tangent hp hx hw hb (h a (by omega))
    rw [motion_diff, sub_apply, motion_tr, motion_tr] at hh
    have h' := h (a+1) (by omega)
    rw [Function.iterate_succ_apply',jet_motion] at h'
    rw [jet_motion] at hh
    simpa using p.sub_mem h' hh

end MatveevTwoLogsComplex.Internal
end

namespace MatveevTwoLogsComplex.Internal
open Bez MvPolynomial Finset
noncomputable section
variable {m k e : ℕ}

private lemma one_in (t s : ℕ) : (1 : A (Vars k e)) ∈ block X t s := by
  have h : fits t s (0 : Deg k e) := by simp [fits]
  exact Submodule.subset_span ⟨⟨_,h⟩, by simp [mono]⟩

private lemma const_in (a : ℂ) (t s : ℕ) : (C a : A (Vars k e)) ∈ block X t s := by
  simpa only [smul_eq_C_mul,mul_one] using
    (block (X : Vars k e → A (Vars k e)) t s).smul_mem a (one_in _ _)

private lemma var_in (i : Vars k e) : (X i : A (Vars k e)) ∈
    block X (Sum.elim (fun _ => 1) (fun _ => 0) i) (Sum.elim (fun _ => 0) (fun _ => 1) i) := by
  let d : Deg k e := fun j => if j = i then 1 else 0
  apply Submodule.subset_span
  refine ⟨⟨d,?_⟩,?_⟩
  · cases i <;> simp [fits,d]
    grind
  · simp [mono,d]

variable (φ : DualPoly m →ₐ[ℂ] A (Vars k e))

private def good (t s : ℕ) (Q : DualPoly m) :=
  ∀ a : ℕ, φ (((motion (unitY m) 1)^[a]) Q) ∈ block X t s

variable {φ} {t s t' s' : ℕ} {P Q : DualPoly m}

private lemma good.const (a : ℂ) : good φ t s (C a) := by
  rintro (_|n)
  · simpa [show φ (C a) = C a from φ.commutes a] using (const_in (k := k) (e := e) a t s)
  · rw [Function.iterate_succ_apply,deriv_c, Function.iterate_fixed (map_zero _) n,map_zero]
    exact zero_mem _

private lemma good.add (hP : good φ t s P) (hQ : good φ t s Q) : good φ t s (P+Q) := by
  intro a
  have he : ((motion (unitY m) 1)^[a]) (P+Q) =
      ((motion (unitY m) 1)^[a]) P + ((motion (unitY m) 1)^[a]) Q := by
    induction a with
    | zero => rfl
    | succ a ih => simp only [Function.iterate_succ_apply',ih,map_add]
  rw [he,map_add]; exact Submodule.add_mem _ (hP a) (hQ a)

private lemma good.next (h : good φ t s Q) : good φ t s (motion (unitY m) 1 Q) :=
  fun a => by rw [← Function.iterate_succ_apply]; exact h _

private lemma good.mul (hP : good φ t s P) (hQ : good φ t' s' Q) : good φ (t+t') (s+s') (P*Q) := by
  intro a
  induction a generalizing P Q with
  | zero =>
    rw [Function.iterate_zero_apply,map_mul]
    exact block_mul _ (hP 0) (hQ 0)
  | succ a ih =>
    let D := motion (unitY m) 1
    have hadd (b : ℕ) (x y : DualPoly m) : D^[b] (x+y) = D^[b] x + D^[b] y := by
      induction b with
      | zero => rfl
      | succ _ ih => simp only [Function.iterate_succ_apply',ih,map_add]
    change φ (D^[a+1] (P*Q)) ∈ _
    rw [Function.iterate_succ_apply, Derivation.leibniz,smul_eq_mul,smul_eq_mul,mul_comm Q,
      hadd, map_add]
    exact Submodule.add_mem _ (ih hP hQ.next) (ih hP.next hQ)

private lemma good.pow (h : good φ t s Q) (n : ℕ) : good φ (n*t) (n*s) (Q^n) := by
  induction n with
  | zero => simpa using (good.const (φ := φ) (t := 0) (s := 0) 1)
  | succ n ih => rw [pow_succ,Nat.succ_mul,Nat.succ_mul]; exact ih.mul h

private lemma good.product {ι : Type} (I : Finset ι) (r : ι → DualPoly m) (b : ι → ℕ)
    (h : ∀ i, good φ (b i) 0 (r i)) : good φ (∑ i ∈ I, b i) 0 (∏ i ∈ I, r i) := by
  classical
  induction I using Finset.induction_on with
  | empty => simpa using (good.const (φ := φ) (t := 0) (s := 0) 1)
  | @insert i I hi ih =>
    rw [sum_insert hi,prod_insert hi]; simpa using (h i).mul ih

private lemma box_pull {T S : ℕ} (h : box T S Q)
    (hx : φ (X none) ∈ block X 0 1) (hu : ∀ i, φ (X (some i)) ∈ block X 1 0) :
    ∀ a : ℕ, φ ((jetD^[a]) Q) ∈ block X T S := by
  have hX : good φ 0 1 (X none) := by
    intro a
    rw [Function.iterate_fixed (show motion (unitY m) 1 (X none) = X none by simp) a]
    exact hx
  have hU (i : Option (Fin m)) : good φ 1 0 (X (some i)) := by
    rintro (_|a)
    · exact hu i
    · rw [Function.iterate_succ_apply,motion_u]
      exact good.const (φ := φ) (t := 1) (s := 0) _ a
  have hsum (I : Finset (Option (Option (Fin m)) →₀ ℕ)) (hh : I ⊆ Q.support) :
      good φ T S (∑ d ∈ I, monomial d (Q.coeff d)) := by
    classical
    induction I using Finset.induction_on with
    | empty => simpa using (good.const (φ := φ) (t := T) (s := S) 0)
    | @insert d I hd ih =>
      rw [sum_insert hd]
      refine good.add ?_ (ih ((subset_insert _ _).trans hh))
      obtain ⟨hs,ht⟩ := h d (hh (mem_insert_self _ _))
      rw [monomial_eq, Finsupp.prod_fintype _ _ (by simp),Fintype.prod_option]
      have hU' := good.product (φ := φ) univ (fun i => X (some i) ^ d (some i))
        (fun i => d (some i)) (fun i => by simpa using (hU i).pow (d (some i)))
      rw [Fintype.sum_option] at hU'
      have hg := (good.const (φ := φ) (t := 0) (s := 0) (Q.coeff d)).mul ((hX.pow (d none)).mul hU')
      simp only [mul_zero,mul_one,zero_add,add_zero] at hg
      exact fun a => block_mono _ ht.le hs.le (hg a)
  rw [jet_motion, Q.as_sum]
  exact hsum _ (Subset.refl _)

end
end MatveevTwoLogsComplex.Internal

namespace MatveevTwoLogsComplex.Internal
open Bez MvPolynomial Finset
noncomputable section
variable {m k e : ℕ}

private abbrev Chart (k e : ℕ) := Vars k e → ℂ

private def torus (k e : ℕ) : A (Vars k e) :=
  if h : 0 < e then X (.inr ⟨0,h⟩) else 1

private def valX (z : Chart k e) : ℂ := eval z (torus k e)

private def project (π : Vec m →ₗ[ℂ] AddVars k) (e : ℕ) (g : Point m) : Chart k e :=
  Sum.elim (π g.1) (fun _ => (g.2.toMul : ℂ))

private lemma valX_project (π : Vec m →ₗ[ℂ] AddVars k) (e : ℕ) (g : Point m) :
    valX (project π e g) = if 0 < e then (g.2.toMul : ℂ) else 1 := by
  unfold valX torus
  split <;> simp [project]

private lemma project_open (π : Vec m →ₗ[ℂ] AddVars k) (e : ℕ) (g : Point m) :
    valX (project π e g) ≠ 0 := by rw [valX_project]; split <;> simp

variable (σ : AddVars k →ₗ[ℂ] Vec m)

private def embed (z : Chart k e) (hz : valX z ≠ 0) : Point m :=
  (σ (fun i => z (.inl i)), Additive.ofMul (Units.mk0 _ hz))

private lemma embed_project (π : Vec m →ₗ[ℂ] AddVars k) (hπ : Function.LeftInverse π σ)
    (he : e ≤ 1) (z : Chart k e) (hz : valX z ≠ 0) :
    project π e (embed σ z hz) = z := by
  ext i
  cases i with
  | inl i => exact congrFun (hπ (fun i => z (.inl i))) i
  | inr j =>
    change valX z = z (.inr j)
    have hj := j.isLt
    unfold valX torus
    rw [dite_eq_left (by omega : 0 < e),eval_X, show (⟨0,by omega⟩ : Fin e) = j by ext; simp; omega]

private lemma lin_expr (x : AddVars k) (j : Option (Fin m)) :
    ∑ i, x i * σ (Pi.single i 1) j = σ x j := by
  have h : ∑ i, x i • (Pi.single i 1 : AddVars k) = x := by
    funext l; simp [Finset.sum_apply,Pi.single_apply]
  conv => rhs; rw [← h,map_sum,Finset.sum_apply]
  simp

private def pull (e : ℕ) : DualPoly m →ₐ[ℂ] A (Vars k e) := aeval (fun i => match i with
  | none => torus k e
  | some j => ∑ a, X (.inl a) * C (σ (Pi.single a 1) j))

private lemma pull_eval (z : Chart k e) (hz : valX z ≠ 0) (Q : DualPoly m) :
    eval z (pull σ e Q) = eval (coord (embed σ z hz)) Q := by
  induction Q using MvPolynomial.induction_on with
  | C a => simp [pull]
  | add _ _ h l => simp [h,l]
  | mul_X _ i h =>
    rw [map_mul,map_mul,h,map_mul,eval_X]
    cases i with
    | none => simp [pull,coord,embed,valX]
    | some j =>
      rw [pull,aeval_X]
      simp only [map_sum,map_mul,eval_X,eval_C]
      rw [lin_expr σ (fun i => z (.inl i))]
      rfl

private lemma pull_box {T S : ℕ} {Q : DualPoly m} (hq : box T S Q) (g : Point m) (e : ℕ) (a : ℕ) :
    pull σ e (tr g ((jetD^[a]) Q)) ∈ block X T S := by
  apply box_pull (φ := (pull σ e).comp (tr g)) hq _ _ a
  · rw [AlgHom.comp_apply,tr_x,map_mul,show pull σ e (C _) = C _ from (pull σ e).commutes _]
    have hh : pull σ e (X none) ∈ block X 0 1 := by
      rw [pull,aeval_X]
      change torus k e ∈ _
      unfold torus
      split
      · exact var_in (.inr _)
      · exact one_in _ _
    simpa using block_mul _ (const_in (g.2.toMul : ℂ) 0 0) hh
  · intro j
    rw [AlgHom.comp_apply,tr_u,map_add,show pull σ e (C _) = C _ from (pull σ e).commutes _]
    refine Submodule.add_mem _ (const_in _ _ _) ?_
    rw [pull,aeval_X]
    refine Submodule.sum_mem _ fun i _ => ?_
    exact block_mul _ (t := 1) (s := 0) (t' := 0) (s' := 0) (var_in (.inl i)) (const_in _ _ _)

private def sliced (w : AddVars k) (e : ℕ) : Derivation ℂ (A (Vars k e)) (A (Vars k e)) :=
  mkDerivation ℂ (fun i => match i with
    | .inl j => C (w j)
    | .inr j => X (.inr j))

private lemma sliced_pull (w : AddVars k) (e : ℕ) (Q : DualPoly m) :
    sliced w e (pull σ e Q) = pull σ e (motion (σ w) (if 0 < e then 1 else 0) Q) := by
  have aux (i : Option (Option (Fin m))) : sliced w e (pull σ e (X i)) =
      pull σ e (motion (σ w) (if 0 < e then 1 else 0) (X i)) := by
    cases i with
    | none =>
      rw [motion_x,map_mul,show pull σ e (C _) = C _ from (pull σ e).commutes _,pull,aeval_X]
      simp only [torus]; split <;> simp [sliced, mkDerivation_X]
    | some j =>
      rw [motion_u,show pull σ e (C _) = C _ from (pull σ e).commutes _,pull,aeval_X]
      simp only [map_sum,Derivation.leibniz,deriv_c,smul_eq_mul,mul_zero,zero_add]
      rw [← lin_expr σ w j, map_sum]
      exact Finset.sum_congr rfl fun i _ => by simp [sliced,mkDerivation_X,mul_comm]
  induction Q using MvPolynomial.induction_on with
  | C a => simp [show pull σ e (C a) = C a from (pull σ e).commutes a]
  | add _ _ h l => simp [h,l]
  | mul_X _ i h => simp only [map_mul,Derivation.leibniz,smul_eq_mul,map_add,aux,h]

private lemma sliced_iter (w : AddVars k) (e : ℕ) (Q : DualPoly m) (g : Point m) (n : ℕ) :
    (sliced w e)^[n] (pull σ e (tr g Q)) =
    pull σ e (tr g ((motion (σ w) (if 0 < e then 1 else 0))^[n] Q)) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, sliced_pull, motion_tr, Function.iterate_succ_apply']

end
end MatveevTwoLogsComplex.Internal

namespace MatveevTwoLogsComplex.Internal
open Bez MvPolynomial Finset
open scoped Pointwise
noncomputable section
variable {m k e J i T S : ℕ} {p : Ideal (DualPoly m)}
    {π : Vec m →ₗ[ℂ] AddVars k} {σ : AddVars k →ₗ[ℂ] Vec m}
    {Γ : Set (Point m)} {Q : DualPoly m}

private structure Slice (p : Ideal (DualPoly m)) (π : Vec m →ₗ[ℂ] AddVars k)
    (σ : AddVars k →ₗ[ℂ] Vec m) (e : ℕ) : Prop where
  prime : p.IsPrime
  away : X none ∉ p
  sect : Function.LeftInverse π σ
  ker : ∀ v, π v = 0 ↔ v ∈ addPart prime away
  small : e ≤ 1
  zero : e = 0 → multPart p = Set.univ
  pos : 0 < e → (multPart p).Finite

private lemma Slice.back (d : Slice p π σ e) (v : Vec m) :
    v - σ (π v) ∈ addPart d.prime d.away := by
  rw [← d.ker,map_sub,d.sect _,sub_self]

private lemma Slice.back_orbit (d : Slice p π σ e) (g : Point m) :
    orbit p (embed σ (project π e g) (project_open π e g)) = orbit p g := by
  symm
  rw [orbit_eq, split_stab d.prime d.away]
  refine ⟨d.back g.1, ?_⟩
  rcases Nat.eq_zero_or_pos e with he|he
  · exact show _ ∈ multPart p from (d.zero he).symm ▸ Set.mem_univ _
  · have hh : (embed σ (project π e g) (project_open π e g)).2 = g.2 := by
      apply Additive.toMul.injective
      apply Units.ext
      exact (valX_project π e g).trans (ite_eq_left he)
    rw [Prod.snd_sub,hh,sub_self]
    exact (stab p).zero_mem

private def equations (σ : AddVars k →ₗ[ℂ] Vec m) (e : ℕ) (Γ : Set (Point m)) (i J : ℕ)
    (Q : DualPoly m) (p : Ideal (DualPoly m)) : Set (A (Vars k e)) :=
  {r | ∃ u ∈ i • Γ, ∃ v ∈ locus p, ∃ a ≤ i*J, r = pull σ e (tr (u+v) ((jetD^[a]) Q))}

private lemma Slice.finite_equations (d : Slice p π σ e)
    (hf : (orbit p '' {g | layer Γ J Q i ≤ orbit p g}).Finite) :
    {z | eval z (torus k e) ≠ 0 ∧ ∀ q ∈ equations σ e Γ i J Q p, eval z q = 0}.Finite := by
  let Y := {g | layer Γ J Q i ≤ orbit p g}
  let T : Set (Point m) := {g | g ∈ Y ∧ g.1 ∈ LinearMap.range σ ∧ (e = 0 → g.2 = 0)}
  have hfin : T.Finite := by
    refine finite_slice d.prime d.away hf (fun _ h => h.1) ?_ ?_
    · rintro u ⟨_,⟨a,ha⟩,_⟩ v ⟨_,⟨b,hb⟩,_⟩ h
      rw [← d.ker, map_sub,← ha,← hb,d.sect _,d.sect _,sub_eq_zero] at h
      rw [← ha,← hb,h]
    · rcases Nat.eq_zero_or_pos e with h|h
      · exact Or.inr fun g hg => hg.2.2 h
      · exact Or.inl (d.pos h)
  apply (hfin.image (project π e)).subset
  rintro z ⟨hz,h⟩
  let g := embed σ z hz
  refine ⟨g,⟨?_,⟨_,rfl⟩,?_⟩,embed_project σ π d.sect d.small z hz⟩
  · change layer Γ J Q i ≤ orbit p g
    rw [layer_le]
    intro u hu a ha
    rw [mem_orbit, vanishes d.prime d.away]
    intro v hv
    have he := h _ ⟨u,hu,v,hv,a,ha,rfl⟩
    rw [pull_eval σ z hz,eval_tr,add_assoc,add_comm v,← add_assoc] at he
    rw [eval_tr,eval_tr,← add_assoc]
    exact he
  · intro he
    apply Additive.toMul.injective
    apply Units.ext
    change valX z = 1
    simp [valX, torus, he]

private lemma Slice.equation_jets (d : Slice p π σ e) (hl : layer Γ J Q (i + 1) ≤ p)
    {g : Point m} (hg : g ∈ Γ) {r : A (Vars k e)} (hr : r ∈ equations σ e Γ i J Q p)
    {j : ℕ} (hj : j ≤ J) :
    eval (project π e g) ((sliced (π (unitY m)) e)^[j] r) = 0 := by
  obtain ⟨u,hu,v,hv,a,ha,rfl⟩ := hr
  rw [sliced_iter,pull_eval σ _ (project_open π e g),eval_tr,add_assoc,add_comm v,← add_assoc]
  let g' := embed σ (project π e g) (project_open π e g)
  have h : ∀ l ≤ j, tr (u+g') ((jetD^[l]) ((jetD^[a]) Q)) ∈ p := by
    intro l hl'
    rw [tr_add, ← Function.iterate_add_apply, ← mem_orbit, show orbit p g' = _ from d.back_orbit g]
    rw [mem_orbit, ← tr_add]
    apply layer_le.mp hl
    · rw [succ_nsmul]; exact Set.add_mem_add hu hg
    · rw [Nat.succ_mul]; omega
  have hb : 1 - (if 0 < e then 1 else 0 : ℂ) = 0 ∨ multPart p = Set.univ := by
    split
    · left; simp
    · right; exact d.zero (by omega)
  have hq := jets_retain d.prime d.away (d.back (unitY m)) hb _ _ j h
  rw [← eval_tr]
  exact hv _ hq

open scoped Classical in
private theorem Slice.bound (d : Slice p π σ e) (hT : 0 < T) (hS : 0 < S) (hq : box T S Q)
    (G : Finset (Point m)) (hl : layer (G : Set (Point m)) J Q (i + 1) ≤ p)
    (hf : (orbit p '' {g | layer (G : Set (Point m)) J Q i ≤ orbit p g}).Finite)
    {n : ℕ} (hn : n ≤ J + 1) (hd : 1 < n → π (unitY m) ≠ 0 ∨ 0 < e) :
    (G.image (project π e)).card * n ≤ (k+1)^e * T^k * S^e := by
  classical
  let H := G.image (project π e)
  rw [← Fintype.card_coe]
  refine affine_jets d.small hT hS (torus k e) _ ?_ (d.finite_equations hf)
    (sliced (π (unitY m)) e) (fun z : H => z.val) Subtype.val_injective ?_ ?_ ?_
  · rintro _ ⟨u,_,v,_,a,_,rfl⟩
    exact pull_box σ hq _ _ _
  · rintro ⟨z,hz⟩
    obtain ⟨g,_,rfl⟩ := mem_image.mp hz
    exact project_open _ _ _
  · rintro h ⟨z,hz⟩
    rcases hd h with hy|he
    · obtain ⟨l,hl⟩ := Function.ne_iff.mp hy
      exact ⟨X (.inl l), by simpa [sliced,mkDerivation_X] using hl⟩
    · obtain ⟨g,_,rfl⟩ := mem_image.mp hz
      exact ⟨X (.inr ⟨0,he⟩), by simp [sliced,mkDerivation_X,project]⟩
  · rintro ⟨z,hz⟩ r hr a ha
    obtain ⟨g,hg,rfl⟩ := mem_image.mp hz
    exact d.equation_jets hl hg hr (by omega)

end
end MatveevTwoLogsComplex.Internal

namespace MatveevTwoLogsComplex.Internal
open Bez MvPolynomial Finset Module
open scoped Pointwise
noncomputable section
variable {m k e : ℕ} {p : Ideal (DualPoly m)}
    {π : Vec m →ₗ[ℂ] AddVars k} {σ : AddVars k →ₗ[ℂ] Vec m}

private theorem get_slice (hp : p.IsPrime) (hx : X none ∉ p) :
    ∃ (k e : ℕ) (π : Vec m →ₗ[ℂ] AddVars k) (σ : AddVars k →ₗ[ℂ] Vec m), Slice p π σ e := by
  let W := addPart hp hx
  let k := finrank ℂ (Vec m ⧸ W)
  let eqv := (finBasis ℂ (Vec m ⧸ W)).equivFun
  let π : Vec m →ₗ[ℂ] AddVars k := eqv.toLinearMap.comp W.mkQ
  have hsur : Function.Surjective π := eqv.surjective.comp W.mkQ_surjective
  obtain ⟨σ,hσ⟩ := π.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hsur)
  have hk (v : Vec m) : π v = 0 ↔ v ∈ W := by
    change eqv (W.mkQ v) = 0 ↔ _
    rw [map_eq_zero_iff eqv eqv.injective]; exact Submodule.Quotient.mk_eq_zero _
  have hs : Function.LeftInverse π σ := fun x => DFunLike.congr_fun hσ x
  rcases multPart_dichotomy hp hx with hf|hf
  · exact ⟨k,1,π,σ,hp,hx,hs,hk,le_rfl,by simp,fun _ => hf⟩
  · exact ⟨k,0,π,σ,hp,hx,hs,hk,by simp,fun _ => hf,by simp⟩

private def put : AddVars m →ₗ[ℂ] Vec m where
  toFun x i := match i with | none => 0 | some j => x j
  map_add' x y := by funext i; cases i <;> simp
  map_smul' a x := by funext i; cases i <;> simp

private lemma split_vec (u : Vec m) : put (fun j => u (some j)) + u none • unitY m = u := by
  funext i; cases i <;> simp [put,unitY]

private lemma ranks (d : Slice p π σ e) :
    ∃ (r : ℕ) (ρ : AddVars m →ₗ[ℂ] AddVars r), Function.Surjective ρ ∧
      (∀ u v, π (put u) = π (put v) → ρ u = ρ v) ∧ k ≤ 3 + m ∧
      (k = r ∨ k = r+1 ∧ π (unitY m) ≠ 0) ∧ r ≤ m := by
  let L := π.comp put
  let r := finrank ℂ (LinearMap.range L)
  let eqv := (finBasis ℂ (LinearMap.range L)).equivFun
  let ρ : AddVars m →ₗ[ℂ] AddVars r := eqv.toLinearMap.comp L.rangeRestrict
  have hrm : r ≤ m := by simpa [AddVars] using L.finrank_range_le
  have hrk : r ≤ k := by simpa [AddVars] using (LinearMap.range L).finrank_le
  let f : (LinearMap.range L × ℂ) →ₗ[ℂ] AddVars k :=
    { toFun := fun x => x.1.val + x.2 • π (unitY m)
      map_add' := fun x y => by simp [add_smul]; abel
      map_smul' := fun c x => by simp [smul_add,mul_smul] }
  have hf : Function.Surjective f := by
    intro y
    let u := σ y
    refine ⟨(L.rangeRestrict (fun j => u (some j)),u none), ?_⟩
    change π (put (fun j => u (some j))) + u none • π (unitY m) = y
    rw [← map_smul,← map_add,split_vec]; exact d.sect y
  have hkr : k ≤ r+1 := by
    simpa [AddVars,r,Module.finrank_prod] using LinearMap.finrank_le_finrank_of_surjective hf
  refine ⟨r,ρ,eqv.surjective.comp (LinearMap.range_eq_top.mp L.range_rangeRestrict), ?_, by omega,
    ?_,hrm⟩
  · intros u v huv
    exact congrArg eqv
      (Subtype.ext (show L u = L v from huv) : L.rangeRestrict u = L.rangeRestrict v)
  · by_cases hk : k = r
    · exact Or.inl hk
    refine Or.inr ⟨by omega,fun h => ?_⟩
    have htop : LinearMap.range L = ⊤ := by
      rw [Submodule.eq_top_iff']
      intro y
      obtain ⟨⟨z,t⟩,hz⟩ := hf y
      change z.val + t • π (unitY m) = y at hz
      rw [h,smul_zero,add_zero] at hz
      exact hz ▸ z.property
    have hr : r = k := by unfold r; rw [htop]; simp [AddVars]
    exact hk hr.symm

private lemma card_factor {ι β γ : Type} [DecidableEq β] [DecidableEq γ] (G : Finset ι) (f : ι → β)
    (g : ι → γ)
    (h : ∀ i ∈ G, ∀ j ∈ G, g i = g j → f i = f j) : (G.image f).card ≤ (G.image g).card := by
  rcases G.eq_empty_or_nonempty with hE|⟨x,hx⟩
  · simp [hE]
  let t (c : γ) := if h : ∃ i ∈ G, g i = c then f h.choose else f x
  have ht (i) (hi : i ∈ G) : t (g i) = f i := by
    have h' : ∃ j ∈ G, g j = g i := ⟨i,hi,rfl⟩
    rw [show t (g i) = _ from dite_eq_left h']
    exact h _ h'.choose_spec.1 i hi h'.choose_spec.2
  apply le_trans _ (Finset.card_image_le (f := t) (s := G.image g))
  rw [Finset.image_image]
  exact le_of_eq (congrArg Finset.card (Finset.image_congr (fun i hi => (ht i hi).symm)))

private def pointOf (u : AddVars m) (x : ℂ) : Point m :=
  (put u, if h : x ≠ 0 then Additive.ofMul (Units.mk0 x h) else 0)

private lemma point_val (u : AddVars m) (x : ℂ) (hx : x ≠ 0) : ((pointOf u x).2.toMul : ℂ) = x := by
  simp [pointOf,hx]

private lemma vanish_four {ι : Type} {G : Finset ι} {U : ι → AddVars m} {x : ι → ℂ}
    (hx : ∀ v ∈ G, x v ≠ 0) (Q : DualPoly m) (J : ℕ)
    (h : ∀ v : Fin 4 → ι, (∀ i, v i ∈ G) → ∀ a ≤ 4*J,
        jetEval (∑ i, U (v i)) 0 (∏ i, x (v i)) ((jetD^[a]) Q) = 0) :
    ∀ g ∈ (4 : ℕ) • (↑(G.image fun i => pointOf (U i) (x i)) : Set (Point m)),
      ∀ a ≤ 4*J, eval (coord g) ((jetD^[a]) Q) = 0 := by
  intro g hg a ha
  obtain ⟨u,hu,rfl⟩ := Set.mem_nsmul_iff_sum.mp hg
  choose v hv he using (fun i => Finset.mem_image.mp (hu i))
  have h1 : (∑ i, u i).1 = put (∑ i, U (v i)) := by
    simp only [Prod.fst_sum,← he,pointOf,map_sum]
  have h2 : ((∑ i, u i).2.toMul : ℂ) = ∏ i, x (v i) := by
    rw [Prod.snd_sum, toMul_sum, Units.coe_prod]
    exact prod_congr rfl fun i _ => by rw [← he i, point_val _ _ (hx _ (hv i))]
  have hh : coord (∑ i, u i) = (fun i => match i with
      | none => ∏ j, x (v j)
      | some none => 0
      | some (some k) => (∑ j, U (v j)) k) := by
    funext i; rcases i with _|(_|k)
    · exact h2
    · simp [coord,h1,put]
    · simp [coord,h1,put]
  rw [hh]
  exact h v hv a ha

end
end MatveevTwoLogsComplex.Internal

namespace MatveevTwoLogsComplex.Internal
open Bez MvPolynomial Finset Module
open scoped Pointwise
noncomputable section

variable {m k e : ℕ} {p : Ideal (DualPoly m)}
    {π : Vec m →ₗ[ℂ] AddVars k} {σ : AddVars k →ₗ[ℂ] Vec m}

private lemma Slice.pos_dim (d : Slice p π σ e) (h : stab p ≠ ⊤) (he : e = 0) : 0 < k := by
  by_contra! h0
  have hk : k = 0 := by omega
  have hsub : Subsingleton (AddVars k) := by rw [hk]; infer_instance
  apply h
  rw [eq_top_iff]
  intro g _
  rw [split_stab d.prime d.away, ← d.ker]
  exact ⟨Subsingleton.elim _ _, show g.2 ∈ multPart p from (d.zero he).symm ▸ Set.mem_univ _⟩

private theorem dual_zero : DualZero := by
  classical
  intro m J T S hm hS hT hJ ι G U x hx hA hM Q hbox hvan
  by_contra hne
  let γ : ι → Point m := fun i => pointOf (U i) (x i)
  let Γ := G.image γ
  obtain ⟨i,hi,p,hp,hpx,hl,hf⟩ := finite_orbit hm (Γ : Set (Point m)) J hne
    (vanish_four (U := U) hx Q J hvan)
  obtain ⟨k,e,π,σ,d⟩ := get_slice hp hpx
  obtain ⟨r,ρ,hsur,heq,_,hr,hrm⟩ := ranks d
  let z := project π e ∘ γ
  let N := (G.image z).card
  have hbound (n : ℕ) (hn : n ≤ J+1) (hd : 1 < n → π (unitY m) ≠ 0 ∨ 0 < e) :
      N*n ≤ (k+1)^e * T^k * S^e := by
    simpa only [Γ, Finset.image_image, N,z] using d.bound hT hS hbox Γ hl hf hn hd
  have hu (a b) (h : z a = z b) : ρ (U a) = ρ (U b) := by
    apply heq
    funext j
    exact congrFun h (.inl j)
  have hadd (h : 0 < r) : T^r < N :=
    (hA ρ hsur h).trans_le (card_factor G (ρ ∘ U) z (fun a _ b _ => hu a b))
  have hmix := hM ρ hsur
  have hG : G.Nonempty := by
    by_contra hn
    rw [Finset.not_nonempty_iff_eq_empty.mp hn] at hmix
    simp at hmix
  have hN : 0 < N := card_pos.mpr (hG.image z)
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp d.small with he|he
  · have hk : 0 < k := by
      obtain ⟨g,hg⟩ := hG.image γ
      have hs : (i+1) • (Γ : Set (Point m)) |>.Nonempty := by
        exact ⟨_, Set.mem_nsmul_iff_sum.mpr ⟨fun _ => g,fun _ => hg,rfl⟩⟩
      obtain ⟨u,hu'⟩ := hs
      have hq := layer_le.mp hl u hu' 0 (Nat.zero_le _)
      have htr : tr u Q ≠ 0 := fun h => hne ((τ u).injective (h.trans (map_zero (τ u)).symm))
      exact d.pos_dim (proper_stab hp hpx htr hq) he
    rcases hr with hr|⟨hr,hy⟩
    · have h := hbound 1 (by omega) (by omega)
      rw [he,hr,pow_zero,pow_zero,one_mul,mul_one,mul_one] at h
      exact (hadd (by omega)).not_ge h
    · have h := hbound J (by omega) (fun _ => Or.inl hy)
      rw [he,hr,pow_zero,pow_zero,one_mul,mul_one,pow_succ] at h
      have hge : T^r ≤ N := by
        rcases Nat.eq_zero_or_pos r with h0|h0
        · rw [h0,pow_zero]; exact hN
        · exact (hadd h0).le
      exact ((Nat.mul_le_mul_right T hge).trans_lt (Nat.mul_lt_mul_of_pos_left hJ hN)).not_ge h
  · have he' : 0 < e := by omega
    have hcard : (G.image (fun v => (ρ (U v),x v))).card ≤ N := by
      refine card_factor G _ z ?_
      intro a ha b hb heq'
      refine Prod.ext (hu a b heq') ?_
      have h := congrFun heq' (.inr ⟨0,he'⟩)
      change ((pointOf (U a) (x a)).2.toMul : ℂ) = ((pointOf (U b) (x b)).2.toMul : ℂ) at h
      rwa [point_val _ _ (hx _ ha),point_val _ _ (hx _ hb)] at h
    have h := hbound J (by omega) (fun _ => Or.inr he')
    rw [he,pow_one,pow_one,mul_comm N] at h
    have hk : k ≤ r+1 := by rcases hr with a|⟨a,_⟩ <;> omega
    apply hmix.not_ge
    refine (Nat.mul_le_mul_left _ hcard).trans (h.trans ?_)
    rw [mul_assoc 4, mul_comm S, ← mul_assoc]
    exact Nat.mul_le_mul_right S (Nat.mul_le_mul (by omega) (Nat.pow_le_pow_right hT hk))

end
end MatveevTwoLogsComplex.Internal

namespace MatveevTwoLogsComplex.Internal.Rank
open MvPolynomial Finset
noncomputable section
variable {m : ℕ}

/-- Exponent vectors in the variables `X`, `y` and `U₁, …, U_m`. -/
public abbrev Index (m : ℕ) := Option (Option (Fin m)) →₀ ℕ

/-- The monomial `d` without its `y` part, at `x` and `u`. -/
@[expose] public def basic (d : Index m) (u : AddVars m) (x : ℂ) : ℂ :=
  x ^ d none * ∏ i, u i ^ d (some (some i))

/-- `(d y)!` times the `(d y)`-th Taylor coefficient of `p` at `d X`. -/
@[expose] public def wt (d : Index m) (p : Polynomial ℂ) : ℂ :=
  (d (some none)).factorial * (p.taylor (d none : ℂ)).coeff (d (some none))

private def readJet (u : AddVars m) (x : ℂ) (j : ℕ) : DualPoly m →ₗ[ℂ] ℂ :=
  Bez.functional (motion (unitY m) 1) (aeval (fun i => match i with
    | none => x | some none => 0 | some (some k) => u k)) j

private lemma readJet_eq (u : AddVars m) (x : ℂ) (j : ℕ) (Q : DualPoly m) :
    readJet u x j Q = jetEval u 0 x ((jetD^[j]) Q) := by
  rw [readJet,Bez.functional_iter,jet_motion,aeval_eq_eval];rfl

private lemma eval_mono (u : AddVars m) (x : ℂ) (d : Index m) (c : ℂ) :
    readJet u x 0 (monomial d c) = c * basic d u x * wt d 1 := by
  rw [readJet_eq, Function.iterate_zero_apply, jetEval, eval_monomial,
    Finsupp.prod_fintype _ _ (by simp), Fintype.prod_option, Fintype.prod_option]
  by_cases ha : d (some none) = 0
  · simp [basic,wt,ha]
  · simp [basic,wt,ha,Polynomial.coeff_one,zero_pow ha]

private def predY (d : Index m) : Index m := d - Finsupp.single (some none) 1

private lemma basic_pred (u : AddVars m) (x : ℂ) (d : Index m) :
    basic (predY d) u x = basic d u x := by simp [basic,predY]

private lemma wt_mul (d : Index m) (p : Polynomial ℂ) :
    wt d (p * Polynomial.X) = (d (some none) : ℂ) * wt (predY d) p + (d none : ℂ) * wt d p := by
  simp only [wt,predY,Finsupp.tsub_apply,Finsupp.single_apply,reduceCtorEq,ite_false,ite_true,
    tsub_zero,Polynomial.taylor_mul,Polynomial.taylor_X,mul_add,Polynomial.coeff_add,
    Polynomial.coeff_mul_C]
  cases d (some none) with
  | zero => simp; ring
  | succ a => simp [Nat.factorial_succ, Polynomial.coeff_mul_X]; ring

-- The Taylor pairing on each monomial is the iterated y-Euler jet.
private theorem jet_mono (u : AddVars m) (x : ℂ) (d : Index m) (c : ℂ) (j : ℕ) :
    readJet u x j (monomial d c) = c * basic d u x * wt d (Polynomial.X ^ j) := by
  induction j generalizing d c with
  | zero => rw [pow_zero]; exact eval_mono u x d c
  | succ j ih =>
    have he (Q : DualPoly m) : readJet u x (j+1) Q = readJet u x j (jetD Q) := by
      rw [readJet_eq,readJet_eq,Function.iterate_succ_apply]
    rw [he,jetD,X_mul_pderiv_monomial,pderiv_monomial,map_add,map_nsmul,ih,ih,nsmul_eq_mul,
      pow_succ,wt_mul]
    change c * _ * basic (predY d) u x * wt (predY d) _ + _ = _
    rw [basic_pred]; ring

variable {α : Type} [Finite α]

/-- The entries of the interpolation matrix, with rows indexed by exponent vectors. -/
@[expose] public def matrixRows (b : α → Index m) {β : Type} (U : β → AddVars m) (x : β → ℂ)
    (P : β → Polynomial ℂ) (i : α) (v : β) := basic (b i) (U v) (x v) * wt (b i) (P v)

private lemma lin_poly (d : Index m) : ∃ L : Polynomial ℂ →ₗ[ℂ] ℂ, ∀ p, L p = wt d p := by
  exact ⟨((d (some none)).factorial : ℂ) •
    ((Polynomial.lcoeff ℂ (d (some none))).comp (Polynomial.taylor (d none : ℂ))),fun _ => rfl⟩

open scoped Classical in
/-- Under the stated hypotheses, the rows of the interpolation matrix are linearly independent. -/
public theorem independent {ι β : Type} {S T J : ℕ} (hm : m ≤ 2) (hs : 0 < S) (ht : 0 < T)
    (hj : T < J)
    (G : Finset ι) (U : ι → AddVars m) (x : ι → ℂ)
    (hx : ∀ v ∈ G, x v ≠ 0)
    (ha : ∀ {r : ℕ} (π : AddVars m →ₗ[ℂ] AddVars r), Function.Surjective π → 0 < r →
      T ^ r < (G.image (π ∘ U)).card)
    (hmul : ∀ {r : ℕ} (π : AddVars m →ₗ[ℂ] AddVars r), Function.Surjective π →
      4 * S * T ^ (r + 1) < J * (G.image (fun v => (π (U v), x v))).card)
    (b : α → Index m) (hin : Function.Injective b)
    (hb : ∀ i, b i none < S ∧ b i (some none) + ∑ j, b i (some (some j)) < T)
    (P : β → Polynomial ℂ) (hp : ∀ j ≤ 4 * J, Polynomial.X ^ j ∈ Submodule.span ℂ (Set.range P)) :
    LinearIndependent ℂ (matrixRows b
      (fun v : (Fin 4 → G) × β => ∑ i, U (v.1 i))
      (fun v => ∏ i, x (v.1 i)) (fun v => P v.2)) := by
  classical
  have := Fintype.ofFinite α
  rw [Fintype.linearIndependent_iff]
  intro c h i
  let Q : DualPoly m := ∑ l, monomial (b l) (c l)
  have hc (d : Index m) : Q.coeff d = ∑ l, if b l = d then c l else 0 := by
    simp [Q,coeff_monomial]
  have hbox : box T S Q := by
    intro d hd
    by_cases he : ∃ l, b l = d
    · obtain ⟨l,rfl⟩ := he; exact hb l
    · push Not at he
      exact False.elim (mem_support_iff.mp hd (by rw [hc]; simp [he]))
  have hzero : Q = 0 := by
    apply dual_zero hm hs ht hj G U x hx ha hmul Q hbox
    intro v hv j hj'
    let u := ∑ i, U (v i)
    let y := ∏ i, x (v i)
    choose L hL using (fun a => lin_poly (b a))
    let F : Polynomial ℂ →ₗ[ℂ] ℂ := ∑ a, (c a * basic (b a) u y) • L a
    have hker : Submodule.span ℂ (Set.range P) ≤ LinearMap.ker F := by
      rw [Submodule.span_le]
      rintro _ ⟨k,rfl⟩
      have hh := congrFun h ((fun i => ⟨v i,hv i⟩), k)
      rw [SetLike.mem_coe,LinearMap.mem_ker]
      simpa [F,LinearMap.sum_apply, hL, Finset.sum_apply,matrixRows,u,y,mul_assoc] using hh
    have hh := LinearMap.mem_ker.mp (hker (hp j hj'))
    rw [← readJet_eq]
    simpa [Q,map_sum,jet_mono,F,LinearMap.sum_apply,hL,u,y] using hh
  have he := hc (b i)
  rw [hzero] at he
  simpa [hin.eq_iff] using he.symm

end
end MatveevTwoLogsComplex.Internal.Rank
